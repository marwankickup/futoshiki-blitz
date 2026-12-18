"""Futoshiki Blitz solver.

Reads a batch of Futoshiki puzzles and writes the solved grids.

Method: every cell keeps its possible values as a bitmask, and a flat
counter array tracks, for each row/column unit and value, in how many
cells of the unit the value is still possible.  Propagation is driven by
a work stack: a cell reduced to one value removes that value from its row
and column; each inequality ``a < b`` trims ``a`` to values below the
largest value left for ``b`` and ``b`` to values above the smallest value
left for ``a`` (so bounds travel through empty cells and along inequality
chains); a counter dropping to one forces a hidden single; and naked
pairs in a unit remove their two values from the unit's other cells.

Search branches on the cell with the fewest remaining values (MRV, ties
broken by dynamic degree), or, when no cell has only two values left, on
a hidden pair (a value that fits in exactly two cells of a unit).  Values
are tried least-constraining first.  A node-capped restart ladder with
seeded randomisation guards against pathological puzzles: the seed is
derived from the puzzle itself, so runs are deterministic.
"""

import os
import sys


class _Rng:
    """Tiny deterministic PRNG (xorshift64*) for restart randomisation."""

    __slots__ = ("state",)

    def __init__(self, seed):
        self.state = (seed * 0x9E3779B97F4A7C15 + 0x2545F4914F6CDD1D) \
            & 0xFFFFFFFFFFFFFFFF or 0x9E3779B97F4A7C15

    def _next(self):
        x = self.state
        x ^= x >> 12
        x ^= (x << 25) & 0xFFFFFFFFFFFFFFFF
        x ^= x >> 27
        self.state = x
        return (x * 0x2545F4914F6CDD1D) & 0xFFFFFFFFFFFFFFFF

    def random(self):
        return (self._next() >> 11) * (1.0 / 9007199254740992.0)

    def choice(self, seq):
        return seq[self._next() % len(seq)]

POP = [bin(i).count("1") for i in range(256)]
BITPOS = [0] * 129
for _v in range(8):
    BITPOS[1 << _v] = _v
MAXPOS = [0] * 256
for _i in range(1, 256):
    MAXPOS[_i] = _i.bit_length() - 1

NODES = [0]
NODES_LIM = [10 ** 9]
RAND = [None]
ALTVAL = [0]


class _Limit(Exception):
    pass


# Per-size static tables, built once and reused across the batch.
_TABLES = {}


def _tables(n):
    tab = _TABLES.get(n)
    if tab is not None:
        return tab
    peers = []
    units = []
    for r in range(n):
        units.append(tuple(r * n + c for c in range(n)))
    for c in range(n):
        units.append(tuple(r * n + c for r in range(n)))
    row_u = []
    col_u = []
    for r in range(n):
        for c in range(n):
            ps = [r * n + cc for cc in range(n) if cc != c]
            ps += [rr * n + c for rr in range(n) if rr != r]
            peers.append(tuple(ps))
            row_u.append(r)
            col_u.append(n + c)
    full = (1 << n) - 1
    # below[k]: values with index < k; above[k]: values with index > k;
    # lowincl[k]: values with index <= k.
    below = tuple((1 << k) - 1 for k in range(n))
    above = tuple(full ^ ((1 << (k + 1)) - 1) for k in range(n))
    lowincl = tuple((1 << (k + 1)) - 1 for k in range(n))
    tab = (peers, tuple(units), row_u, col_u, full, below, above, lowincl)
    _TABLES[n] = tab
    return tab


def _propagate(dom, cnt, stack, hqueue, ctx):
    """Propagate to a fixed point; return False on a contradiction.

    ``cnt[u * n + v]`` counts the cells of unit ``u`` that can still take
    value ``v``; every domain shrink updates it inline (the repeated
    blocks below), queueing a hidden single when a count reaches one and
    failing when it reaches zero.  ``stack`` holds cells whose domain
    just shrank; ``hqueue`` holds unit/value indices whose count is one.
    """
    peers, units, row_u, col_u, full, below, above, lowincl, greater, \
        smaller, order, n, ncells, nunits = ctx
    pop = POP
    bitpos = BITPOS
    maxpos = MAXPOS
    inq = bytearray(ncells)
    for cell in stack:
        inq[cell] = 1
    dirty = bytearray(nunits)
    dlist = []
    sappend = stack.append
    happend = hqueue.append
    dappend = dlist.append
    for cell in stack:
        ru = row_u[cell]
        cu = col_u[cell]
        if not dirty[ru]:
            dirty[ru] = 1
            dappend(ru)
        if not dirty[cu]:
            dirty[cu] = 1
            dappend(cu)
    while True:
        while stack or hqueue:
            while hqueue:
                idx = hqueue.pop()
                if cnt[idx] != 1:
                    continue
                u, v = divmod(idx, n)
                bit = 1 << v
                for cell in units[u]:
                    if dom[cell] & bit:
                        if dom[cell] != bit:
                            od = dom[cell]
                            dom[cell] = bit
                            removed = od ^ bit
                            ru = row_u[cell]
                            cu = col_u[cell]
                            if not dirty[ru]:
                                dirty[ru] = 1
                                dappend(ru)
                            if not dirty[cu]:
                                dirty[cu] = 1
                                dappend(cu)
                            br = ru * n
                            bc = cu * n
                            while removed:
                                b = removed & -removed
                                removed ^= b
                                vv = bitpos[b]
                                i = br + vv
                                cnt[i] -= 1
                                if cnt[i] == 0:
                                    return False
                                if cnt[i] == 1:
                                    happend(i)
                                i = bc + vv
                                cnt[i] -= 1
                                if cnt[i] == 0:
                                    return False
                                if cnt[i] == 1:
                                    happend(i)
                            if not inq[cell]:
                                inq[cell] = 1
                                sappend(cell)
                        break
            while stack:
                cell = stack.pop()
                inq[cell] = 0
                d = dom[cell]
                if d & (d - 1) == 0:
                    # Singleton: its value leaves the row and the column.
                    vv = bitpos[d]
                    for p in peers[cell]:
                        pd = dom[p]
                        if pd & d:
                            nd = pd ^ d
                            if nd == 0:
                                return False
                            dom[p] = nd
                            ru = row_u[p]
                            cu = col_u[p]
                            if not dirty[ru]:
                                dirty[ru] = 1
                                dappend(ru)
                            if not dirty[cu]:
                                dirty[cu] = 1
                                dappend(cu)
                            i = ru * n + vv
                            cnt[i] -= 1
                            if cnt[i] == 0:
                                return False
                            if cnt[i] == 1:
                                happend(i)
                            i = cu * n + vv
                            cnt[i] -= 1
                            if cnt[i] == 0:
                                return False
                            if cnt[i] == 1:
                                happend(i)
                            if not inq[p]:
                                inq[p] = 1
                                sappend(p)
                gt = greater[cell]
                if gt:
                    # cell < b: b must exceed the smallest value of cell.
                    allowed = above[bitpos[d & -d]]
                    for b in gt:
                        bd = dom[b]
                        if bd & ~allowed:
                            nd = bd & allowed
                            if nd == 0:
                                return False
                            dom[b] = nd
                            removed = bd ^ nd
                            ru = row_u[b]
                            cu = col_u[b]
                            if not dirty[ru]:
                                dirty[ru] = 1
                                dappend(ru)
                            if not dirty[cu]:
                                dirty[cu] = 1
                                dappend(cu)
                            br = ru * n
                            bc = cu * n
                            while removed:
                                bb = removed & -removed
                                removed ^= bb
                                vv = bitpos[bb]
                                i = br + vv
                                cnt[i] -= 1
                                if cnt[i] == 0:
                                    return False
                                if cnt[i] == 1:
                                    happend(i)
                                i = bc + vv
                                cnt[i] -= 1
                                if cnt[i] == 0:
                                    return False
                                if cnt[i] == 1:
                                    happend(i)
                            if not inq[b]:
                                inq[b] = 1
                                sappend(b)
                sm = smaller[cell]
                if sm:
                    # c < cell: c must stay below the largest value.
                    allowed = below[maxpos[d]]
                    for c in sm:
                        cd = dom[c]
                        if cd & ~allowed:
                            nd = cd & allowed
                            if nd == 0:
                                return False
                            dom[c] = nd
                            removed = cd ^ nd
                            ru = row_u[c]
                            cu = col_u[c]
                            if not dirty[ru]:
                                dirty[ru] = 1
                                dappend(ru)
                            if not dirty[cu]:
                                dirty[cu] = 1
                                dappend(cu)
                            br = ru * n
                            bc = cu * n
                            while removed:
                                bb = removed & -removed
                                removed ^= bb
                                vv = bitpos[bb]
                                i = br + vv
                                cnt[i] -= 1
                                if cnt[i] == 0:
                                    return False
                                if cnt[i] == 1:
                                    happend(i)
                                i = bc + vv
                                cnt[i] -= 1
                                if cnt[i] == 0:
                                    return False
                                if cnt[i] == 1:
                                    happend(i)
                            if not inq[c]:
                                inq[c] = 1
                                sappend(c)
        if not dlist:
            return True
        # Naked pairs in units touched since the last pair pass.
        todo = dlist[:]
        for u in todo:
            dirty[u] = 0
        dlist.clear()
        changed = False
        for u in todo:
            unit = units[u]
            twos = []
            for cell in unit:
                d = dom[cell]
                if pop[d] == 2:
                    twos.append((d, cell))
            if len(twos) < 2:
                continue
            for i in range(len(twos)):
                mi, a = twos[i]
                for j in range(i + 1, len(twos)):
                    mj, b = twos[j]
                    if mi != mj:
                        continue
                    for cell in unit:
                        if cell == a or cell == b:
                            continue
                        d = dom[cell]
                        if d & mi:
                            nd = d & ~mi
                            if nd == 0:
                                return False
                            dom[cell] = nd
                            removed = d ^ nd
                            ru = row_u[cell]
                            cu = col_u[cell]
                            if not dirty[ru]:
                                dirty[ru] = 1
                                dappend(ru)
                            if not dirty[cu]:
                                dirty[cu] = 1
                                dappend(cu)
                            br = ru * n
                            bc = cu * n
                            while removed:
                                bb = removed & -removed
                                removed ^= bb
                                vv = bitpos[bb]
                                ii = br + vv
                                cnt[ii] -= 1
                                if cnt[ii] == 0:
                                    return False
                                if cnt[ii] == 1:
                                    happend(ii)
                                ii = bc + vv
                                cnt[ii] -= 1
                                if cnt[ii] == 0:
                                    return False
                                if cnt[ii] == 1:
                                    happend(ii)
                            if not inq[cell]:
                                inq[cell] = 1
                                sappend(cell)
                            changed = True
        if not changed:
            return True


def _pick(dom, ctx):
    """MRV cell: fewest values left, ties by dynamic degree."""
    order = ctx[10]
    peers = ctx[0]
    greater = ctx[8]
    smaller = ctx[9]
    pop = POP
    best_pop = 99
    cands = []
    for cell in order:
        p = pop[dom[cell]]
        if 1 < p < best_pop:
            best_pop = p
            cands = [cell]
        elif p == best_pop and p > 1:
            cands.append(cell)
    if not cands:
        return -1, 0
    if len(cands) == 1:
        return cands[0], best_pop
    if RAND[0] is not None:
        return RAND[0].choice(cands), best_pop
    best = -1
    best_deg = -1
    for cell in cands:
        deg = 0
        for pp in peers[cell]:
            if pop[dom[pp]] > 1:
                deg += 1
        for b in greater[cell]:
            if pop[dom[b]] > 1:
                deg += 2
        for c in smaller[cell]:
            if pop[dom[c]] > 1:
                deg += 2
        if deg > best_deg:
            best_deg = deg
            best = cell
    return best, best_pop


def _hidden_pair(dom, cnt, ctx):
    """A value fitting in exactly two cells of a unit, as (cell, bit)."""
    units = ctx[1]
    n = ctx[11]
    if RAND[0] is not None:
        hits = [idx for idx, c in enumerate(cnt) if c == 2]
        if not hits:
            return None
        idx = RAND[0].choice(hits)
        u, v = divmod(idx, n)
        bit = 1 << v
        for cell in units[u]:
            if dom[cell] & bit:
                return cell, bit
        return None
    for idx, c in enumerate(cnt):
        if c == 2:
            u, v = divmod(idx, n)
            bit = 1 << v
            for cell in units[u]:
                if dom[cell] & bit:
                    return cell, bit
    return None


def _ordered_bits(dom, cell, ctx):
    """Candidate values, least constraining first (ties: larger first)."""
    peers = ctx[0]
    above = ctx[6]
    lowincl = ctx[7]
    greater = ctx[8]
    smaller = ctx[9]
    pop = POP
    bitpos = BITPOS
    d = dom[cell]
    scored = []
    rng = RAND[0]
    if ALTVAL[0]:
        gt_dom = [dom[b] for b in greater[cell]]
        sm_dom = [dom[c] for c in smaller[cell]]
        while d:
            bit = d & -d
            d ^= bit
            v = bitpos[bit]
            peer_cnt = 0
            for pp in peers[cell]:
                if dom[pp] & bit:
                    peer_cnt += 1
            killed = 0
            hasv = 0
            li = lowincl[v]
            av = above[v]
            for x in gt_dom:
                killed += pop[x & li]
            for x in sm_dom:
                killed += pop[x & av]
                hasv += (x >> v) & 1
            sc = 2 * peer_cnt + killed + hasv
            if rng is not None:
                sc += rng.random() * 2.0
            scored.append((sc, -bit, bit))
    else:
        while d:
            bit = d & -d
            d ^= bit
            peer_cnt = 0
            for pp in peers[cell]:
                if dom[pp] & bit:
                    peer_cnt += 1
            sc = peer_cnt
            if rng is not None:
                sc += rng.random() * 2.0
            scored.append((sc, -bit, bit))
    scored.sort()
    return [b for _, _, b in scored]


def _assign(dom, cnt, cell, bit, ctx):
    """Copy state with ``cell`` set to ``bit``; None if a count hits 0."""
    row_u = ctx[2]
    col_u = ctx[3]
    n = ctx[11]
    nd = dom[:]
    ncnt = cnt[:]
    removed = nd[cell] ^ bit
    nd[cell] = bit
    ru = row_u[cell]
    cu = col_u[cell]
    hq = []
    bitpos = BITPOS
    br = ru * n
    bc = cu * n
    while removed:
        b = removed & -removed
        removed ^= b
        v = bitpos[b]
        i = br + v
        ncnt[i] -= 1
        if ncnt[i] == 0:
            return None
        if ncnt[i] == 1:
            hq.append(i)
        i = bc + v
        ncnt[i] -= 1
        if ncnt[i] == 0:
            return None
        if ncnt[i] == 1:
            hq.append(i)
    return nd, ncnt, [cell], hq


def _remove(dom, cnt, cell, bit, ctx):
    """Copy state with ``bit`` removed from ``cell``; None if impossible."""
    row_u = ctx[2]
    col_u = ctx[3]
    n = ctx[11]
    nd = dom[:]
    ncnt = cnt[:]
    nd[cell] &= ~bit
    if nd[cell] == 0:
        return None
    ru = row_u[cell]
    cu = col_u[cell]
    hq = []
    v = BITPOS[bit]
    i = ru * n + v
    ncnt[i] -= 1
    if ncnt[i] == 0:
        return None
    if ncnt[i] == 1:
        hq.append(i)
    i = cu * n + v
    ncnt[i] -= 1
    if ncnt[i] == 0:
        return None
    if ncnt[i] == 1:
        hq.append(i)
    return nd, ncnt, [cell], hq


def _search(dom, cnt, stack, hq, ctx):
    NODES[0] += 1
    if NODES[0] > NODES_LIM[0]:
        raise _Limit()
    if not _propagate(dom, cnt, stack, hq, ctx):
        return None
    cell, minpop = _pick(dom, ctx)
    if cell < 0:
        return dom
    if minpop > 2:
        hp = _hidden_pair(dom, cnt, ctx)
        if hp is not None:
            hcell, hbit = hp
            a = _assign(dom, cnt, hcell, hbit, ctx)
            if a is not None:
                res = _search(a[0], a[1], a[2], a[3], ctx)
                if res is not None:
                    return res
            r = _remove(dom, cnt, hcell, hbit, ctx)
            if r is not None:
                return _search(r[0], r[1], r[2], r[3], ctx)
            return None
    for bit in _ordered_bits(dom, cell, ctx):
        a = _assign(dom, cnt, cell, bit, ctx)
        if a is None:
            continue
        res = _search(a[0], a[1], a[2], a[3], ctx)
        if res is not None:
            return res
    return None


def _fresh(n, givens, ineqs):
    peers, units, row_u, col_u, full, below, above, lowincl = _tables(n)
    ncells = n * n
    greater = [[] for _ in range(ncells)]
    smaller = [[] for _ in range(ncells)]
    seen = set()
    for a, b in ineqs:
        key = a * 64 + b
        if key in seen or a == b:
            continue
        seen.add(key)
        greater[a].append(b)
        smaller[b].append(a)
    greater = [tuple(g) for g in greater]
    smaller = [tuple(s) for s in smaller]
    deg = [len(greater[c]) + len(smaller[c]) for c in range(ncells)]
    order = tuple(sorted(range(ncells), key=deg.__getitem__, reverse=True))
    ctx = (peers, units, row_u, col_u, full, below, above, lowincl,
           greater, smaller, order, n, ncells, 2 * n)
    dom = [full] * ncells
    for i, v in enumerate(givens):
        if v:
            dom[i] = 1 << (v - 1)
    cnt = [0] * (2 * n * n)
    bitpos = BITPOS
    for cell in range(ncells):
        d = dom[cell]
        ru = row_u[cell] * n
        cu = col_u[cell] * n
        while d:
            b = d & -d
            d ^= b
            v = bitpos[b]
            cnt[ru + v] += 1
            cnt[cu + v] += 1
    hq = [i for i, c in enumerate(cnt) if c == 1]
    return dom, cnt, list(range(ncells)), hq, ctx


def _solve_one(n, givens, ineqs):
    # Restart ladder: main ordering, alternate ordering, then seeded
    # randomised restarts, then the main ordering without a cap.  The
    # seed comes from the puzzle, so every run behaves identically.
    seed = (n * 1000003
            + sum((i + 1) * v for i, v in enumerate(givens))
            + sum((a + 1) * (b + 3) for a, b in ineqs)) & 0xFFFFFFFF
    for cap, alt, rseed in ((2500, 0, None), (2500, 1, None),
                            (1000, 0, seed + 1), (2000, 0, seed + 2),
                            (4000, 0, seed + 3), (8000, 0, seed + 4)):
        NODES[0] = 0
        NODES_LIM[0] = cap
        ALTVAL[0] = alt
        RAND[0] = None if rseed is None else _Rng(rseed)
        dom, cnt, stack, hq, ctx = _fresh(n, givens, ineqs)
        try:
            return _search(dom, cnt, stack, hq, ctx)
        except _Limit:
            pass
    NODES[0] = 0
    NODES_LIM[0] = 10 ** 9
    ALTVAL[0] = 0
    RAND[0] = None
    dom, cnt, stack, hq, ctx = _fresh(n, givens, ineqs)
    return _search(dom, cnt, stack, hq, ctx)


def _solve_batch(data):
    nums = list(map(int, data.split()))
    if not nums:
        return b""
    pos = 0
    t = nums[pos]
    pos += 1
    out_lines = []
    digits = ("1", "2", "3", "4", "5", "6", "7", "8")
    for _ in range(t):
        n = nums[pos]
        k = nums[pos + 1]
        pos += 2
        ncells = n * n
        givens = nums[pos:pos + ncells]
        pos += ncells
        ineqs = []
        for _ in range(k):
            r1 = nums[pos]
            c1 = nums[pos + 1]
            r2 = nums[pos + 2]
            c2 = nums[pos + 3]
            pos += 4
            ineqs.append((r1 * n + c1, r2 * n + c2))
        sol = _solve_one(n, givens, ineqs)
        # Every puzzle has exactly one solution; sol is never None here.
        for r in range(n):
            base = r * n
            out_lines.append(
                " ".join(digits[sol[base + c].bit_length() - 1] for c in range(n))
            )
    return ("\n".join(out_lines) + "\n").encode()


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    in_path = None
    if os.path.isdir(in_dir):
        for name in sorted(os.listdir(in_dir)):
            if name.endswith(".in"):
                in_path = os.path.join(in_dir, name)
                break
    if in_path is not None:
        with open(in_path, "rb") as fh:
            data = fh.read()
        result = _solve_batch(data)
        os.makedirs(out_dir, exist_ok=True)
        out_name = os.path.basename(in_path)[:-3] + ".out"
        with open(os.path.join(out_dir, out_name), "wb") as fh:
            fh.write(result)
    else:
        data = sys.stdin.buffer.read()
        if data:
            sys.stdout.buffer.write(_solve_batch(data))


if __name__ == "__main__":
    main()
