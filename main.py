"""Futoshiki Blitz solver.

Reads a batch of Futoshiki puzzles and writes the solved grids.

Method: every cell keeps its possible values as a bitmask.  A work stack
drives propagation: a cell reduced to one value removes that value from its
row and column, and each inequality ``a < b`` trims ``a`` to values below
the largest value left for ``b`` and ``b`` to values above the smallest
value left for ``a``.  When propagation settles, search branches on the
cell with the fewest remaining values (MRV), copying the masks.
"""

import os
import sys

# Per-size static tables, built once and reused across the batch.
_TABLES = {}


def _tables(n):
    tab = _TABLES.get(n)
    if tab is not None:
        return tab
    ncells = n * n
    peers = []
    for r in range(n):
        for c in range(n):
            ps = []
            base = r * n
            for cc in range(n):
                if cc != c:
                    ps.append(base + cc)
            for rr in range(n):
                if rr != r:
                    ps.append(rr * n + c)
            peers.append(tuple(ps))
    full = (1 << n) - 1
    # below[k]: values with index < k; above[k]: values with index > k.
    below = tuple((1 << k) - 1 for k in range(n))
    above = tuple(full ^ ((1 << (k + 1)) - 1) for k in range(n))
    tab = (peers, full, below, above)
    _TABLES[n] = tab
    return tab


def _propagate(dom, stack, peers, below, above, greater, smaller, ncells):
    """Run singleton and inequality-bound propagation to a fixed point.

    ``stack`` holds cells whose domain just shrank (or all cells at the
    start).  Returns False on a contradiction.
    """
    inq = bytearray(ncells)
    for cell in stack:
        inq[cell] = 1
    while stack:
        cell = stack.pop()
        inq[cell] = 0
        d = dom[cell]
        if d == 0:
            return False
        if d & (d - 1) == 0:
            # Singleton: its value leaves the row and the column.
            for p in peers[cell]:
                pd = dom[p]
                if pd & d:
                    npd = pd ^ d
                    if npd == 0:
                        return False
                    dom[p] = npd
                    if not inq[p]:
                        inq[p] = 1
                        stack.append(p)
        # Inequality bounds through this cell.
        gt = greater[cell]
        if gt:
            # cell < b  ->  b must exceed the smallest value of cell.
            allowed = above[(d & -d).bit_length() - 1]
            for b in gt:
                bd = dom[b]
                nbd = bd & allowed
                if nbd != bd:
                    if nbd == 0:
                        return False
                    dom[b] = nbd
                    if not inq[b]:
                        inq[b] = 1
                        stack.append(b)
        sm = smaller[cell]
        if sm:
            # c < cell  ->  c must stay below the largest value of cell.
            allowed = below[d.bit_length() - 1]
            for c in sm:
                cd = dom[c]
                ncd = cd & allowed
                if ncd != cd:
                    if ncd == 0:
                        return False
                    dom[c] = ncd
                    if not inq[c]:
                        inq[c] = 1
                        stack.append(c)
    return True


def _search(dom, stack, peers, below, above, greater, smaller, ncells):
    if not _propagate(dom, stack, peers, below, above, greater, smaller, ncells):
        return None
    # Branch on the cell with the fewest values left (MRV); ties go to the
    # cell touching the most inequalities.
    best = -1
    best_pop = 99
    best_deg = -1
    for cell in range(ncells):
        d = dom[cell]
        pop = d.bit_count()
        if 1 < pop < best_pop:
            best = cell
            best_pop = pop
            best_deg = len(greater[cell]) + len(smaller[cell])
            if pop == 2 and best_deg >= 4:
                break
        elif pop == best_pop and pop > 1:
            deg = len(greater[cell]) + len(smaller[cell])
            if deg > best_deg:
                best = cell
                best_deg = deg
    if best < 0:
        return dom
    d = dom[best]
    while d:
        bit = d & -d
        d ^= bit
        nd = dom[:]
        nd[best] = bit
        res = _search(nd, [best], peers, below, above, greater, smaller, ncells)
        if res is not None:
            return res
    return None


def _solve_one(n, givens, ineqs):
    peers, full, below, above = _tables(n)
    ncells = n * n
    greater = [[] for _ in range(ncells)]
    smaller = [[] for _ in range(ncells)]
    seen = set()
    for a, b in ineqs:
        if (a, b) in seen or a == b:
            continue
        seen.add((a, b))
        greater[a].append(b)
        smaller[b].append(a)
    greater = [tuple(g) for g in greater]
    smaller = [tuple(s) for s in smaller]
    dom = [full] * ncells
    for i, v in enumerate(givens):
        if v:
            dom[i] = 1 << (v - 1)
    sol = _search(
        dom, list(range(ncells)), peers, below, above, greater, smaller, ncells
    )
    return sol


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
