import gc, os, sys

# Futoshiki solver: bitmask domains with queue-driven propagation.
# posm[unit*n+v] is the bitmask of positions in the unit whose domain still
# contains v, giving O(1) hidden-single detection and targeted singleton
# elimination. Inequality bounds propagate through a work queue keyed on
# per-cell (min,max) changes. Search branches dom/wdeg (fewest candidates
# per conflict-weighted degree) with least-constraining value order; naked
# pairs run once at the root. If a search
# attempt exceeds its node budget, root probing (failed-literal tests on
# binary cells) runs before the final attempt.

gc.disable()

PC = bytes(map(int.bit_count, range(256)))
SIG = bytes((i.bit_length() - 1) * 8 + (i & -i).bit_length() - 1 if i else 0 for i in range(256))
BV = bytes(SIG[i] // 9 if i and not i & (i - 1) else 0 for i in range(256))

CTX = {}


def _ctx(n):
    c = CTX.get(n)
    if c is None:
        nf = n * n
        row = bytes(i // n for i in range(nf))
        col = bytes(i % n for i in range(nf))
        units = tuple(tuple(r * n + x for x in range(n)) for r in range(n))
        units += tuple(tuple(x * n + cc for x in range(n)) for cc in range(n))
        below = tuple((1 << h) - 1 for h in range(n))
        full = (1 << n) - 1
        above = tuple(full ^ ((1 << (lo + 1)) - 1) for lo in range(n))
        info = tuple((row[i], col[i], row[i] * n, (n + col[i]) * n, ~(1 << col[i]), ~(1 << row[i])) for i in range(nf))
        c = (row, col, units, below, above, info)
        CTX[n] = c
    return c


_RESTART = object()


def _propagate(dom, posm, stack0, assign0, pairs_on, P, narrow0=()):
    n, nf, adj, INFO, UNITS, BELOW, ABOVE, fail = P
    inq = bytearray(nf)
    st = []
    for i in stack0:
        if not inq[i]:
            st.append(i)
            inq[i] = 1
    asg = assign0
    sig_seen = [-1] * nf
    pc = PC
    bv = BV
    sig = SIG

    def narrow(cell, nd, dom=dom, posm=posm, st=st, asg=asg, inq=inq,
               sig_seen=sig_seen, info=INFO, pc=PC, bv=BV, sig=SIG, fail=fail, n=n):
        d = dom[cell]
        if nd == d:
            return True
        if nd == 0:
            return False
        removed = d & ~nd
        dom[cell] = nd
        r, c, ru, cu, cbit, rbit = info[cell]
        m = removed
        while m:
            b = m & -m
            m ^= b
            v = bv[b]
            k = ru + v
            pm = posm[k] & cbit
            posm[k] = pm
            cnt = pc[pm]
            if cnt == 0:
                fail[0] = r
                return False
            if cnt == 1:
                asg.append((ru + bv[pm & -pm], b, r))
            k = cu + v
            pm = posm[k] & rbit
            posm[k] = pm
            cnt = pc[pm]
            if cnt == 0:
                fail[0] = n + c
                return False
            if cnt == 1:
                asg.append((bv[pm & -pm] * n + c, b, n + c))
        if sig[nd] != sig_seen[cell] and not inq[cell]:
            st.append(cell)
            inq[cell] = 1
        return True

    def hall():
        changed = False
        for u in range(2 * n):
            cells = UNITS[u]
            seen = []
            for cell in cells:
                d = dom[cell]
                if pc[d] == 2:
                    if d in seen:
                        for cell2 in cells:
                            d2 = dom[cell2]
                            if d2 != d and d2 & d:
                                if not narrow(cell2, d2 & ~d):
                                    return None
                                changed = True
                    else:
                        seen.append(d)
        return changed

    for cell, nd in narrow0:
        if not narrow(cell, nd):
            return False
    while True:
        while asg or st:
            while asg:
                cell, bit, unit = asg.pop()
                d = dom[cell]
                if d == bit:
                    continue
                if not d & bit:
                    fail[0] = unit
                    return False
                if not narrow(cell, bit):
                    return False
            if not st:
                break
            i = st.pop()
            inq[i] = 0
            d = dom[i]
            if d == 0:
                return False
            if d & (d - 1) == 0:
                r, c, ru, cu, cbit, rbit = INFO[i]
                v = bv[d]
                for base, nbit, unit, is_row in ((ru, cbit, r, 1), (cu, rbit, n + c, 0)):
                    pm = posm[base + v] & nbit
                    while pm:
                        b = pm & -pm
                        pm ^= b
                        p = base + bv[b] if is_row else bv[b] * n + c
                        pd = dom[p] & ~d
                        if pd == 0:
                            fail[0] = unit
                            return False
                        dom[p] = pd
                        posm[base + v] &= ~b
                        prow, pcol, pru, pcu, pcbit, prbit = INFO[p]
                        if is_row:
                            k = pcu + v
                            pm2 = posm[k] & prbit
                            posm[k] = pm2
                            cnt = pc[pm2]
                            if cnt == 0:
                                fail[0] = n + pcol
                                return False
                            if cnt == 1:
                                asg.append((bv[pm2 & -pm2] * n + pcol, d, n + pcol))
                        else:
                            k = pru + v
                            pm2 = posm[k] & pcbit
                            posm[k] = pm2
                            cnt = pc[pm2]
                            if cnt == 0:
                                fail[0] = prow
                                return False
                            if cnt == 1:
                                asg.append((pru + bv[pm2 & -pm2], d, prow))
                        if sig[pd] != sig_seen[p] and not inq[p]:
                            st.append(p)
                            inq[p] = 1
            s = sig[d]
            if s != sig_seen[i]:
                sig_seen[i] = s
                ab = ABOVE[bv[d & -d]]
                be = BELOW[d.bit_length() - 1]
                for j, k, smaller in adj[i]:
                    dj = dom[j]
                    nj = dj & (ab if smaller else be)
                    if nj != dj:
                        if nj == 0:
                            fail[0] = 2 * n + k
                            return False
                        if not narrow(j, nj):
                            return False
        if not pairs_on:
            return True
        else:
            solved = True
            for d in dom:
                if pc[d] > 1:
                    solved = False
                    break
            if solved:
                return True
        r = hall()
        if r is None:
            return False
        if not r:
            return True


def _search(dom, posm, stack0, assign0, S):
    n, nf, ROW, COL, INFO, adj, wu, we, fail, budget, attempt_nodes, P = S
    attempt_nodes[0] += 1
    if attempt_nodes[0] > budget[0]:
        return _RESTART
    if stack0 or assign0:
        if not _propagate(dom, posm, stack0, assign0, False, P):
            f = fail[0]
            if f < 2 * n:
                wu[f] += 1
            else:
                we[f - 2 * n] += 1
            return None
    pcs = list(map(PC.__getitem__, dom))
    best = -1
    bpc = 1
    bdeg = 1
    for i in range(nf):
        pc = pcs[i]
        if pc > 1:
            deg = wu[ROW[i]] + wu[n + COL[i]]
            for j, k, _s in adj[i]:
                if pcs[j] > 1:
                    deg += we[k]
            if best < 0 or pc * bdeg < bpc * deg:
                bpc = pc
                bdeg = deg
                best = i
    if best < 0:
        return dom
    r, c, ru, cu, cbit, rbit = INFO[best]
    scored = []
    d = dom[best]
    while d:
        b = d & -d
        d ^= b
        v = BV[b]
        scored.append((PC[posm[ru + v]] + PC[posm[cu + v]], b))
    scored.sort()
    last = len(scored) - 1
    for idx in range(len(scored)):
        bit = scored[idx][1]
        if idx == last:
            return _search(dom, posm, (), [(best, bit, r)], S)
        sol = _search(dom[:], posm[:], (), [(best, bit, r)], S)
        if sol is not None:
            return sol
    return None


def _probe(dom, posm, P, S):
    n, nf = P[0], P[1]
    ROW = S[2]
    fail = P[8]
    wu, we = S[7], S[8]
    changed = True
    while changed:
        changed = False
        for i in range(nf):
            d = dom[i]
            if PC[d] != 2:
                continue
            fails = []
            dd = d
            while dd:
                b = dd & -dd
                dd ^= b
                if not _propagate(dom[:], posm[:], (), [(i, b, ROW[i])], False, P):
                    f = fail[0]
                    if f < 2 * n:
                        wu[f] += 1
                    else:
                        we[f - 2 * n] += 1
                    fails.append(b)
            if len(fails) == 2:
                return False
            if fails:
                if not _propagate(dom, posm, (), [], False, P, [(i, d & ~fails[0])]):
                    return False
                changed = True
    return True


def solve_puzzle(n, givens, ineqs):
    ROW, COL, UNITS, BELOW, ABOVE, INFO = _ctx(n)
    nf = n * n
    full = (1 << n) - 1
    adj = [[] for _ in range(nf)]
    for k, (a, b) in enumerate(ineqs):
        adj[a].append((b, k, 1))
        adj[b].append((a, k, 0))
    dom0 = [full] * nf
    touched = []
    seen = bytearray(nf)
    for a, b in ineqs:
        if not seen[a]:
            touched.append(a)
            seen[a] = 1
        if not seen[b]:
            touched.append(b)
            seen[b] = 1
    for i, g in enumerate(givens):
        if g:
            dom0[i] = 1 << (g - 1)
            touched.append(i)
            seen[i] = 1
    posm0 = [full] * (2 * n * n)
    for i in touched:
        _r, _c, ru, cu, cbit, rbit = INFO[i]
        m = full & ~dom0[i]
        while m:
            b = m & -m
            m ^= b
            v = BV[b]
            posm0[ru + v] &= cbit
            posm0[cu + v] &= rbit
    assigns0 = []
    for k, pm in enumerate(posm0):
        if PC[pm] == 1:
            u, v = divmod(k, n)
            pos = BV[pm & -pm]
            assigns0.append((u * n + pos, 1 << v, u) if u < n else (pos * n + (u - n), 1 << v, u))
    queue0 = touched
    fail = [0]
    P = (n, nf, adj, INFO, UNITS, BELOW, ABOVE, fail)
    wu = [1] * (2 * n)
    we = [1] * len(ineqs)
    budget = [200]
    attempt_nodes = [0]
    S = (n, nf, ROW, COL, INFO, adj, wu, we, fail, budget, attempt_nodes, P)
    if not _propagate(dom0, posm0, queue0, assigns0, True, P):
        sol = dom0
    else:
        sol = _search(dom0[:], posm0[:], (), [], S)
        if sol is _RESTART:
            sol = None
            if _probe(dom0, posm0, P, S):
                budget[0] = 10 ** 9
                attempt_nodes[0] = 0
                sol = _search(dom0, posm0, (), [], S)
        if sol is None:
            sol = dom0
    dig = "12345678"
    lines = []
    for r in range(n):
        lines.append(" ".join(dig[BV[sol[r * n + c]]] for c in range(n)))
    return "\n".join(lines)


def main():
    ind = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    outd = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    name = None
    try:
        for fn in os.listdir(ind):
            if fn.endswith(".in"):
                name = fn
                break
    except OSError:
        name = None
    if name is None:
        data = list(map(int, sys.stdin.buffer.read().split()))
        out = None
    else:
        with open(os.path.join(ind, name), "rb") as f:
            data = list(map(int, f.read().split()))
        out = os.path.join(outd, name[:-3] + ".out")
    p = 1
    parts = []
    for _ in range(data[0]):
        n = data[p]
        k = data[p + 1]
        p += 2
        nn = n * n
        givens = data[p:p + nn]
        p += nn
        ineqs = [(data[p + 4 * t] * n + data[p + 4 * t + 1], data[p + 4 * t + 2] * n + data[p + 4 * t + 3]) for t in range(k)]
        p += 4 * k
        parts.append(solve_puzzle(n, givens, ineqs))
    text = "\n".join(parts) + "\n"
    if out is None:
        sys.stdout.write(text)
    else:
        with open(out, "w") as f:
            f.write(text)


if __name__ == "__main__":
    main()
