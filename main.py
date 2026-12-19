import os
import sys

# Futoshiki solver: bitmask domains with queue-driven propagation.
# Domains are small ints (bit v-1 = value v possible). posm[unit*n+v] is the
# bitmask of positions in the unit whose domain still contains v, which gives
# O(1) hidden-single detection and targeted singleton elimination. Inequality
# bounds propagate through a work queue keyed on per-cell (min,max) changes.
# Search branches dom/deg (fewest candidates per open degree) with a restart
# ladder; naked/hidden pairs run when no binary cell exists.

_ctx_cache = {}
PC = [bin(i).count('1') for i in range(256)]
BITV = [0] * 256
BL = [0] * 256
for _v in range(8):
    BITV[1 << _v] = _v
for _i in range(256):
    BL[_i] = _i.bit_length()
SIG = [0] * 256
HI = [0] * 256
LO = [0] * 256
for _i in range(1, 256):
    HI[_i] = BL[_i] - 1
    LO[_i] = BITV[_i & -_i]
    SIG[_i] = BL[_i] * 16 + LO[_i]


def _ctx(n):
    c = _ctx_cache.get(n)
    if c is not None:
        return c
    nf = n * n
    units = []
    cell_row = []
    cell_col = []
    for i in range(nf):
        r, cc = divmod(i, n)
        cell_row.append(r)
        cell_col.append(cc)
    for r in range(n):
        units.append([r * n + x for x in range(n)])
    for cc in range(n):
        units.append([x * n + cc for x in range(n)])
    c = (units, cell_row, cell_col)
    _ctx_cache[n] = c
    return c


def solve_puzzle(n, givens, ineqs, pairs_gate='minpc3', branch_mode='domdeg', probe_pc=99, restarts=True):
    units, cell_row, cell_col = _ctx(n)
    nf = n * n
    full = (1 << n) - 1
    ineqp = [[] for _ in range(nf)]
    for _k, (a, b) in enumerate(ineqs):
        ineqp[a].append((b, True, _k))
        ineqp[b].append((a, False, _k))
    w_unit = [1] * (2 * n)
    w_ineq = [1] * len(ineqs)
    dom0 = [full] * nf
    for i, g in enumerate(givens):
        if g:
            dom0[i] = 1 << (g - 1)
    if ineqs:
        # longest chains via Kahn topological order
        indeg = [0] * nf
        for a, b in ineqs:
            indeg[b] += 1
        order = []
        stack = [i for i in range(nf) if indeg[i] == 0]
        while stack:
            i = stack.pop()
            order.append(i)
            for (j, smaller, _k) in ineqp[i]:
                if smaller:
                    indeg[j] -= 1
                    if indeg[j] == 0:
                        stack.append(j)
        down = [0] * nf
        up = [0] * nf
        for i in order:
            for (j, smaller, _k) in ineqp[i]:
                if smaller and down[j] < down[i] + 1:
                    down[j] = down[i] + 1
        for i in reversed(order):
            for (j, smaller, _k) in ineqp[i]:
                if not smaller and up[j] < up[i] + 1:
                    up[j] = up[i] + 1
        for i in range(nf):
            lo = down[i]
            hi = n - 1 - up[i]
            if lo or hi < n - 1:
                dom0[i] &= ((1 << (hi + 1)) - 1) & ~((1 << lo) - 1)
    stats = [0]
    budget = [10 ** 9]
    restart_idx = [0]
    class _Restart(Exception):
        pass
    pc_tab = PC
    bitv = BITV
    bl = BL
    sig_t = SIG
    hi_t = HI
    lo_t = LO

    def make_counts(dom):
        posm = [(1 << n) - 1] * (2 * n * n)
        assigns = []
        for i in range(nf):
            d = dom[i]
            if d == full:
                continue
            r = cell_row[i]
            c = cell_col[i]
            ru = r * n
            cu = (n + c) * n
            m = full & ~d
            while m:
                b = m & -m
                m ^= b
                v = bitv[b]
                posm[ru + v] &= ~(1 << c)
                posm[cu + v] &= ~(1 << r)
        for k in range(2 * n * n):
            if pc_tab[posm[k]] == 1:
                u = k // n
                v = k % n
                pos = bitv[posm[k] & -posm[k]]
                if u < n:
                    assigns.append((u * n + pos, 1 << v))
                else:
                    assigns.append((pos * n + (u - n), 1 << v))
        return posm, assigns

    def propagate(dom, posm, queue, assign0=None, assigns0=None):
        crow = cell_row
        ccol = cell_col
        n_l = n
        nf_l = nf
        bitv = BITV
        pc_tab = PC
        sig_t = SIG
        hi_t = HI
        lo_t = LO
        ineqp_l = ineqp
        units_l = units
        inq = bytearray(nf_l)
        stack = []
        for c0 in queue:
            if not inq[c0]:
                stack.append(c0)
                inq[c0] = 1
        assign = []
        if assign0 is not None:
            assign.append(assign0)
        if assigns0:
            assign.extend(assigns0)
        hilo = [-1] * nf_l
        crow = cell_row
        ccol = cell_col

        def set_dom(cell, nd, dom=dom, posm=posm, stack=stack, assign=assign, inq=inq, crow=crow, ccol=ccol, bitv=bitv, pc_tab=pc_tab, w_unit=w_unit):
            d = dom[cell]
            if nd == d:
                return True
            if nd == 0:
                return False
            removed = d & ~nd
            dom[cell] = nd
            r = crow[cell]
            c = ccol[cell]
            ru = r * n
            cu = (n_l + c) * n
            m = removed
            while m:
                b = m & -m
                m ^= b
                v = bitv[b]
                k = ru + v
                posm[k] &= ~(1 << c)
                ck = pc_tab[posm[k]]
                if ck == 0:
                    w_unit[r] += 1
                    return False
                if ck == 1:
                    assign.append((r * n_l + bitv[posm[k] & -posm[k]], b))
                k = cu + v
                posm[k] &= ~(1 << r)
                ck = pc_tab[posm[k]]
                if ck == 0:
                    w_unit[n + c] += 1
                    return False
                if ck == 1:
                    assign.append((bitv[posm[k] & -posm[k]] * n_l + c, b))
            if not inq[cell]:
                stack.append(cell)
                inq[cell] = 1
            return True

        def pairs_scan():
            changed = False
            for u in range(2 * n_l):
                cells = units_l[u]
                seen = []
                for cell in cells:
                    d = dom[cell]
                    if d & (d - 1) and pc_tab[d] == 2:
                        if d in seen:
                            for cell2 in cells:
                                d2 = dom[cell2]
                                if d2 != d and d2 & d:
                                    if not set_dom(cell2, d2 & ~d):
                                        return None
                                    changed = True
                        else:
                            seen.append(d)
                base = u * n
                groups = []
                for v in range(n):
                    if pc_tab[posm[base + v]] == 2:
                        pm = posm[base + v]
                        for gi in range(len(groups)):
                            if groups[gi][0] == pm:
                                groups[gi][1] |= 1 << v
                                break
                        else:
                            groups.append([pm, 1 << v])
                for pm, vmask in groups:
                    if vmask & (vmask - 1):
                        p = pm
                        while p:
                            b = p & -p
                            p ^= b
                            cell = cells[bitv[b]]
                            nd = dom[cell] & vmask
                            if nd != dom[cell]:
                                if not set_dom(cell, nd):
                                    return None
                                changed = True
            return changed

        while True:
            while stack or assign:
                while assign:
                    cell, bit = assign.pop()
                    d = dom[cell]
                    if d == bit:
                        continue
                    if not (d & bit):
                        return False
                    removed = d & ~bit
                    dom[cell] = bit
                    r = crow[cell]
                    c = ccol[cell]
                    ru = r * n
                    cu = (n_l + c) * n
                    m = removed
                    while m:
                        b = m & -m
                        m ^= b
                        v = bitv[b]
                        k = ru + v
                        posm[k] &= ~(1 << c)
                        ck = pc_tab[posm[k]]
                        if ck == 0:
                            return False
                        if ck == 1:
                            assign.append((r * n_l + bitv[posm[k] & -posm[k]], b))
                        k = cu + v
                        posm[k] &= ~(1 << r)
                        ck = pc_tab[posm[k]]
                        if ck == 0:
                            return False
                        if ck == 1:
                            assign.append((bitv[posm[k] & -posm[k]] * n_l + c, b))
                    if not inq[cell]:
                        stack.append(cell)
                        inq[cell] = 1
                if not stack:
                    break
                i = stack.pop()
                inq[i] = 0
                d = dom[i]
                if d == 0:
                    return False
                if d & (d - 1) == 0:
                    v = bitv[d]
                    r = crow[i]
                    c = ccol[i]
                    pm = posm[r * n_l + v] & ~(1 << c)
                    while pm:
                        b = pm & -pm
                        pm ^= b
                        p = r * n_l + bitv[b]
                        nd = dom[p] & ~d
                        if nd == 0:
                            return False
                        dom[p] = nd
                        k = r * n_l + v
                        posm[k] &= ~b
                        ck = pc_tab[posm[k]]
                        if ck == 0:
                            return False
                        if ck == 1:
                            assign.append((r * n_l + bitv[posm[k] & -posm[k]], d))
                        pc_ = ccol[p]
                        k = (n_l + pc_) * n_l + v
                        posm[k] &= ~(1 << r)
                        ck = pc_tab[posm[k]]
                        if ck == 0:
                            return False
                        if ck == 1:
                            assign.append((bitv[posm[k] & -posm[k]] * n_l + pc_, d))
                        if not inq[p]:
                            stack.append(p)
                            inq[p] = 1
                    pm = posm[(n_l + c) * n_l + v] & ~(1 << r)
                    while pm:
                        b = pm & -pm
                        pm ^= b
                        p = bitv[b] * n_l + c
                        nd = dom[p] & ~d
                        if nd == 0:
                            return False
                        dom[p] = nd
                        k = (n_l + c) * n_l + v
                        posm[k] &= ~b
                        ck = pc_tab[posm[k]]
                        if ck == 0:
                            return False
                        if ck == 1:
                            assign.append((bitv[posm[k] & -posm[k]] * n_l + c, d))
                        pr = crow[p]
                        k = pr * n_l + v
                        posm[k] &= ~(1 << c)
                        ck = pc_tab[posm[k]]
                        if ck == 0:
                            return False
                        if ck == 1:
                            assign.append((pr * n_l + bitv[posm[k] & -posm[k]], d))
                        if not inq[p]:
                            stack.append(p)
                            inq[p] = 1
                sig = sig_t[d]
                if sig != hilo[i]:
                    hilo[i] = sig
                    hi_i = hi_t[d]
                    lo_i = lo_t[d]
                    for (j, smaller, _k) in ineqp_l[i]:
                        dj = dom[j]
                        if smaller:
                            nj = dj & ~((1 << (lo_i + 1)) - 1)
                        else:
                            nj = dj & ((1 << hi_i) - 1)
                        if nj != dj:
                            if nj == 0:
                                w_ineq[_k] += 1
                                return False
                            removed = dj & ~nj
                            dom[j] = nj
                            rj = crow[j]
                            cj = ccol[j]
                            ru = rj * n
                            cu = (n_l + cj) * n
                            m = removed
                            while m:
                                b = m & -m
                                m ^= b
                                v = bitv[b]
                                k = ru + v
                                posm[k] &= ~(1 << cj)
                                ck = pc_tab[posm[k]]
                                if ck == 0:
                                    return False
                                if ck == 1:
                                    assign.append((rj * n_l + bitv[posm[k] & -posm[k]], b))
                                k = cu + v
                                posm[k] &= ~(1 << rj)
                                ck = pc_tab[posm[k]]
                                if ck == 0:
                                    return False
                                if ck == 1:
                                    assign.append((bitv[posm[k] & -posm[k]] * n_l + cj, b))
                            if not inq[j]:
                                stack.append(j)
                                inq[j] = 1
            if pairs_gate == 'never':
                return True
            if pairs_gate == 'minpc3':
                has2 = False
                for d in dom:
                    if pc_tab[d] == 2:
                        has2 = True
                        break
                if has2:
                    return True
            r = pairs_scan()
            if r is None:
                return False
            if not r:
                return True

    def search(dom, posm, queue, assign0=None, assigns0=None):
        stats[0] += 1
        if stats[0] > budget[0]:
            raise _Restart
        pc_tab = PC
        bitv = BITV
        crow = cell_row
        ccol = cell_col
        ineqp_l = ineqp
        n_l = n
        nf_l = nf
        if not propagate(dom, posm, queue, assign0=assign0, assigns0=assigns0):
            return None
        pcs = list(map(pc_tab.__getitem__, dom))
        bestpc = 99
        cand = []
        open_cells = []
        row_open = [0] * n_l
        col_open = [0] * n_l
        for i in range(nf_l):
            pc = pcs[i]
            if pc > 1:
                row_open[crow[i]] += 1
                col_open[ccol[i]] += 1
                open_cells.append(i)
                if pc < bestpc:
                    bestpc = pc
                    cand = [i]
                elif pc == bestpc:
                    cand.append(i)
        if bestpc == 99:
            return dom
        if branch_mode == 'wdeg':
            best = -1
            bratio = 1e18
            for i in range(nf_l):
                pc = pcs[i]
                if pc > 1:
                    r = crow[i]
                    c = ccol[i]
                    deg = w_unit[r] + w_unit[n + c]
                    for (j, _s, _k) in ineqp_l[i]:
                        if pcs[j] > 1:
                            deg += w_ineq[_k]
                    ratio = pc / deg
                    if ratio < bratio:
                        bratio = ratio
                        best = i
        elif branch_mode == 'domdeg':
            best = -1
            bpc = 1
            bdeg = 1
            for i in open_cells:
                pc = pcs[i]
                deg = row_open[crow[i]] + col_open[ccol[i]] - 2
                for (j, _s, _k) in ineqp_l[i]:
                    if pcs[j] > 1:
                        deg += 1
                if best < 0 or pc * bdeg < bpc * deg:
                    bpc = pc
                    bdeg = deg
                    best = i
        else:
            best = cand[0]
            bd = -1
            for i in cand:
                s = row_open[cell_row[i]] + col_open[cell_col[i]]
                if s > bd:
                    bd = s
                    best = i
        ru = crow[best] * n
        cu = (n_l + ccol[best]) * n
        scored = []
        d = dom[best]
        while d:
            bit = d & -d
            d ^= bit
            v = bitv[bit]
            scored.append((pc_tab[posm[ru + v]] + pc_tab[posm[cu + v]], bit))
        scored.sort()
        if restart_idx[0] and len(scored) > 1:
            k = restart_idx[0] % len(scored)
            scored = scored[k:] + scored[:k]
        if bestpc >= probe_pc:
            probed = []
            for _, bit in scored:
                d2 = dom[:]
                p2 = posm[:]
                if propagate(d2, p2, [], assign0=(best, bit)):
                    probed.append((sum(map(pc_tab.__getitem__, d2)), d2, p2))
            if not probed:
                return None
            probed.sort(key=lambda x: -x[0])
            for _, d2, p2 in probed:
                r = search(d2, p2, [])
                if r is not None:
                    return r
            return None
        last = len(scored) - 1
        for idx in range(len(scored)):
            bit = scored[idx][1]
            if idx == last:
                return search(dom, posm, [], assign0=(best, bit))
            d2 = dom[:]
            p2 = posm[:]
            r = search(d2, p2, [], assign0=(best, bit))
            if r is not None:
                return r
        return None

    posm0, assigns0 = make_counts(dom0)
    queue0 = [i for i in range(nf) if dom0[i] != full or ineqp[i]]
    if restarts:
        sol = None
        if propagate(dom0, posm0, queue0, assigns0=assigns0):
            root_dom = dom0[:]
            root_posm = posm0[:]
            b = 80
            while True:
                stats[0] = 0
                budget[0] = b
                try:
                    sol = search(root_dom[:], root_posm[:], [])
                    break
                except _Restart:
                    restart_idx[0] += 1
                    b = int(b * 1.6) + 1
                    if b > 20000:
                        budget[0] = 10 ** 9
                        sol = search(root_dom[:], root_posm[:], [])
                        break
    else:
        sol = search(dom0, posm0, queue0, assigns0=assigns0)
    if sol is None:
        sol = dom0
    dig = ('', '1', '2', '3', '4', '5', '6', '7', '8')
    lines = []
    for r in range(n):
        lines.append(' '.join(dig[bl[sol[r * n + c]]] for c in range(n)))
    return '\n'.join(lines)


def solve_all(data, **kw):
    p = 0
    t = data[p]
    p += 1
    out = []
    for _ in range(t):
        n = data[p]
        k = data[p + 1]
        p += 2
        nn = n * n
        givens = data[p:p + nn]
        p += nn
        ineqs = []
        for _ in range(k):
            ineqs.append((data[p] * n + data[p + 1], data[p + 2] * n + data[p + 3]))
            p += 4
        out.append(solve_puzzle(n, givens, ineqs, **kw))
    return '\n'.join(out) + '\n'


def main():
    ind = os.environ.get('MAKEFUN_INPUT_DIR', '/input')
    outd = os.environ.get('MAKEFUN_OUTPUT_DIR', '/output')
    name = None
    try:
        for fn in os.listdir(ind):
            if fn.endswith('.in'):
                name = fn
                break
    except OSError:
        name = None
    if name is None:
        data = list(map(int, sys.stdin.buffer.read().split()))
        sys.stdout.write(solve_all(data))
        return
    with open(os.path.join(ind, name), 'rb') as f:
        raw = f.read()
    data = list(map(int, raw.split()))
    text = solve_all(data)
    with open(os.path.join(outd, name[:-3] + '.out'), 'w') as f:
        f.write(text)


main()
