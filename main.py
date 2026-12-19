import os
import sys

# Futoshiki solver: all cell domains packed into one big int, 9 bits per cell
# (bits 0..7 hold values 1..8, bit 8 is a SWAR guard). Propagation uses
# whole-grid bit-parallel operations: naked-single elimination via row/column
# union folds, inequality bound pruning via per-field min/max extraction, and
# hidden singles via SWAR count folds. Search branches on the cell with the
# fewest candidates (MRV), found with SWAR popcounts.

_cache = {}


def _consts(n):
    c = _cache.get(n)
    if c is not None:
        return c
    nf = n * n
    ones = 0
    for i in range(nf):
        ones |= 1 << (9 * i)
    guards = ones << 8
    m = ones * 0xFF
    fulln = ones * ((1 << n) - 1)
    m1 = ones * 0x55
    m2 = ones * 0x33
    m3 = ones * 0x0F
    fm = [0x1FF << (9 * i) for i in range(nf)]
    firstcol9 = 0
    firstcol_g = 0
    firstrow9 = 0
    firstrow_g = 0
    for r in range(n):
        firstcol9 |= 0x1FF << (9 * r * n)
        firstcol_g |= 1 << (9 * r * n + 8)
    for cc in range(n):
        firstrow9 |= 0x1FF << (9 * cc)
        firstrow_g |= 1 << (9 * cc + 8)
    steps = []
    s = 1
    while s < n:
        steps.append(s)
        s <<= 1
    rm = {}
    lm = {}
    cm = {}
    um = {}
    rmb = {}
    cmb = {}
    for s in steps:
        a = b = d = e = f = g = 0
        for i in range(nf):
            r, cc = divmod(i, n)
            if cc < n - s:
                a |= 0x1FF << (9 * i)
                f |= 0xF << (9 * i)
            if cc >= s:
                b |= 0x1FF << (9 * i)
            if r < n - s:
                d |= 0x1FF << (9 * i)
                g |= 0xF << (9 * i)
            if r >= s:
                e |= 0x1FF << (9 * i)
        rm[s] = a
        lm[s] = b
        cm[s] = d
        um[s] = e
        rmb[s] = f
        cmb[s] = g
    c = (ones, guards, m, fulln, m1, m2, m3, fm, firstcol9, firstcol_g,
         firstrow9, firstrow_g, steps, rm, lm, cm, um, rmb, cmb)
    _cache[n] = c
    return c


def solve_puzzle(n, givens, ineqs):
    (ones, guards, m, fulln, m1, m2, m3, fm, firstcol9, firstcol_g,
     firstrow9, firstrow_g, steps, rm, lm, cm, um, rmb, cmb) = _consts(n)
    shn = 9 * n

    ma = mc = me = mg = 0
    extra = []
    for a, b in ineqs:
        if b == a + 1 and a % n != n - 1:
            ma |= fm[a]
        elif a == b + 1 and b % n != n - 1:
            mc |= fm[a]
        elif b == a + n:
            me |= fm[a]
        elif a == b + n:
            mg |= fm[a]
        else:
            extra.append((a, b))
    mb = ma << 9
    md = mc >> 9
    mf = me << shn
    mh = mg >> shn

    d0 = fulln
    for i, g in enumerate(givens):
        if g:
            d0 = (d0 & ~fm[i]) | (1 << (9 * i + g - 1))

    def row_bcast(sv):
        u = sv
        for s in steps:
            u |= (u >> (9 * s)) & rm[s]
        u &= firstcol9
        for s in steps:
            u |= (u << (9 * s)) & lm[s]
        return u

    def col_bcast(sv):
        u = sv
        for s in steps:
            u |= (u >> (shn * s)) & cm[s]
        u &= firstrow9
        for s in steps:
            u |= (u << (shn * s)) & um[s]
        return u

    def naked(d):
        t = (d | guards) - ones
        nz = t & ~d & guards
        if nz != guards:
            return None
        has2 = d & t
        has2nz = ((has2 | guards) - ones) & ~has2 & guards
        sing_g = nz & ~has2nz
        sing_full = sing_g - (sing_g >> 8)
        sv = d & sing_full
        ur = row_bcast(sv)
        uc = col_bcast(sv)
        sc = sv.bit_count()
        if (ur & firstcol9).bit_count() != sc:
            return None
        if (uc & firstrow9).bit_count() != sc:
            return None
        d &= ~((ur | uc) & ~sing_full)
        t = (d | guards) - ones
        if t & ~d & guards != guards:
            return None
        return d

    def ineq(d):
        x = d
        x = (x | (x >> 1)) & m
        x = (x | (x >> 2)) & m
        x = (x | (x >> 4)) & m
        hi = x & ~(x >> 1) & m
        t = (d | guards) - ones
        lo = d & ~t & m
        below = ((hi | guards) - ones) & m
        above = m & ~(lo | (((lo | guards) - ones) & m))
        if ma:
            d &= ~ma | (below >> 9)
            d &= ~mb | (above << 9)
        if mc:
            d &= ~mc | (below << 9)
            d &= ~md | (above >> 9)
        if me:
            d &= ~me | (below >> shn)
            d &= ~mf | (above << shn)
        if mg:
            d &= ~mg | (below << shn)
            d &= ~mh | (above >> shn)
        t = (d | guards) - ones
        if t & ~d & guards != guards:
            return None
        for a, b in extra:
            da = (d >> (9 * a)) & 0xFF
            db = (d >> (9 * b)) & 0xFF
            na = da & ((1 << (db.bit_length() - 1)) - 1)
            nb = db & ~((1 << ((da & -da).bit_length())) - 1) & 0xFF
            if na == 0 or nb == 0:
                return None
            if na != da:
                d = (d & ~fm[a]) | (na << (9 * a))
            if nb != db:
                d = (d & ~fm[b]) | (nb << (9 * b))
        return d

    def hidden(d):
        for v in range(n):
            bv = (d >> v) & ones
            # rows
            x = bv
            for s in steps:
                x += (x >> (9 * s)) & rmb[s]
            xc = x & firstcol9
            nz = ((xc | guards) - ones) & ~xc & guards
            if firstcol_g & ~nz:
                return None
            t2 = xc ^ ones
            nz2 = ((t2 | guards) - ones) & ~t2 & guards
            eq1 = firstcol_g & ~nz2
            if eq1:
                full = eq1 - (eq1 >> 8)
                for s in steps:
                    full |= (full << (9 * s)) & lm[s]
                h = ((bv << 8) - bv) & full
                d = (d & ~h) | ((ones << v) & h)
                bv = (d >> v) & ones
            # columns
            x = bv
            for s in steps:
                x += (x >> (shn * s)) & cmb[s]
            xc = x & firstrow9
            nz = ((xc | guards) - ones) & ~xc & guards
            if firstrow_g & ~nz:
                return None
            t2 = xc ^ ones
            nz2 = ((t2 | guards) - ones) & ~t2 & guards
            eq1 = firstrow_g & ~nz2
            if eq1:
                full = eq1 - (eq1 >> 8)
                for s in steps:
                    full |= (full << (shn * s)) & um[s]
                h = ((bv << 8) - bv) & full
                d = (d & ~h) | ((ones << v) & h)
        return d

    def propagate(d):
        while True:
            while True:
                prev = d
                d = naked(d)
                if d is None:
                    return None
                d = ineq(d)
                if d is None:
                    return None
                if d == prev:
                    break
            d2 = hidden(d)
            if d2 is None:
                return None
            if d2 == d:
                return d
            d = d2

    def search(d):
        d = propagate(d)
        if d is None:
            return None
        pc = d - ((d >> 1) & m1)
        pc = (pc & m2) + ((pc >> 2) & m2)
        pc = (pc + (pc >> 4)) & m3
        t = pc ^ ones
        nz = ((t | guards) - ones) & ~t & guards
        if nz == 0:
            return d
        cell = -1
        for k in range(2, n + 1):
            t = pc ^ (ones * k)
            nz = ((t | guards) - ones) & ~t & guards
            eq = guards & ~nz
            if eq:
                cell = ((eq & -eq).bit_length() - 9) // 9
                break
        sh = 9 * cell
        dom = (d >> sh) & 0xFF
        base = d & ~fm[cell]
        while dom:
            bit = dom & -dom
            dom ^= bit
            r = search(base | (bit << sh))
            if r is not None:
                return r
        return None

    sol = search(d0)
    if sol is None:
        sol = d0
    dig = ('', '1', '2', '3', '4', '5', '6', '7', '8')
    lines = []
    for r in range(n):
        row = []
        for cc in range(n):
            f = (sol >> (9 * (r * n + cc))) & 0xFF
            row.append(dig[f.bit_length()])
        lines.append(' '.join(row))
    return '\n'.join(lines)


def solve_all(data):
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
        out.append(solve_puzzle(n, givens, ineqs))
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
