"""Hermetic pure-stdlib numerical verifier for the Ouroboros manuscript.

Computes and verifies the 17 script-checked groups (exact tables, symbolic
progression checks, the 4D lattice enumeration and its screen against
`inputs/screen.csv`, tilted even-base certificates, and
10,000-window [7, 10^15) summary validation on `inputs/windows.csv.gz`);
historical C/GMP sweeps and 2^72-capped inverse counts lie outside this script.
"""

# Standard Library
from collections import Counter
import csv
from decimal import Decimal, localcontext
from fractions import Fraction
import gzip
import itertools
import math
from pathlib import Path

# First Party
from ouropen_emit import Emitter

DIGITS = (1, 3, 5, 7, 9)
DELTA = (5, 1, 7, 3, 9)
_HERE = Path(__file__).resolve().parent


def step_dec(n: int) -> int:
    return n // 2 if n % 2 == 0 else (n % 10) * n + 1


def drop_dec(start: int) -> tuple[int, int, int]:
    n = step_dec(start)
    steps = 1
    peak = max(n, start)
    while n >= start:
        n = step_dec(n)
        steps += 1
        peak = max(n, peak)
    return steps, n, peak.bit_length()


def root_floor(num: int, den: int, exp: int) -> int:
    lo, hi = 0, 1
    while hi**exp * den <= num:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**exp * den <= num:
            lo = mid
        else:
            hi = mid
    return lo


def even_base_chain(b: int):
    odds = tuple(range(1, b, 2))
    mat = {r: {s: Fraction(0) for s in odds} for r in odds}
    if b % 4 == 0:
        for r in odds:
            for lift in (r, r + b):
                nxt = ((r * lift + 1) // 2) % b
                mat[r][nxt] += Fraction(1, 2)
        return odds, mat, 1
    half = b // 2
    inv2 = pow(2, -1, half)
    for r in odds:
        val = (r * r + 1) % half
        if val == 0:
            mat[r][half] = Fraction(1)
            continue
        seq, seen, cur = [], set(), val
        while True:
            cur = (cur * inv2) % half
            if cur in seen:
                break
            seen.add(cur)
            seq.append(cur)
        period = len(seq)
        denom = (1 << period) - 1
        for j, c in enumerate(seq):
            nxt = c if c % 2 == 1 else c + half
            mat[r][nxt] += Fraction(1 << (period - 1 - j), denom)
    return odds, mat, 2


def closed_classes(states, mat):
    adj = {u: [v for v in states if mat[u][v] > 0] for u in states}
    reach = {}
    for u in states:
        vis, stk = {u}, [u]
        while stk:
            cur = stk.pop()
            for nxt in adj[cur]:
                if nxt not in vis:
                    vis.add(nxt)
                    stk.append(nxt)
        reach[u] = vis
    seen, out = set(), []
    for u in states:
        if u in seen:
            continue
        scc = sorted(v for v in states if v in reach[u] and u in reach[v])
        seen.update(scc)
        if all(reach[x].issubset(scc) for x in scc):
            out.append(tuple(scc))
    return out


def solve_stationary(rec, mat):
    n = len(rec)
    rows = [
        [mat[rec[i]][rec[j]] - (i == j) for i in range(n)] + [Fraction(0)]
        for j in range(n - 1)
    ]
    rows.append([Fraction(1)] * n + [Fraction(1)])
    for col in range(n):
        piv = next(r for r in range(col, n) if rows[r][col] != 0)
        rows[col], rows[piv] = rows[piv], rows[col]
        div = rows[col][col]
        rows[col] = [x / div for x in rows[col]]
        for r in range(n):
            if r != col and rows[r][col] != 0:
                fac = rows[r][col]
                rows[r] = [x - fac * y for x, y in zip(rows[r], rows[col])]
    law = {rec[i]: rows[i][-1] for i in range(n)}
    for e in rec:
        if sum(law[d] * mat[d][e] for d in rec) != law[e]:
            raise ValueError('stationary law check failed')
    return law


def exact_pk_even(b: int, k: int) -> Fraction:
    if b % 4 == 0:
        half = b // 2
        dist = {(r, 1): Fraction(1, b) for r in range(1, b, 2)}
        for step in range(1, k + 1):
            thresh = 1 << step
            nxt: dict[tuple[int, int], Fraction] = {}
            for (r, prod), prob in dist.items():
                nprod = prod * r
                if nprod <= thresh:
                    continue
                c = ((r * r + 1) // 2) % b
                for nr in (c, (c + half) % b):
                    nxt[(nr, nprod)] = nxt.get((nr, nprod), Fraction(0)) + (
                        prob / 2
                    )
            dist = nxt
        return sum(dist.values(), Fraction(0))
    m = b // 2
    inv2 = pow(2, -1, m)
    dist = {(s, 1): Fraction(1, m) for s in range(m)}
    for step in range(1, k + 1):
        thresh = 1 << step
        nxt = {}
        for (s, prod), prob in dist.items():
            if prod > thresh:
                ns = (s * inv2) % m
                nxt[(ns, prod)] = nxt.get((ns, prod), Fraction(0)) + prob / 2
            d_s = s if s % 2 == 1 else s + m
            nprod = prod * d_s
            if nprod > thresh:
                ns = ((s * s + 1) * inv2) % m
                nxt[(ns, nprod)] = (
                    nxt.get((ns, nprod), Fraction(0)) + prob / 2
                )
        dist = nxt
    return sum(dist.values(), Fraction(0))


def power_up(ratio, exponent):
    """Rational upper bound for ratio**exponent, rounded up at 10^-12."""
    ratio, unit = Fraction(ratio), 10**12
    num, den = exponent.numerator, exponent.denominator
    pw = ratio**num * unit**den
    return Fraction(root_floor(pw.numerator, pw.denominator, den) + 1, unit)


def shortcut_moves(b: int, z: int):
    """Two equally likely (next state, multiplier) moves of the shortcut."""
    if b % 4 == 0:
        c = ((z * z + 1) // 2) % b
        return [(c, z), ((c + b // 2) % b, z)]
    m = b // 2
    inv2 = pow(2, -1, m)
    digit = z if z % 2 == 1 else z + m
    return [(z * inv2 % m, 1), ((z * z + 1) * inv2 % m, digit)]


def decay_certificate(b: int, tilt: Fraction, w: dict):
    """(const, lam) with p_k(b) <= const * lam^k for all k >= 1.

    Requires an even b, a positive tilt and exact weights w (int or Fraction),
    all positive, whose keys are exactly the initial states of the chain: the odd
    residues mod b if 4 divides b, and all residues mod b/2 if not. The function
    does not check this; the calls below satisfy it.
    """
    start = Fraction(1, b if b % 4 == 0 else b // 2)
    lam = max(
        sum(power_up(Fraction(q, 2), tilt) * w[t] for t, q in shortcut_moves(b, z))
        / (2 * w[z])
        for z in w
    )
    return start * sum(w.values()) / min(w.values()), lam


def survival_certificate(b: int, tilt: Fraction, w: dict, steps: int) -> Fraction:
    """Lower bound for p_infty(b); w must give a supermartingale.

    The requirements on tilt and w are those of decay_certificate.
    """
    start = Fraction(1, b if b % 4 == 0 else b // 2)
    for z in w:
        mean = sum(
            power_up(Fraction(2, q), tilt) * w[t] for t, q in shortcut_moves(b, z)
        ) / 2
        if mean > w[z]:
            raise ValueError(f'not a supermartingale at state {z} of base {b}')
    paths = {(z, 1): start for z in w}
    for j in range(1, steps + 1):
        nxt: dict[tuple[int, int], Fraction] = {}
        for (z, prod), mass in paths.items():
            for t, q in shortcut_moves(b, z):
                if prod * q > 1 << j:
                    key = (t, prod * q)
                    nxt[key] = nxt.get(key, Fraction(0)) + mass / 2
        paths = nxt
    low = min(w.values())
    return sum(
        mass * max(0, 1 - power_up(Fraction(1 << steps, prod), tilt) * w[z] / low)
        for (z, prod), mass in paths.items()
    )


def lattice_box_points(x_min: int, cap: int, scale: int):
    """All (K, a, e, c) with K <= cap in the box of the lattice-box lemma.

    The vectors (a, e, c, F) with F = K*scale - a*l3 - e*l5 - c*l7 form a
    lattice of determinant `scale`. At scale 2^58 the fixed
    BASIS spans it, because its determinant is +-scale, which is checked below; coefficient ranges over the box are
    then short and are searched completely.
    """
    with localcontext() as ctx:
        ctx.prec = 60
        log2 = Decimal(2).ln()
        lams = [int(scale * Decimal(q).ln() / log2) for q in (3, 5, 7)]
    basis = [
        (2145, -138, -424),
        (-2054, 2296, -3023),
        (-682, -789, -2917),
        (-1725, -6626, -6),
    ]
    rows = []
    for vec in basis:
        f = -sum(u * lam for u, lam in zip(vec, lams)) % scale
        rows.append([*vec, f - scale if 2 * f > scale else f])
    # Gauss-Jordan: inverse and determinant of the basis matrix
    det = Fraction(1)
    mat = [
        [Fraction(v) for v in row] + [Fraction(i == j) for j in range(4)]
        for i, row in enumerate(rows)
    ]
    for i in range(4):
        piv = next(j for j in range(i, 4) if mat[j][i])
        if piv != i:
            mat[i], mat[piv] = mat[piv], mat[i]
            det = -det
        det *= mat[i][i]
        mat[i] = [v / mat[i][i] for v in mat[i]]
        for j in range(4):
            if j != i:
                mat[j] = [v - mat[j][i] * u for v, u in zip(mat[j], mat[i])]
    if abs(det) != scale:
        raise ValueError('basis does not span the lattice')
    f_top = math.ceil(Fraction(3 * cap * scale, 2 * x_min)) + cap - 1
    tops = [Fraction(cap * scale, lam) for lam in lams] + [Fraction(f_top)]
    ranges = []
    for col in range(4, 8):
        ends = [mat[i][col] * tops[i] for i in range(4)]
        ranges.append(range(
            math.ceil(sum(min(v, 0) for v in ends)),
            math.floor(sum(max(v, 0) for v in ends)) + 1,
        ))
    points = []
    for coef in itertools.product(*ranges):
        a, e, c, f = (
            sum(k * row[i] for k, row in zip(coef, rows)) for i in range(4)
        )
        if min(a, e, c) < 0 or not 1 <= f <= f_top:
            continue
        k, rest = divmod(f + a * lams[0] + e * lams[1] + c * lams[2], scale)
        if rest:
            raise ValueError('point outside the lattice')
        if k <= cap:
            points.append((k, a, e, c))
    return points


def gap_ok(point, x_min: int) -> bool:
    """0 < x_min * Lambda < K for Lambda = K log 2 - log(3^a 5^e 7^c)."""
    k, a, e, c = point
    with localcontext() as ctx:
        ctx.prec = 60
        gap = x_min * (
            k * Decimal(2).ln() - a * Decimal(3).ln()
            - e * Decimal(5).ln() - c * Decimal(7).ln()
        )
        return 0 < gap < k


def is_rooted_odd(b: int) -> bool:
    rem = b
    p = 3
    while p * p <= rem:
        if rem % p == 0:
            if p % 4 == 3:
                return False
            while rem % p == 0:
                rem //= p
        p += 2
    return rem == 1 or rem % 4 == 1


def analyze_odd_base(b: int, step_cap: int = 2000, solve_exact: bool = False):
    inv2 = pow(2, -1, b)
    stretch_end: dict[int, tuple | None] = {x: None for x in range(1, b)}
    runaway: set[int] = set()
    caps = [c for c in (40, 160, 500, step_cap) if c < step_cap] + [step_cap]
    for cap in caps:
        pending = [x for x in range(1, b) if stretch_end[x] is None]
        if not pending:
            break
        histories = {}
        for x in pending:
            cx, cc, cj = x, 1, 1
            hist = []
            seen_x: dict[int, list[tuple[int, int]]] = {}
            end = None
            for _ in range(cap):
                if cx == 0:
                    end = ('TRAP',)
                    break
                if cj == 0:
                    end = ('ZERO', cx)
                    break
                if (cc & 1) and cj >= 1 and cx in runaway:
                    end = ('RUN',)
                    runaway.add(x)
                    break
                prev_list = seen_x.get(cx)
                if prev_list is not None:
                    for pc, pj in prev_list:
                        if pj <= cj and (cc & ((1 << pj) - 1)) == pc:
                            end = ('RUN',)
                            runaway.add(x)
                            break
                if end is not None:
                    break
                hist.append((cx, cc, cj))
                seen_x.setdefault(cx, []).append((cc, cj))
                if cc % 2 == 0:
                    cx = (cx * inv2) % b
                    cc >>= 1
                    cj -= 1
                else:
                    av = (cx & -cx).bit_length() - 1
                    nj = cj + av
                    cc = (cx * cc + 1) & ((1 << nj) - 1)
                    cx = (cx * cx + 1) % b
                    cj = nj
            histories[x] = hist
            stretch_end[x] = end
        changed = True
        while changed:
            changed = False
            for x in pending:
                if stretch_end[x] is None and any(
                    (yc & 1) and yj >= 1 and yx in runaway
                    for yx, yc, yj in histories[x]
                ):
                    stretch_end[x] = ('RUN',)
                    runaway.add(x)
                    changed = True

    unresolved = [x for x in range(1, b) if stretch_end[x] is None]
    if unresolved:
        return {'status': 'unresolved'}

    rev: dict[int, list[int]] = {x: [] for x in range(1, b)}
    can_trap, can_run = set(), set()
    for x in range(1, b):
        rev[(x * inv2) % b].append(x)
        end = stretch_end[x]
        if end[0] == 'TRAP':
            can_trap.add(x)
        elif end[0] == 'RUN':
            can_run.add(x)
        else:
            rev[end[1]].append(x)

    def bfs_back(seeds):
        vis = set(seeds)
        stk = list(seeds)
        while stk:
            u = stk.pop()
            for v in rev[u]:
                if v not in vis:
                    vis.add(v)
                    stk.append(v)
        return vis

    reach_trap = bfs_back(can_trap)
    reach_run = bfs_back(can_run)
    reach_any = reach_trap | reach_run
    if len(reach_any) < b - 1:
        status = 'wandering'
    elif not reach_run:
        status = 'certain'
    else:
        status = 'split'

    out: dict = {'status': status}
    if not solve_exact:
        return out

    states = list(range(1, b))

    def solve_abs(tag: str) -> Fraction:
        reach = reach_trap if tag == 'TRAP' else reach_run
        active = sorted(reach)
        if not active:
            return Fraction(1, b) if tag == 'TRAP' else Fraction(0)
        idx = {x: i for i, x in enumerate(active)}
        n = len(active)
        rows = []
        for x in active:
            row = [Fraction(0)] * (n + 1)
            row[idx[x]] = Fraction(1)
            nxt_e = (x * inv2) % b
            if nxt_e in idx:
                row[idx[nxt_e]] -= Fraction(1, 2)
            end = stretch_end[x]
            if end[0] == tag:
                row[n] += Fraction(1, 2)
            elif end[0] == 'ZERO' and end[1] in idx:
                row[idx[end[1]]] -= Fraction(1, 2)
            rows.append(row)
        for col in range(n):
            piv = next(r for r in range(col, n) if rows[r][col] != 0)
            rows[col], rows[piv] = rows[piv], rows[col]
            div = rows[col][col]
            rows[col] = [v / div for v in rows[col]]
            for r in range(n):
                if r != col and rows[r][col] != 0:
                    fac = rows[r][col]
                    rows[r] = [v - fac * w for v, w in zip(rows[r], rows[col])]
        total = Fraction(1) if tag == 'TRAP' else Fraction(0)
        for i in range(n):
            total += rows[i][n]
        return total / b

    out['tau'] = solve_abs('TRAP')
    out['rho'] = solve_abs('RUN')
    return out


def main() -> None:
    em = Emitter()

    # 1. Opening decimal starts (Box 1) & base-5/base-17 examples (Box 2)
    box1 = {}
    for start in (1, 5, 7, 31):
        n, path = start, [start]
        while len(path) == 1 or n not in (1, 5):
            n = step_dec(n)
            path.append(n)
        box1[start] = (n, len(path) - 1, max(path))
    em.check(
        'box1_decimal_starts',
        box1 == {1: (1, 2, 2), 5: (5, 6, 40), 7: (5, 40, 2576), 31: (1, 6, 32)},
        str(box1),
    )
    em.emit('start7_steps', box1[7][1])
    em.emit('start7_peak', box1[7][2])

    # Symbolic base-17 progression 34q + 33
    a17, c17 = 34, 33
    for d in (16, 2, 5, 0, 0, 0, 0, 8, 14, 10):
        if d:
            if not (a17 % 34 == 0 and c17 % 2 == 1 and c17 % 17 == d):
                raise ValueError('base-17 symbolic step failed')
            a17, c17 = d * a17, d * c17 + 1
        else:
            if not (a17 % 2 == 0 and c17 % 2 == 0):
                raise ValueError('base-17 symbolic halving failed')
            a17, c17 = a17 // 2, c17 // 2
    em.check(
        'box2_base17_runaway',
        (a17, c17) == (34 * 11200, 33 * 11200 + 1271),
        f'a={a17}, c={c17}',
    )
    em.emit('base17_mult', a17 // 34)
    em.emit('base17_shift', c17 - 33 * 11200)
    em.emit('base17_image33', c17)

    # 2. Base-4 conjugacy check for 0 <= y < 10,000
    def f4(n: int) -> int:
        return n // 2 if n % 2 == 0 else (n % 4) * n + 1

    def tc(y: int) -> int:
        return y // 2 if y % 2 == 0 else (3 * y + 1) // 2

    b4_count = sum(
        1
        for y in range(10_000)
        if f4(2 * y + 1) % 4 == 2 and f4(f4(2 * y + 1)) == 2 * tc(y) + 1
    )
    em.check('base4_conjugacy_10k', b4_count == 10_000, f'checked {b4_count} cases')
    em.emit('base4_checked_y', b4_count)

    # 3. Base-10 tilted matrix, stationary law, and k=10 parity coding
    u = (1000000, 837748, 965453, 964025, 944908)
    stationary = (5, 3, 1, 4, 2)
    den = 10**12
    upper = {d: 1 + root_floor(den**100 * d**11, 2**11, 100) for d in DIGITS}
    ratios = []
    for r, d in enumerate(DELTA):
        ev, od = (3 * r) % 5, (3 * (r * r + 1)) % 5
        ratios.append(Fraction(upper[1] * u[ev] + upper[d] * u[od], 2 * den * u[r]))
    pref_t = Fraction(sum(u), 5 * min(u))
    em.check(
        'base10_tilted_matrix',
        max(ratios) < Fraction(996423, 10**6)
        and pref_t == Fraction(2356067, 2094370)
        and pref_t < Fraction(1124953, 10**6),
        f'max_row={float(max(ratios)):.8f}, C={pref_t}',
    )
    em.emit('terras_c_num', pref_t.numerator)
    em.emit('terras_c_den', pref_t.denominator)

    # k=10 parity coding check
    codes, bad_k10 = set(), 0
    for n in range(5 * (1 << 10)):
        x, bits, prod = n, 0, 1
        for _ in range(10):
            bits = 2 * bits + (x % 2)
            if x % 2:
                prod *= x % 10
                x = ((x % 10) * x + 1) // 2
            else:
                x //= 2
        codes.add((n % 5, bits))
        bad_k10 += prod >= (1 << 10)
    em.check('base10_k10_coding', len(codes) == 5120 and bad_k10 == 2102, f'{bad_k10}/5120')

    # 4. 50-digit Decimal Cramer-Lundberg root rho(M_theta) = 1
    with localcontext() as ctx:
        ctx.prec = 50
        half = Decimal('0.5')

        def perron_bounds(t_dec: Decimal) -> tuple[Decimal, Decimal]:
            M = [[Decimal(0)] * 5 for _ in range(5)]
            w_even = half * (half**t_dec)
            for r in range(5):
                M[r][(3 * r) % 5] += w_even
                M[r][(3 * (r * r + 1)) % 5] += half * ((Decimal(DELTA[r]) * half) ** t_dec)
            v = [Decimal(1)] * 5
            for _ in range(250):
                nv = [sum(M[r][c] * v[c] for c in range(5)) for r in range(5)]
                s = sum(nv)
                v = [x / s for x in nv]
            rs = [sum(M[r][c] * v[c] for c in range(5)) / v[r] for r in range(5)]
            return min(rs), max(rs)

        _, lo_max = perron_bounds(Decimal('0.218864'))
        hi_min, _ = perron_bounds(Decimal('0.218865'))
    em.check(
        'cramer_lundberg_root',
        lo_max < Decimal(1) < hi_min,
        f'rho(0.218864)<={lo_max:.8f} < 1 < {hi_min:.8f}<=rho(0.218865)',
    )

    # 5. Quartic roots a1, a, gamma, beta, lambda, alpha, prefactor, suffix dims
    with localcontext() as ctx:
        ctx.prec = 45
        one = Decimal(1)

        def bisect_inc(fn, lo=Decimal(0), hi=Decimal(1)):
            for _ in range(140):
                mid = (lo + hi) / 2
                if fn(mid) < one:
                    lo = mid
                else:
                    hi = mid
            return (lo + hi) / 2

        a1 = bisect_inc(lambda x: x + x**4)
        a_star = bisect_inc(lambda x: x + 2 * x**4)
        ln2 = Decimal(2).ln()
        gamma = -a1.ln() / ln2
        beta = -a_star.ln() / ln2
        lam = one / a_star
        pref_beta = ((one + a_star) / (one - a_star)) / (Decimal(15) ** beta)
        haus_ub = a_star ** (-2) + a_star
        dim_e10 = (Decimal(5).ln() + lam.ln()) / Decimal(10).ln()
        # Branching-model root alpha in (0, 1) of a + (1 + 35^(alpha-1))*a^4 = 1
        lo_a, hi_a = Decimal('0.49'), Decimal('0.51')
        for _ in range(140):
            mid = (lo_a + hi_a) / 2
            am = Decimal(2) ** (-mid)
            lhs = am + (one + Decimal(35) ** (mid - one)) * (am**4)
            if lhs > one:
                lo_a = mid
            else:
                hi_a = mid
        alpha = (lo_a + hi_a) / 2

    em.check(
        'quartic_and_cantor_constants',
        Decimal('0.464958') < gamma < Decimal('0.464959')
        and Decimal('0.626382135') < beta < Decimal('0.626382145')
        and Decimal('0.49944778') < alpha < Decimal('0.49944779')
        and pref_beta < Decimal('0.858')
        and haus_ub < Decimal('3.031')
        and Decimal('0.887529815') < dim_e10 < Decimal('0.887529825'),
        f'gamma={gamma:.6f}, beta={beta:.8f}, alpha={alpha:.10f}, pref={pref_beta:.6f}',
    )
    em.emit('gamma_6dp', f'{gamma:.6f}')
    em.emit('beta_8dp', f'{beta:.8f}')
    em.emit('alpha_10dp', f'{alpha:.10f}')
    em.emit('dim_e10_8dp', f'{dim_e10:.8f}')
    em.emit('lambda_6dp', f'{lam:.6f}')

    # 6. 4-state DFA depth-16 live counts & direct counts N1(10^3..10^5)
    # Recurrence N_h = N_{h-1} + 2*N_{h-4} from states S0,S1,S2,S3
    s0, s1, s2, s3 = 1, 0, 0, 0
    for _ in range(16):
        s0, s1, s2, s3 = s0 + 2 * s3, s0, s1, s2
    live1_16 = s0 + s1 + s2 + s3
    s0, s1, s2, s3 = 0, 1, 0, 0
    for _ in range(16):
        s0, s1, s2, s3 = s0 + 2 * s3, s0, s1, s2
    live15_16 = s0 + s1 + s2 + s3
    total_live_16 = 2 * live1_16 + live15_16
    em.check(
        'dfa_depth16_counts',
        live1_16 == 1184 and live15_16 == 640 and total_live_16 == 3008,
        f'{live1_16}/{live15_16}/{live1_16} -> {total_live_16}/983040',
    )
    em.emit('dfa_live1_16', live1_16)
    em.emit('dfa_live_total_16', total_live_16)

    # Direct forward destination counts up to 30,000 (corals) and odd N1(10^3..10^5)
    dest: dict[int, int] = {1: 1, 5: 5}

    def get_dest(n: int) -> int:
        trail = []
        cur = n
        while cur not in dest:
            trail.append(cur)
            cur = step_dec(cur)
        res = dest[cur]
        for x in trail:
            if x <= 100_000:
                dest[x] = res
        return res

    n1_all_30k = sum(1 for n in range(1, 30_001) if get_dest(n) == 1)
    n5_all_30k = sum(1 for n in range(1, 30_001) if get_dest(n) == 5)
    n1_odd_1e3 = sum(1 for n in range(1, 1_001, 2) if get_dest(n) == 1)
    n1_odd_1e4 = sum(1 for n in range(1, 10_001, 2) if get_dest(n) == 1)
    n1_odd_1e5 = sum(1 for n in range(1, 100_001, 2) if get_dest(n) == 1)
    em.check(
        'direct_basin_counts',
        (n1_all_30k, n5_all_30k, n1_odd_1e3, n1_odd_1e4, n1_odd_1e5)
        == (187, 29813, 11, 34, 101),
        f'30k=({n1_all_30k},{n5_all_30k}), N1=(11,34,101)',
    )
    em.emit('coral_n1_30k', n1_all_30k)
    em.emit('coral_n5_30k', n5_all_30k)
    em.emit('n1_odd_1e3', n1_odd_1e3)
    em.emit('n1_odd_1e4', n1_odd_1e4)
    em.emit('n1_odd_1e5', n1_odd_1e5)

    # 7. m = 3 hand table, high-halving tail, and 4D lattice screen (inputs/screen.csv)
    minima = dict(zip(DIGITS, (11, 13, 15, 7, 9)))
    m3_enclosures = []
    for ds in itertools.combinations_with_replacement(DIGITS, 3):
        if ds.count(5) != ds.count(3) + ds.count(7):
            continue
        lo = math.prod(ds)
        hi = math.prod(Fraction(d * minima[d] + 1, minima[d]) for d in ds)
        k_val = lo.bit_length()
        if (1 << k_val) <= hi:
            m3_enclosures.append((ds, k_val))
    em.check('m3_hand_table', m3_enclosures == [((1, 3, 5), 4)], str(m3_enclosures))
    em.check('tail_64000_exact', 9**20189 < (1 << 64000) < 9**20190, '9^20189 < 2^64000 < 9^20190')

    survivors = []
    digit_rows = basic_count = 0
    x_min = 10**15
    box = lattice_box_points(x_min, 64_000, 1 << 58)
    gapped = [pt for pt in box if gap_ok(pt, x_min)]
    digit_ok = {
        (k, a, e, c) for k, a, e, c in gapped
        if 0 <= e - c <= a and (a - e + c) % 2 == 0
    }
    archived = set()
    with (_HERE / 'inputs' / 'screen.csv').open(encoding='utf-8') as fh:
        for row in csv.DictReader(fh):
            digit_rows += 1
            k, a, e, c = [int(row[key]) for key in ('K', 'a', 'b', 'c')]
            if not (0 <= e - c <= a and (a - e + c) % 2 == 0):
                raise ValueError('digit parity failed')
            archived.add((k, a, e, c))
            product = (3**a) * (5**e) * (7**c)
            power = 1 << k
            if product.bit_length() != k:
                raise ValueError('halving count failed')
            n3, n9 = e - c, (a - e + c) // 2
            other = n3 + e + c + n9
            known = Fraction(n3, 3) + Fraction(e, 5) + Fraction(c, 7) + Fraction(n9, 9)
            lo_f = Fraction(x_min * (power - product), power) - known
            hi_f = Fraction(x_min * (power - product), product) - known
            if math.floor(lo_f) != math.floor(hi_f):
                raise ValueError('ambiguous floor in screen.csv')
            need = max(0, math.floor(lo_f) + 1)
            if need + other <= k:
                basic_count += 1
                if 2 * need + 3 * a + e + 7 * c <= 2 * k:
                    survivors.append((k, need + other))
    min_k = min(k for k, _ in survivors)
    min_m = min(m for _, m in survivors)
    min_km = min(k + m for k, m in survivors)
    em.check(
        'lattice_screen_10e15',
        (len(box), len(gapped), digit_rows) == (412, 298, 44)
        and digit_ok == archived
        and (basic_count, len(survivors)) == (32, 19)
        and (min_k, min_m, min_km) == (34905, 15496, 53185),
        f'{len(box)}->{len(gapped)}->{digit_rows}->{basic_count}->{len(survivors)}, mins=({min_k},{min_m},{min_km})',
    )
    em.emit('screen_digit_rows', digit_rows)
    em.emit('screen_basic_rows', basic_count)
    em.emit('screen_survivors', len(survivors))
    em.emit('screen_min_k', min_k)
    em.emit('screen_min_m', min_m)
    em.emit('screen_min_km', min_km)

    # 8. 10,000-window [7, 10^15) sweep tiling verification (inputs/windows.csv.gz)
    prev = 7
    totals: Counter[str] = Counter()
    longest, widest = (0, 0), (0, 0)
    max_bits_ties: list[int] = []
    with gzip.open(_HERE / 'inputs' / 'windows.csv.gz', 'rt', encoding='utf-8') as fh:
        for row in csv.DictReader(fh):
            a_w, b_w = int(row['A']), int(row['B'])
            starts, odds = int(row['starts']), int(row['odd_starts'])
            if a_w != prev or b_w != (totals['windows'] + 1) * 10**11:
                raise ValueError(f'window boundary error at {a_w}')
            if b_w - a_w != starts or odds != b_w // 2 - a_w // 2:
                raise ValueError(f'start count error at {a_w}')
            if int(row['covered']) + int(row['iterated']) != starts:
                raise ValueError(f'coverage sum error at {a_w}')
            if row['record_exact'] != 'yes' or int(row['fallbacks']) != 0 or int(row['audit_skips']) != 0:
                raise ValueError(f'failed window {a_w}')
            parts_len = row['max_steps_to_drop'].split('@')
            parts_wid = row['max_peak_bits'].split('@')
            if len(parts_len) != 2 or len(parts_wid) != 2:
                raise ValueError(f'malformed witness record at {a_w}')
            length = (int(parts_len[0]), int(parts_len[1]))
            width = (int(parts_wid[0]), int(parts_wid[1]))
            if not (a_w <= length[1] < b_w and a_w <= width[1] < b_w):
                raise ValueError(f'out-of-window record at {a_w}')
            if length[1] % 2 != 1 or width[1] % 2 != 1:
                raise ValueError(f'even witness start at {a_w}')
            longest = max(longest, length)
            if width[0] > widest[0]:
                widest = width
                max_bits_ties = [width[1]]
            elif width[0] == widest[0]:
                max_bits_ties.append(width[1])
            totals.update(
                windows=1, starts=starts, odds=odds, gmp=int(row['gmp_continuations'])
            )
            prev = b_w
    end_long = drop_dec(longest[1])
    em.check(
        'sweep_10e15_tiling_and_records',
        prev == 10**15
        and totals['windows'] == 10_000
        and totals['odds'] == 499_999_999_999_997
        and totals['gmp'] == 1_009_968_528
        and longest == (11074, 889676852592557)
        and end_long[:2] == (11074, 821329135081529)
        and widest == (268, 321901022712499)
        and set(max_bits_ties) == {321901022712499, 724277301103123}
        and all(drop_dec(s)[2] == 268 for s in max_bits_ties),
        f'10,000 windows, {totals["odds"]} odd starts, longest={longest[0]}, peak={widest[0]}b ({len(max_bits_ties)} ties)',
    )
    em.emit('sweep_windows', totals['windows'])
    em.emit('sweep_odd_starts', totals['odds'])
    em.emit('sweep_gmp_cont', totals['gmp'])
    em.emit('sweep_longest_steps', longest[0])
    em.emit('sweep_longest_start', longest[1])
    em.emit('sweep_longest_drop', end_long[1])
    em.emit('sweep_peak_bits', widest[0])

    # 9. Exact even-base drifts and p_12(b) table (Table 1)
    even_rows = []
    for b in (2, 4, 6, 8, 10, 14):
        odds, mat, h = even_base_chain(b)
        ccls = closed_classes(odds, mat)
        min_d = min(
            sum(float(prob) * math.log(r) for r, prob in solve_stationary(c, mat).items())
            - h * math.log(2)
            for c in ccls
        )
        p12 = exact_pk_even(b, 12)
        p12_s = '0' if p12 == 0 else f'{p12.numerator:,}/{p12.denominator:,}'
        even_rows.append((b, f'{min_d:+.6f}', p12_s))
        em.emit(f'drift_b{b}', f'{min_d:+.6f}')
        em.emit(f'p12_b{b}', p12)
    # Tilted weights behind the three printed decimal bounds (bases 6, 8, 14)
    def scaled(*vals):
        return [Fraction(v, 10**9) for v in vals]

    const6, lam6 = decay_certificate(
        6, Fraction(31, 16),
        dict(zip((0, 1, 2), scaled(10**9, 119008387, 521783206))),
    )
    low8 = survival_certificate(
        8, Fraction(11, 32),
        dict(zip((1, 3, 5, 7), scaled(
            2223741309583, 1524626401779, 1279256417950, 1139640087373))),
        10,
    )
    low14 = survival_certificate(
        14, Fraction(1, 16),
        dict(zip(range(7), scaled(
            2256746735811, 2548328030026, 2417720287996, 2397663772610,
            2330331327110, 2373815072045, 2386400164161))),
        10,
    )
    em.check(
        'even_table_exact',
        const6 <= Fraction('4.595731')
        and lam6 <= Fraction('0.702852')
        and low8 >= Fraction('0.0861')
        and low14 >= Fraction('0.0298')
        and even_rows == [
            (2, '-1.386294', '0'),
            (4, '-0.143841', '113/4,096'),
            (6, '-0.849815', '7/6,144'),
            (8, '+0.111572', '1,407/8,192'),
            (10, '-0.134161', '495/4,096'),
            (14, '+0.067947', '5,669/28,672'),
        ],
        '6 even-base rows and 3 tilted certificates verified',
    )

    # 10. Exact odd-base table (Table 2) & full 999-base survey through 1,999
    odd_exact = {}
    for b in (3, 5, 7, 13, 17, 19, 25):
        res = analyze_odd_base(b, step_cap=2000, solve_exact=True)
        odd_exact[b] = (res['tau'], res['rho'])
    em.check(
        'odd_table_exact',
        odd_exact == {
            3: (Fraction(1, 3), Fraction(2, 3)),
            5: (Fraction(1, 1), Fraction(0, 1)),
            7: (Fraction(1, 7), Fraction(0, 1)),
            13: (Fraction(13210, 16991), Fraction(3781, 16991)),
            17: (Fraction(148789, 417911), Fraction(269122, 417911)),
            19: (Fraction(1, 19), Fraction(18, 19)),
            25: (Fraction(1, 1), Fraction(0, 1)),
        },
        '7 odd-base exact rational absorption laws verified',
    )
    for b in (3, 5, 7, 13, 17, 19, 25):
        em.emit(f'tau_b{b}', odd_exact[b][0])
        em.emit(f'rho_b{b}', odd_exact[b][1])
    rooted_certain = rooted_split = rootless_split = rootless_wand = 0
    for b in range(3, 2000, 2):
        cap = 6000 if b == 1983 else 2000
        st = analyze_odd_base(b, step_cap=cap, solve_exact=False)['status']
        if is_rooted_odd(b):
            if st == 'certain':
                rooted_certain += 1
            elif st == 'split':
                rooted_split += 1
            else:
                raise ValueError(f'unexpected rooted status {b}: {st}')
        else:
            if st == 'split':
                rootless_split += 1
            elif st == 'wandering':
                rootless_wand += 1
            else:
                raise ValueError(f'unexpected rootless status {b}: {st}')
    resolved_999 = rooted_certain + rooted_split + rootless_split
    em.check(
        'odd_survey_999',
        (rooted_certain, rooted_split, rootless_split, rootless_wand, resolved_999)
        == (27, 208, 670, 94, 905),
        f'rooted=({rooted_certain},{rooted_split}), rootless=({rootless_split},{rootless_wand}), total={resolved_999}/999',
    )
    em.emit('odd_rooted_total', rooted_certain + rooted_split)
    em.emit('odd_trap_only', rooted_certain)
    em.emit('odd_rooted_split', rooted_split)
    em.emit('odd_rootless_total', rootless_split + rootless_wand)
    em.emit('odd_rootless_split', rootless_split)
    em.emit('odd_rootless_resid', rootless_wand)
    em.emit('odd_resolved_999', resolved_999)
    em.emit('odd_split_total', rooted_split + rootless_split)

    # 11. Section 7 suffix witnesses
    def reaches_target(n: int) -> int:
        while n not in (1, 5):
            n = step_dec(n)
        return n

    em.check(
        'suffix_witnesses',
        reaches_target(131071) == 1
        and reaches_target(431071) == 5
        and reaches_target(47835) == 1
        and reaches_target(501) == 5
        and 47835 % 343 == 3 * 49 + 1 * 7 + 4
        and 501 % 343 == 3 * 49 + 1 * 7 + 4,
        '131071->1, 431071->5, 47835=(256314)_7->1, 501=(1314)_7->5',
    )

    # 12. Verbatim manuscript Python box snippets
    def verify_box_snippets() -> None:
        # Box 1: Opening Decimal Starts
        def step(n):
            return n // 2 if n % 2 == 0 else (n % 10) * n + 1
        box1_out = []
        for start in (1, 5, 7, 31):
            n, path = start, [start]
            while len(path) == 1 or n not in (1, 5):
                n = step(n); path.append(n)
            print(start, n, len(path) - 1, max(path))
            box1_out.append((start, n, len(path) - 1, max(path)))
        assert box1_out == [(1, 1, 2, 2), (5, 5, 6, 40), (7, 5, 40, 2576), (31, 1, 6, 32)]

        # Box 2: Symbolic Base-17 Escape Check
        a, c = 34, 33
        for d in (16, 2, 5, 0, 0, 0, 0, 8, 14, 10):
            if d:
                assert a % 34 == 0 and c % 2 == 1 and c % 17 == d
                a, c = d*a, d*c + 1
            else:
                assert a % 2 == c % 2 == 0
                a, c = a//2, c//2
        assert (a, c) == (34*11200, 33*11200 + 1271)

    verify_box_snippets()

    em.save()
    print('PASS: all 17 Ouroboros hermetic checks succeeded.')


if __name__ == '__main__':
    main()
