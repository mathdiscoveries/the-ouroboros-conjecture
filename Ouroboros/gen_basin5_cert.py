#!/usr/bin/env python3
'''Generate pure-kernel Lean 4 certificate modules for Theorem 13 (basin of 5).

Constructs the truncated transfer-operator super-eigenvector at Q = 14175,
Vmax = 16, c = 0.65, SCALE = 10^6, checks all 14,175 * 5 integer inequalities
locally, and emits:
  - BasinFiveCertData.lean (pure Lean Init, no Mathlib: QuadTree weights,
    certified integer lower bounds for (d / 2^v)^0.65, and pure-kernel checkers)
  - BasinFiveCert00.lean .. BasinFiveCert13.lean (14 parallel pure-kernel `rfl`
    shards covering all residues 0 <= R < 14175)

None of the generated Lean files use `native_decide`, `sorry`, or custom axioms.
'''

# Standard Library
import argparse
import math
from pathlib import Path

Q = 14175
VMAX = 16
SCALE = 1000000
DIGITS = (1, 3, 5, 7, 9)
MODS = (14175, 4725, 2835, 2025, 1575)
OFFSETS = (0, 14175, 18900, 21735, 23760)
NUM_TYPES = 25335
NUM_SHARDS = 14
SHARD_SIZE = 1024  # 14 * 1024 = 14336 > 14175


def compute_exact_coeffs():
    '''Return 5x16 table of floor(SCALE * (d / 2^v)^0.65) verified via 20th powers.'''
    scale20 = SCALE**20
    table = []
    for d in DIGITS:
        d13 = d**13
        row = []
        for v in range(1, VMAX + 1):
            # Exact integer floor of SCALE * (d / 2^v)^(13/20)
            # C^20 * 2^(13*v) <= SCALE^20 * d^13
            rhs = scale20 * d13
            pow2 = 1 << (13 * v)
            c = int(math.floor(SCALE * ((d / (2**v))**0.65)))
            while ((c + 1)**20) * pow2 <= rhs:
                c += 1
            while (c**20) * pow2 > rhs:
                c -= 1
            assert (c**20) * pow2 <= rhs
            row.append(c)
        table.append(row)
    return table


def build_moves_for_r(r):
    '''Return list of (di, vi, child_type_idx) for residue r mod Q, 1 <= v <= VMAX.'''
    moves = []
    x = r
    for vi in range(VMAX):
        x = (2 * x) % Q
        xm1 = Q - 1 if x == 0 else x - 1
        r5 = x % 5
        if r5 == 0:
            if x % 3 == 1:
                moves.append((1, vi, 14175 + xm1 // 3))
            if x % 7 == 1:
                moves.append((3, vi, 21735 + xm1 // 7))
        elif r5 == 1:
            if x % 25 == 1:
                moves.append((2, vi, 18900 + xm1 // 5))
        elif r5 == 2:
            moves.append((0, vi, xm1))
            if x % 9 == 1:
                moves.append((4, vi, 23760 + xm1 // 9))
    return moves


def compute_weights(coeffs):
    '''Compute super-eigenvector integer weights wi[0..25334] in [0, SCALE].'''
    all_moves = [build_moves_for_r(r) for r in range(Q)]

    # Group residues by type t = OFFSETS[di] + r % MODS[di]
    type_residues = [[] for _ in range(NUM_TYPES)]
    for r in range(Q):
        for di in range(5):
            type_residues[OFFSETS[di] + (r % MODS[di])].append(r)

    # Power-iteration min-operator: w_{n+1}(t) = min_{r in t} sum_{mv in moves(r)} c(mv) * w_n(child)
    w = [1.0] * NUM_TYPES
    c_float = [[c / SCALE for c in row] for row in coeffs]
    for it in range(180):
        # Compute S(r) for each residue r
        s_r = [0.0] * Q
        for r in range(Q):
            acc = 0.0
            for di, vi, ch in all_moves[r]:
                acc += c_float[di][vi] * w[ch]
            s_r[r] = acc
        w_new = [min(s_r[r] for r in type_residues[t]) for t in range(NUM_TYPES)]
        mx = max(w_new)
        if mx <= 0.0:
            raise RuntimeError(f'Degenerate weights at iteration {it}')
        w = [val / mx for val in w_new]

    # Convert to integer weights in [0, SCALE] via floor, then tighten any failing types
    wi = [min(SCALE, int(math.floor(val * SCALE))) for val in w]
    for _ in range(20):
        fails = 0
        s_int = [0] * Q
        for r in range(Q):
            acc = 0
            for di, vi, ch in all_moves[r]:
                acc += coeffs[di][vi] * wi[ch]
            s_int[r] = acc
        for t in range(NUM_TYPES):
            min_s = min(s_int[r] for r in type_residues[t])
            if wi[t] * SCALE > min_s:
                wi[t] = min_s // SCALE
                fails += 1
        if fails == 0:
            break

    # Final exact verification
    for r in range(Q):
        s = 0
        for di, vi, ch in all_moves[r]:
            s += coeffs[di][vi] * wi[ch]
        for di in range(5):
            t = OFFSETS[di] + (r % MODS[di])
            assert wi[t] * SCALE <= s, (
                f'Inequality failed at R={r}, di={di}, t={t}: '
                f'{wi[t] * SCALE} > {s}'
            )
    assert all(0 <= v <= SCALE for v in wi)
    assert wi[3] >= 98000, f'Root weight wi[3]={wi[3]} unexpectedly small'
    return wi


def build_quadtree(vals, depth):
    '''Build bit-reversed (base-4 LSB-first) QuadTree expression string.'''
    # vals[i] for 0 <= i < 4^depth; pad with 0
    size = 4**depth
    padded = list(vals) + [0] * (size - len(vals))

    def rec(arr, d):
        if all(v == 0 for v in arr):
            return 'Z'
        if d == 0:
            return f'L {arr[0]}'
        # Split by i % 4 == 0, 1, 2, 3
        c0 = arr[0::4]
        c1 = arr[1::4]
        c2 = arr[2::4]
        c3 = arr[3::4]
        return (
            f'Q ({rec(c0, d - 1)}) ({rec(c1, d - 1)}) '
            f'({rec(c2, d - 1)}) ({rec(c3, d - 1)})'
        )

    return rec(padded, depth)


def emit_data_file(outdir, coeffs, wi):
    '''Write BasinFiveCertData.lean (pure Lean Init, no Mathlib).'''
    # Split depth-8 QuadTree (65536 slots) into 64 depth-5 subtrees (1024 slots each)
    # grouped by (i % 64), i.e., 3 base-4 digits!
    size = 4**8
    padded = list(wi) + [0] * (size - len(wi))
    sub_defs = []
    for k in range(64):
        # k = d0 + 4*d1 + 16*d2; indices i with i % 64 == k have base-4 tail (i // 64)
        sub_arr = padded[k::64]
        expr = build_quadtree(sub_arr, 5)
        sub_defs.append(f'private def qt{k} : QuadTree := {expr}')

    # Assemble 16 depth-6 trees from qt0..qt63, then 4 depth-7, then wTree
    g_defs = []
    for g in range(16):
        # g = d0 + 4*d1; children have d2 = 0,1,2,3 -> k = g + 16*d2
        k0, k1, k2, k3 = g, g + 16, g + 32, g + 48
        g_defs.append(
            f'private def qg{g} : QuadTree := Q qt{k0} qt{k1} qt{k2} qt{k3}'
        )
    t_defs = []
    for t in range(4):
        # t = d0; children have d1 = 0,1,2,3 -> g = t + 4*d1
        g0, g1, g2, g3 = t, t + 4, t + 8, t + 12
        t_defs.append(
            f'private def qtop{t} : QuadTree := Q qg{g0} qg{g1} qg{g2} qg{g3}'
        )

    c_defs = []
    for di in range(5):
        expr = build_quadtree(coeffs[di], 2)
        c_defs.append(f'def cTree{di} : QuadTree := {expr}')

    lines = [
        '/-!',
        '# Pure-kernel weight & coefficient certificate data for Theorem 13 (basin of 5)',
        '',
        'Generated deterministically by `lean/Ouroboros/gen_basin5_cert.py`.',
        'Uses ONLY Lean `Init` (no Mathlib imports, no `native_decide`, no `sorry`, no axioms).',
        '',
        'Parameters: `Q = 14175`, `Vmax = 16`, `c = 0.65`, `SCALE = 10^6`.',
        '-/',
        '',
        'namespace Ouroboros.BasinFiveCert',
        '',
        '/-- 4-way base-4 LSB-first radix tree for O(depth) pure-kernel lookups. -/',
        'inductive QuadTree where',
        '  | Z : QuadTree',
        '  | L : Nat → QuadTree',
        '  | Q : QuadTree → QuadTree → QuadTree → QuadTree → QuadTree',
        '',
        'open QuadTree',
        '',
        '/-- Pure-kernel lookup at index `i` using only `Nat.beq` (avoids `Decidable` overhead). -/',
        'def QuadTree.get : Nat → QuadTree → Nat → Nat',
        '  | _, Z, _ => 0',
        '  | _, L v, _ => v',
        '  | 0, Q _ _ _ _, _ => 0',
        '  | d + 1, Q t0 t1 t2 t3, i =>',
        '    let r := i % 4',
        '    let q := i / 4',
        '    match Nat.beq r 0 with',
        '    | true => t0.get d q',
        '    | false =>',
        '      match Nat.beq r 1 with',
        '      | true => t1.get d q',
        '      | false =>',
        '        match Nat.beq r 2 with',
        '        | true => t2.get d q',
        '        | false => t3.get d q',
        '',
        '/-- Structural upper-bound checker for every leaf of a `QuadTree`. -/',
        'def QuadTree.allLe (bound : Nat) : QuadTree → Bool',
        '  | Z => true',
        '  | L v => Nat.ble v bound',
        '  | Q t0 t1 t2 t3 =>',
        '    t0.allLe bound && t1.allLe bound && t2.allLe bound && t3.allLe bound',
        '',
        'theorem QuadTree.get_le_of_allLe {bound : Nat} (t : QuadTree)',
        '    (h : t.allLe bound = true) : ∀ d i, t.get d i ≤ bound := by',
        '  induction t with',
        '  | Z => intro d i; simp [QuadTree.get]',
        '  | L v =>',
        '    intro d i',
        '    simp only [QuadTree.allLe, Nat.ble_eq] at h',
        '    simp [QuadTree.get, h]',
        '  | Q t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>',
        '    simp only [QuadTree.allLe, Bool.and_eq_true] at h',
        '    intro d i',
        '    cases d with',
        '    | zero => simp [QuadTree.get]',
        '    | succ d =>',
        '      simp only [QuadTree.get]',
        '      split',
        '      · exact ih0 h.1.1.1 d (i / 4)',
        '      · split',
        '        · exact ih1 h.1.1.2 d (i / 4)',
        '        · split',
        '          · exact ih2 h.1.2 d (i / 4)',
        '          · exact ih3 h.2 d (i / 4)',
        '',
        '-- 64 depth-5 subtrees encoding the 25,335 integer weights in `[0, 10^6]`.',
    ]
    lines.extend(sub_defs)
    lines.extend(g_defs)
    lines.extend(t_defs)
    lines.append('def wTree : QuadTree := Q qtop0 qtop1 qtop2 qtop3')
    lines.append('')
    lines.extend(c_defs)
    lines.extend([
        '',
        '/-- Certified integer weight `w_int(idx) ∈ [0, 10^6]` for type index `idx < 25335`. -/',
        'def getW (i : Nat) : Nat := wTree.get 8 i',
        '',
        '/-- Certified integer lower bound for `10^6 * (digitVal di / 2^(vi+1))^0.65`. -/',
        'def getC (di vi : Nat) : Nat :=',
        '  match di with',
        '  | 0 => cTree0.get 2 vi',
        '  | 1 => cTree1.get 2 vi',
        '  | 2 => cTree2.get 2 vi',
        '  | 3 => cTree3.get 2 vi',
        '  | _ => cTree4.get 2 vi',
        '',
        '/-- Pure-kernel proof that every stored weight is `≤ 10^6`. -/',
        'theorem wTree_allLe : wTree.allLe 1000000 = true := rfl',
        '',
        'theorem getW_le_scale (i : Nat) : getW i ≤ 1000000 :=',
        '  QuadTree.get_le_of_allLe wTree wTree_allLe 8 i',
        '',
        f'/-- Pure-kernel value at root type `(14175, 3)`: `getW 3 = {wi[3]}`. -/',
        f'theorem getW_root : getW 3 = {wi[3]} := rfl',
        '',
        '/-- Pure-kernel 20th-power check: `C(di, v)^20 * 2^(13*v) ≤ 10^120 * d^13`. -/',
        'def checkCoeffOne (di vi : Nat) : Bool :=',
        '  let d := match di with | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 7 | _ => 9',
        '  let c := getC di vi',
        '  let v := vi + 1',
        '  Nat.ble (c ^ 20 * 2 ^ (13 * v)) (1000000 ^ 20 * d ^ 13)',
        '',
        'def checkCoeffDigit (di : Nat) : Nat → Bool',
        '  | 0 => true',
        '  | n + 1 => checkCoeffOne di n && checkCoeffDigit di n',
        '',
        'def checkCoeffAll : Bool :=',
        '  checkCoeffDigit 0 16 && checkCoeffDigit 1 16 && checkCoeffDigit 2 16 &&',
        '  checkCoeffDigit 3 16 && checkCoeffDigit 4 16',
        '',
        '/-- Pure-kernel verification of all 80 real-exponent coefficient lower bounds. -/',
        'theorem checkCoeffAll_true : checkCoeffAll = true := rfl',
        '',
        '/-- One halving-level contribution `v = vi + 1` at `x1 = (2^v * R) % 14175`. -/',
        'def stepSum (vi x1 : Nat) : Nat :=',
        '  let r5 := x1 % 5',
        '  match Nat.beq r5 0 with',
        '  | true =>',
        '    let xm1 := match Nat.beq x1 0 with | true => 14174 | false => x1 - 1',
        '    let s3 := match Nat.beq (x1 % 3) 1 with',
        '      | true => cTree1.get 2 vi * getW (14175 + xm1 / 3)',
        '      | false => 0',
        '    let s7 := match Nat.beq (x1 % 7) 1 with',
        '      | true => cTree3.get 2 vi * getW (21735 + xm1 / 7)',
        '      | false => 0',
        '    s3 + s7',
        '  | false =>',
        '    match Nat.beq r5 1 with',
        '    | true =>',
        '      match Nat.beq (x1 % 25) 1 with',
        '      | true => cTree2.get 2 vi * getW (18900 + (x1 - 1) / 5)',
        '      | false => 0',
        '    | false =>',
        '      match Nat.beq r5 2 with',
        '      | true =>',
        '        let xm1 := x1 - 1',
        '        let s1 := cTree0.get 2 vi * getW xm1',
        '        let s9 := match Nat.beq (x1 % 9) 1 with',
        '          | true => cTree4.get 2 vi * getW (23760 + xm1 / 9)',
        '          | false => 0',
        '        s1 + s9',
        '      | false => 0',
        '',
        '/-- Accumulate `stepSum vi ((2^(vi+1) * R) % 14175)` for `vi = 0 .. 15`. -/',
        'def sumMovesAux : Nat → Nat → Nat → Nat → Nat',
        '  | 0, _, _, acc => acc',
        '  | rem + 1, vi, x, acc =>',
        '    let x1 := (2 * x) % 14175',
        '    sumMovesAux rem (vi + 1) x1 (acc + stepSum vi x1)',
        '',
        '/-- Check all 5 type super-eigenvector inequalities at residue `R < 14175`. -/',
        'def checkR (R : Nat) : Bool :=',
        '  let s := sumMovesAux 16 0 R 0',
        '  Nat.ble (getW R * 1000000) s &&',
        '  Nat.ble (getW (14175 + R % 4725) * 1000000) s &&',
        '  Nat.ble (getW (18900 + R % 2835) * 1000000) s &&',
        '  Nat.ble (getW (21735 + R % 2025) * 1000000) s &&',
        '  Nat.ble (getW (23760 + R % 1575) * 1000000) s',
        '',
        '/-- Binary-splitting pure-kernel range checker over `[lo, lo + 2^d) ∩ [0, 14175)`. -/',
        'def checkPow2 (lo : Nat) : Nat → Bool',
        '  | 0 => match Nat.ble 14175 lo with | true => true | false => checkR lo',
        '  | d + 1 => checkPow2 lo d && checkPow2 (lo + 2 ^ d) d',
        '',
        'theorem checkPow2_succ (lo d : Nat)',
        '    (h1 : checkPow2 lo d = true) (h2 : checkPow2 (lo + 2 ^ d) d = true) :',
        '    checkPow2 lo (d + 1) = true := by',
        '  simp only [checkPow2, h1, h2, Bool.and_self]',
        '',
        'theorem checkPow2_sound (lo d : Nat) (h : checkPow2 lo d = true) :',
        '    ∀ R, lo ≤ R → R < lo + 2 ^ d → R < 14175 → checkR R = true := by',
        '  induction d generalizing lo with',
        '  | zero =>',
        '    intro R hlo hhi hlt',
        '    have hReq : R = lo := by omega',
        '    subst hReq',
        '    simp only [checkPow2] at h',
        '    have hble : Nat.ble 14175 R = false := by',
        '      cases hb : Nat.ble 14175 R with',
        '      | false => rfl',
        '      | true =>',
        '        have := Nat.ble_eq.mp hb',
        '        omega',
        '    rw [hble] at h',
        '    exact h',
        '  | succ d ih =>',
        '    simp only [checkPow2, Bool.and_eq_true] at h',
        '    intro R hlo hhi hlt',
        '    by_cases hmid : R < lo + 2 ^ d',
        '    · exact ih lo h.1 R hlo hmid hlt',
        '    · have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by',
        '        rw [Nat.pow_succ, Nat.mul_two]',
        '      exact ih (lo + 2 ^ d) h.2 R (by omega) (by omega) hlt',
        '',
        'end Ouroboros.BasinFiveCert',
        '',
    ])
    outpath = outdir / 'BasinFiveCertData.lean'
    outpath.write_text('\n'.join(lines))
    return outpath


def emit_shards(outdir):
    '''Write BasinFiveCert00.lean .. BasinFiveCert13.lean (1024 residues each).'''
    paths = []
    for s in range(NUM_SHARDS):
        lo = s * SHARD_SIZE
        # Four 256-residue pure-kernel rfl theorems per shard (fast, low memory)
        content = '\n'.join([
            'import Ouroboros.BasinFiveCertData',
            '',
            'namespace Ouroboros.BasinFiveCert',
            '',
            f'theorem shard_{s:02d}_0 : checkPow2 {lo} 8 = true := rfl',
            f'theorem shard_{s:02d}_1 : checkPow2 {lo + 256} 8 = true := rfl',
            f'theorem shard_{s:02d}_2 : checkPow2 {lo + 512} 8 = true := rfl',
            f'theorem shard_{s:02d}_3 : checkPow2 {lo + 768} 8 = true := rfl',
            '',
            f'theorem shard_{s:02d} : checkPow2 {lo} 10 = true :=',
            f'  checkPow2_succ {lo} 9',
            f'    (checkPow2_succ {lo} 8 shard_{s:02d}_0 shard_{s:02d}_1)',
            f'    (checkPow2_succ {lo + 512} 8 shard_{s:02d}_2 shard_{s:02d}_3)',
            '',
            'end Ouroboros.BasinFiveCert',
            '',
        ])
        p = outdir / f'BasinFiveCert{s:02d}.lean'
        p.write_text(content)
        paths.append(p)
    return paths


def main():
    parser = argparse.ArgumentParser(
        description='Generate pure-kernel Lean 4 basin-of-5 certificate files.'
    )
    parser.add_argument(
        '-o',
        '--outdir',
        type=Path,
        default=Path(__file__).resolve().parent,
        help='Directory to write BasinFiveCert*.lean files.',
    )
    args = parser.parse_args()

    coeffs = compute_exact_coeffs()
    wi = compute_weights(coeffs)
    data_path = emit_data_file(args.outdir, coeffs, wi)
    shard_paths = emit_shards(args.outdir)
    pos = sum(1 for v in wi if v > 0)
    print(
        f'Generated {data_path.name} and {len(shard_paths)} shards in {args.outdir}'
    )
    print(
        f'Weights: {pos}/{NUM_TYPES} positive, w_root=wi[3]={wi[3]} '
        f'({wi[3]/SCALE:.6f}), max={max(wi)}'
    )


if __name__ == '__main__':
    main()
