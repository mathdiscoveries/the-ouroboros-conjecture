#!/usr/bin/env python3
"""Deterministic generator for pure-kernel Lean 4 certificate shards of `thm:odd-survey`
(905 resolved odd bases 3 <= b <= 1,999: 27 trap-only + 878 split).

Generates:
  - lean/Ouroboros/OddSurveyCert00.lean .. OddSurveyCert{N-1}.lean (LPT step-balanced shards)
  - lean/Ouroboros/OddSurveyCert.lean (combiner exporting trapOnlyList, splitList, and certs)

Zero external dependencies; reproduces bit-for-bit deterministically.
"""

import argparse
from pathlib import Path


def analyze_odd_base_for_cert(b, step_cap=2000):
    """Classify odd base b via reduced cylinder chain and extract minimal Lean cert data."""
    inv2 = pow(2, -1, b)
    stretch_end = {x: None for x in range(1, b)}
    runaway = set()
    closure_only = set()

    caps = [c for c in (40, 160, 500, step_cap) if c < step_cap] + [step_cap]
    for cap in caps:
        pending = [x for x in range(1, b) if stretch_end[x] is None]
        if not pending:
            break
        histories = {}
        for x in pending:
            cx, cc, cj = x, 1, 1
            hist = []
            seen_x = {}
            end = None
            for _step in range(cap):
                if cx == 0:
                    end = ("TRAP",)
                    break
                if cj == 0:
                    end = ("ZERO", cx)
                    break
                if (cc & 1) and cj >= 1 and cx in runaway:
                    end = ("RUN",)
                    runaway.add(x)
                    closure_only.add(x)
                    break
                prev_list = seen_x.get(cx)
                if prev_list is not None:
                    for pc, pj in prev_list:
                        if pj <= cj and (cc & ((1 << pj) - 1)) == pc:
                            end = ("RUN",)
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
                    stretch_end[x] = ("RUN",)
                    runaway.add(x)
                    closure_only.add(x)
                    changed = True

    if any(stretch_end[x] is None for x in range(1, b)):
        return None

    # Compute reverse BFS distances to TRAP U RUN
    rev = {x: [] for x in range(1, b)}
    tag = [0] * b
    dist = {}
    q = []
    for x in range(1, b):
        rev[(x * inv2) % b].append(x)
        end = stretch_end[x]
        if end[0] == "TRAP":
            tag[x] = 0
            dist[x] = 0
            q.append(x)
        elif end[0] == "RUN":
            tag[x] = 1
            dist[x] = 0
            q.append(x)
        else:
            rev[end[1]].append(x)
            tag[x] = -1

    head = 0
    while head < len(q):
        u = q[head]
        head += 1
        du = dist[u]
        for v in rev[u]:
            if v not in dist:
                dist[v] = du + 1
                tag[v] = 1 + dist[v]  # >= 2
                q.append(v)

    if len(dist) < b - 1:
        return None

    for x in range(1, b):
        if not (0 <= tag[x] < 16):
            raise RuntimeError(f"b={b}, x={x}: tag={tag[x]} out of 4-bit range")

    is_split = bool(runaway)
    direct = sorted(runaway - closure_only)
    direct_set = set(direct)

    # Extract minimal (x, kStart, p) witness for each direct seed
    seeds = []
    seed_steps = 0
    for x in direct:
        cx, cc, cj = x, 1, 1
        seen = {}
        found = None
        for s in range(step_cap + 1):
            prev = seen.get(cx)
            if prev:
                for ps, pc, pj in prev:
                    if pj <= cj and (cc & ((1 << pj) - 1)) == pc:
                        found = (ps, s - ps)
                        break
            if found is not None:
                seeds.append((x, found[0], found[1]))
                seed_steps += s
                break
            seen.setdefault(cx, []).append((s, cc, cj))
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
        if found is None:
            raise RuntimeError(f"b={b}, direct seed x={x} failed extraction")

    # Compute exact step work for load balancing and heartbeat splitting
    work_steps = seed_steps
    for x in range(1, b):
        if x in direct_set:
            continue
        if x in closure_only:
            cx, cc, cj = x, 1, 1
            for s in range(1, step_cap + 1):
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
                if (cc & 1) and cj >= 1 and cx in runaway:
                    work_steps += s
                    break
        elif x % 2 == 0:
            cx, cc, cj = x, 1, 1
            for s in range(1, step_cap + 1):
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
                if cx == 0 or cj == 0:
                    work_steps += s
                    break

    # Pack 16 4-bit tags per 64-bit Nat word
    nwords = (b + 15) // 16
    words = []
    for w in range(nwords):
        val = 0
        for s in range(16):
            idx = w * 16 + s
            if idx < b:
                val |= (tag[idx] << (4 * s))
        words.append(val)

    return {
        "b": b,
        "is_split": is_split,
        "seeds": seeds,
        "words": words,
        "work": work_steps,
    }


def mk_qt(vals, depth, off, stride):
    if off >= len(vals):
        return "QT.Z"
    if depth == 0:
        v = vals[off]
        return "QT.Z" if v == 0 else f"(QT.L {v})"
    c = [mk_qt(vals, depth - 1, off + k * stride, stride * 4) for k in range(4)]
    if all(x == "QT.Z" for x in c):
        return "QT.Z"
    return f"(QT.Q {c[0]} {c[1]} {c[2]} {c[3]})"


def emit_range_proof(b, is_split_str, seeds_name, dt_name, depth, lo, leaf_depth, lines, prefix):
    """Emit binary-split rfl theorems at `leaf_depth` and combine via `checkRange_succ`."""
    inv2 = (b + 1) // 2
    if depth == leaf_depth or lo >= b:
        nm = f"{prefix}_r_{depth}_{lo}"
        lines.append(
            f"private theorem {nm} : checkRange {b} {inv2} {is_split_str} {seeds_name} {dt_name} {depth} {lo} = true := rfl"
        )
        return nm
    sub = depth - 1
    mid = lo + (1 << sub)
    l_nm = emit_range_proof(b, is_split_str, seeds_name, dt_name, sub, lo, leaf_depth, lines, prefix)
    r_nm = emit_range_proof(b, is_split_str, seeds_name, dt_name, sub, mid, leaf_depth, lines, prefix)
    return f"(checkRange_succ {b} {inv2} {is_split_str} {seeds_name} {dt_name} {sub} {lo} {l_nm} {r_nm})"


def main():
    parser = argparse.ArgumentParser(
        description="Generate pure-kernel Lean 4 certificate shards for thm:odd-survey."
    )
    parser.add_argument(
        "-o", "--out-dir", type=Path, required=True,
        help="Output directory (e.g. lean/Ouroboros)."
    )
    parser.add_argument(
        "-n", "--num-shards", type=int, default=32,
        help="Number of parallel shards (default: 32)."
    )
    args = parser.parse_args()
    out_dir = args.out_dir
    n_shards = args.num_shards

    entries = []
    for b in range(3, 2000, 2):
        rec = analyze_odd_base_for_cert(b, step_cap=2000)
        if rec is not None:
            entries.append(rec)

    trap_only = [e for e in entries if not e["is_split"]]
    split = [e for e in entries if e["is_split"]]
    if len(entries) != 905 or len(trap_only) != 27 or len(split) != 878:
        raise RuntimeError(
            f"Unexpected census: total={len(entries)}, trap_only={len(trap_only)}, split={len(split)}"
        )

    # Greedy LPT load balancing by exact work steps across n_shards
    shards = [[] for _ in range(n_shards)]
    shard_work = [0] * n_shards
    for e in sorted(entries, key=lambda r: (-r["work"], r["b"])):
        idx = min(range(n_shards), key=lambda i: (shard_work[i], i))
        shards[idx].append(e)
        shard_work[idx] += e["work"]

    for i in range(n_shards):
        shards[i].sort(key=lambda r: r["b"])

    # Write each shard
    base_to_shard = {}
    for i in range(n_shards):
        mod_name = f"OddSurveyCert{i:02d}"
        lines = [
            "import Ouroboros.OddSurveyCertData",
            "",
            f"/-! Pure-kernel odd-base survey shard {i:02d} ({len(shards[i])} bases, ~{shard_work[i]:,} steps). -/",
            "",
            "namespace Ouroboros.OddSurveyCert",
            "",
        ]
        for e in shards[i]:
            b = e["b"]
            base_to_shard[b] = (i, e["is_split"])
            is_s = "true" if e["is_split"] else "false"
            qt_str = mk_qt(e["words"], 4, 0, 1)
            seeds_str = "[" + ", ".join(f"({x}, {k}, {p})" for x, k, p in e["seeds"]) + "]"
            lines.append(f"private def seeds_{b} : List (Nat × Nat × Nat) := {seeds_str}")
            lines.append(f"private def dt_{b} : QT := {qt_str}")
            lines.append(f"private theorem hdr_{b} : checkBaseHeader {b} {is_s} seeds_{b} = true := rfl")
            w = e["work"]
            if w <= 8000:
                leaf_d = 11
            elif w <= 16000:
                leaf_d = 10
            elif w <= 32000:
                leaf_d = 9
            elif w <= 64000:
                leaf_d = 8
            else:
                leaf_d = 7
            rng_term = emit_range_proof(b, is_s, f"seeds_{b}", f"dt_{b}", 11, 0, leaf_d, lines, f"b{b}")
            lines.append(
                f"theorem cert_{b} : BaseCertified {b} {is_s} :=\n"
                f"  baseCertified_of_cert {b} {is_s} seeds_{b} dt_{b} (checkBaseCert_mk {b} {is_s} seeds_{b} dt_{b} hdr_{b} {rng_term})"
            )
            lines.append("")
        lines.append("end Ouroboros.OddSurveyCert")
        (out_dir / f"{mod_name}.lean").write_text("\n".join(lines) + "\n")

    # Write combiner OddSurveyCert.lean (chunked <= 32 elems so recursion depth never exceeds 40!)
    comb = ["import Ouroboros.OddSurveyCertData"]
    for i in range(n_shards):
        comb.append(f"import Ouroboros.OddSurveyCert{i:02d}")
    trap_bs = [e["b"] for e in trap_only]
    split_bs = [e["b"] for e in split]
    split_chunks = [split_bs[k:k+32] for k in range(0, len(split_bs), 32)]

    comb += [
        "",
        "/-!",
        "# Combined Pure-Kernel Odd-Base Survey Certificate (`905 / 999` odd bases `3 ≤ b ≤ 1,999`)",
        "",
        "Combines all 32 parallel pure-kernel `rfl` shards (`OddSurveyCert00`..`OddSurveyCert31`) into:",
        "- `trapOnlyList` (27 strictly increasing odd bases) with `trapOnly_cert_all`",
        "- `splitList` (878 strictly increasing odd bases) with `split_cert_all`",
        "- Pure-kernel proofs of strict sortedness, disjointness, lengths, and range `[3, 1999]`.",
        "-/",
        "",
        "namespace Ouroboros.OddSurveyCert",
        "",
        "def isSortedStrict : List Nat → Bool",
        "  | [] => true",
        "  | [_] => true",
        "  | a :: b :: rest => Nat.ble (a + 1) b && isSortedStrict (b :: rest)",
        "",
        "def allOddInRange : List Nat → Bool",
        "  | [] => true",
        "  | b :: rest => Nat.ble 3 b && Nat.ble b 1999 && Nat.beq (b % 2) 1 && allOddInRange rest",
        "",
        "def memList (x : Nat) : List Nat → Bool",
        "  | [] => false",
        "  | h :: t => match Nat.beq x h with | true => true | false => memList x t",
        "",
        "def allNotMem (l1 l2 : List Nat) : Bool :=",
        "  l1.all (fun x => !memList x l2)",
        "",
        "private theorem all_cons {b : Nat} {bs : List Nat} {P : Nat → Prop}",
        "    (hb : P b) (hbs : ∀ x ∈ bs, P x) : ∀ x ∈ b :: bs, P x := by",
        "  intro x hx",
        "  cases hx with",
        "  | head => exact hb",
        "  | tail _ h => exact hbs x h",
        "",
        "private theorem all_nil {P : Nat → Prop} : ∀ x ∈ ([] : List Nat), P x := by",
        "  intro _ h; cases h",
        "",
        "private theorem all_append {l1 l2 : List Nat} {P : Nat → Prop}",
        "    (h1 : ∀ x ∈ l1, P x) (h2 : ∀ x ∈ l2, P x) : ∀ x ∈ l1 ++ l2, P x := by",
        "  intro x hx",
        "  cases List.mem_append.mp hx with",
        "  | inl h => exact h1 x h",
        "  | inr h => exact h2 x h",
        "",
        "private theorem disj_append {l0 l1 l2 : List Nat}",
        "    (h1 : ∀ x ∈ l0, x ∉ l1) (h2 : ∀ x ∈ l0, x ∉ l2) : ∀ x ∈ l0, x ∉ l1 ++ l2 := by",
        "  intro x hx hm",
        "  cases List.mem_append.mp hm with",
        "  | inl h => exact h1 x hx h",
        "  | inr h => exact h2 x hx h",
        "",
        "private theorem memList_false_of_not_mem (x : Nat) (l : List Nat) (h : memList x l = false) : x ∉ l := by",
        "  induction l with",
        "  | nil => intro hm; cases hm",
        "  | cons y ys ih =>",
        "    simp only [memList] at h",
        "    cases hb : Nat.beq x y with",
        "    | true => rw [hb] at h; cases h",
        "    | false =>",
        "      rw [hb] at h",
        "      intro hm",
        "      cases hm with",
        "      | head => exact absurd (Nat.beq_refl x) (by rw [hb]; decide)",
        "      | tail _ htail => exact ih h htail",
        "",
        "private theorem isSortedStrict_pairwise : ∀ l : List Nat, isSortedStrict l = true → l.Pairwise (· < ·)",
        "  | [], _ => List.Pairwise.nil",
        "  | [a], _ => List.pairwise_singleton _ a",
        "  | a :: b :: rest, h => by",
        "    simp only [isSortedStrict, Bool.and_eq_true, Nat.ble_eq] at h",
        "    have hp := isSortedStrict_pairwise (b :: rest) h.2",
        "    refine List.pairwise_cons.mpr ⟨?_, hp⟩",
        "    intro y hy",
        "    cases hy with",
        "    | head => omega",
        "    | tail _ htail =>",
        "      have hby := (List.pairwise_cons.mp hp).1 y htail",
        "      omega",
        "",
        "private theorem pairwise_lt_append {l1 l2 : List Nat} {hi lo : Nat}",
        "    (h1 : l1.Pairwise (· < ·)) (h2 : l2.Pairwise (· < ·))",
        "    (hhi : ∀ x ∈ l1, x ≤ hi) (hlo : ∀ y ∈ l2, lo ≤ y) (hgap : hi < lo) :",
        "    (l1 ++ l2).Pairwise (· < ·) := by",
        "  rw [List.pairwise_append]",
        "  refine ⟨h1, h2, fun x hx y hy => ?_⟩",
        "  have := hhi x hx; have := hlo y hy; omega",
        "",
        "private theorem allLe_sound (bound : Nat) : ∀ l : List Nat, l.all (fun x => Nat.ble x bound) = true → ∀ x ∈ l, x ≤ bound",
        "  | [], _, _, h => by cases h",
        "  | a :: as, h, x, hx => by",
        "    simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at h",
        "    cases hx with",
        "    | head => exact h.1",
        "    | tail _ ht => exact allLe_sound bound as h.2 x ht",
        "",
        "private theorem allGe_sound (bound : Nat) : ∀ l : List Nat, l.all (fun x => Nat.ble bound x) = true → ∀ x ∈ l, bound ≤ x",
        "  | [], _, _, h => by cases h",
        "  | a :: as, h, x, hx => by",
        "    simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at h",
        "    cases hx with",
        "    | head => exact h.1",
        "    | tail _ ht => exact allGe_sound bound as h.2 x ht",
        "",
        "private theorem allOddInRange_sound : ∀ l : List Nat, allOddInRange l = true → ∀ b ∈ l, 3 ≤ b ∧ b ≤ 1999 ∧ b % 2 = 1",
        "  | [], _, _, h => by cases h",
        "  | a :: as, h, x, hx => by",
        "    simp only [allOddInRange, Bool.and_eq_true, Nat.ble_eq] at h",
        "    cases hx with",
        "    | head => exact ⟨h.1.1.1, h.1.1.2, Nat.eq_of_beq_eq_true h.1.2⟩",
        "    | tail _ ht => exact allOddInRange_sound as h.2 x ht",
        "",
        "private theorem allNotMem_sound : ∀ l1 l2 : List Nat, allNotMem l1 l2 = true → ∀ x ∈ l1, x ∉ l2",
        "  | [], _, _, _, h => by cases h",
        "  | a :: as, l2, h, x, hx => by",
        "    simp only [allNotMem, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h",
        "    cases hx with",
        "    | head => exact memList_false_of_not_mem a l2 h.1",
        "    | tail _ ht => exact allNotMem_sound as l2 h.2 x ht",
        "",
        f"def trapOnlyList : List Nat := {trap_bs}",
        "",
        "theorem trapOnlyList_length : trapOnlyList.length = 27 := rfl",
        "theorem trapOnlyList_pairwise_lt : trapOnlyList.Pairwise (· < ·) :=",
        "  isSortedStrict_pairwise trapOnlyList rfl",
        "theorem trapOnlyList_in_range : ∀ b ∈ trapOnlyList, 3 ≤ b ∧ b ≤ 1999 ∧ b % 2 = 1 :=",
        "  allOddInRange_sound trapOnlyList rfl",
        "",
        "theorem trapOnly_cert_all : ∀ b ∈ trapOnlyList, BaseCertified b false :=",
    ]
    t = "all_nil"
    for b in reversed(trap_bs):
        t = f"(all_cons cert_{b} {t})"
    comb.append(f"  {t}")
    comb.append("")

    # Emit 28 split chunks of <= 32 elements each
    for ci, ch in enumerate(split_chunks):
        comb.append(f"private def splitCh_{ci:02d} : List Nat := {ch}")
        comb.append(f"private theorem splitCh_{ci:02d}_len : splitCh_{ci:02d}.length = {len(ch)} := rfl")
        comb.append(f"private theorem splitCh_{ci:02d}_lt : splitCh_{ci:02d}.Pairwise (· < ·) := isSortedStrict_pairwise splitCh_{ci:02d} rfl")
        comb.append(f"private theorem splitCh_{ci:02d}_le : ∀ x ∈ splitCh_{ci:02d}, x ≤ {ch[-1]} := allLe_sound {ch[-1]} splitCh_{ci:02d} rfl")
        comb.append(f"private theorem splitCh_{ci:02d}_ge : ∀ x ∈ splitCh_{ci:02d}, {ch[0]} ≤ x := allGe_sound {ch[0]} splitCh_{ci:02d} rfl")
        comb.append(f"private theorem splitCh_{ci:02d}_rng : ∀ b ∈ splitCh_{ci:02d}, 3 ≤ b ∧ b ≤ 1999 ∧ b % 2 = 1 := allOddInRange_sound splitCh_{ci:02d} rfl")
        comb.append(f"private theorem splitCh_{ci:02d}_disj : ∀ x ∈ trapOnlyList, x ∉ splitCh_{ci:02d} := allNotMem_sound trapOnlyList splitCh_{ci:02d} rfl")
        tc = "all_nil"
        for b in reversed(ch):
            tc = f"(all_cons cert_{b} {tc})"
        comb.append(f"private theorem splitCh_{ci:02d}_cert : ∀ b ∈ splitCh_{ci:02d}, BaseCertified b true := {tc}")
        comb.append("")

    # Combine chunks in a balanced binary tree!
    def build_tree_def(idxs):
        if len(idxs) == 1:
            return f"splitCh_{idxs[0]:02d}"
        mid = len(idxs) // 2
        return f"({build_tree_def(idxs[:mid])} ++ {build_tree_def(idxs[mid:])})"

    all_idxs = list(range(len(split_chunks)))
    comb.append(f"def splitList : List Nat := {build_tree_def(all_idxs)}")
    comb.append("")

    # Prove length, pairwise_lt, in_range, disjoint, cert over the exact balanced tree!
    def build_tree_cert(idxs):
        if len(idxs) == 1:
            return f"splitCh_{idxs[0]:02d}_cert"
        mid = len(idxs) // 2
        return f"(all_append {build_tree_cert(idxs[:mid])} {build_tree_cert(idxs[mid:])})"

    def build_tree_rng(idxs):
        if len(idxs) == 1:
            return f"splitCh_{idxs[0]:02d}_rng"
        mid = len(idxs) // 2
        return f"(all_append {build_tree_rng(idxs[:mid])} {build_tree_rng(idxs[mid:])})"

    def build_tree_le(idxs, bound):
        if len(idxs) == 1:
            hi = split_chunks[idxs[0]][-1]
            if hi == bound:
                return f"splitCh_{idxs[0]:02d}_le"
            return f"(fun x hx => Nat.le_trans (splitCh_{idxs[0]:02d}_le x hx) (by decide : {hi} ≤ {bound}))"
        mid = len(idxs) // 2
        return f"(all_append {build_tree_le(idxs[:mid], bound)} {build_tree_le(idxs[mid:], bound)})"

    def build_tree_ge(idxs, bound):
        if len(idxs) == 1:
            lo = split_chunks[idxs[0]][0]
            if lo == bound:
                return f"splitCh_{idxs[0]:02d}_ge"
            return f"(fun x hx => Nat.le_trans (by decide : {bound} ≤ {lo}) (splitCh_{idxs[0]:02d}_ge x hx))"
        mid = len(idxs) // 2
        return f"(all_append {build_tree_ge(idxs[:mid], bound)} {build_tree_ge(idxs[mid:], bound)})"

    def build_tree_lt(idxs):
        if len(idxs) == 1:
            return f"splitCh_{idxs[0]:02d}_lt"
        mid = len(idxs) // 2
        l_idxs, r_idxs = idxs[:mid], idxs[mid:]
        hi = split_chunks[l_idxs[-1]][-1]
        lo = split_chunks[r_idxs[0]][0]
        return (
            f"(pairwise_lt_append {build_tree_lt(l_idxs)} {build_tree_lt(r_idxs)} "
            f"{build_tree_le(l_idxs, hi)} {build_tree_ge(r_idxs, lo)} (by decide : {hi} < {lo}))"
        )

    def build_tree_disj(idxs):
        if len(idxs) == 1:
            return f"splitCh_{idxs[0]:02d}_disj"
        mid = len(idxs) // 2
        return f"(disj_append {build_tree_disj(idxs[:mid])} {build_tree_disj(idxs[mid:])})"

    comb.append("theorem splitList_length : splitList.length = 878 := by")
    comb.append("  unfold splitList")
    comb.append("  simp only [List.length_append, " + ", ".join(f"splitCh_{ci:02d}_len" for ci in all_idxs) + "]")
    comb.append("")
    comb.append(f"theorem splitList_pairwise_lt : splitList.Pairwise (· < ·) :=\n  {build_tree_lt(all_idxs)}")
    comb.append("")
    comb.append(f"theorem splitList_in_range : ∀ b ∈ splitList, 3 ≤ b ∧ b ≤ 1999 ∧ b % 2 = 1 :=\n  {build_tree_rng(all_idxs)}")
    comb.append("")
    comb.append(f"theorem trapOnly_split_disjoint : ∀ x ∈ trapOnlyList, x ∉ splitList :=\n  {build_tree_disj(all_idxs)}")
    comb.append("")
    comb.append(f"theorem split_cert_all : ∀ b ∈ splitList, BaseCertified b true :=\n  {build_tree_cert(all_idxs)}")
    comb.append("")
    comb.append("end Ouroboros.OddSurveyCert")
    (out_dir / "OddSurveyCert.lean").write_text("\n".join(comb) + "\n")

    print(
        f"Generated {n_shards} shards + OddSurveyCert.lean: "
        f"{len(entries)} bases ({len(trap_only)} trap-only, {len(split)} split), "
        f"min shard work={min(shard_work):,}, max shard work={max(shard_work):,}"
    )


if __name__ == "__main__":
    main()
