module

public import Ouroboros.CycleBounds

@[expose] public section

/-!
# Unconditional Classification of Base-10 Odd Cycles with `m ≤ 8` Odd Members

Proves `Ouroboros.cycle_m_le_8_classification` purely in the Lean 4 kernel
(zero `sorry`, zero `native_decide`, standard axioms only, no size cutoff):
every odd cycle `C : OddCycle m` with `m ≤ 8` is either the all-`1` repetition
`(x_i, k_i) = (1, 1)` or an even-length alternation of `(5, 1)` and `(13, 3)`.

The proof has two elementary arithmetic stages:
1. **Product-bound cutoff (`∃ i, C.x i < 370`):** Assuming `C.x i ≥ 370` for all `i`,
   the exact identity `∏ (d(x_i) x_i + 1) = 2^K ∏ x_i` yields
   `370^m * 2^J ≤ 371^n1 * 1111^n3 * 1851^n5 * 2591^n7 * 3331^n9`,
   where `n5 = n3 + n7`, `n1 + n3 + n5 + n7 + n9 = m ≤ 8`, and
   `J = minExpAux 26 D m ≤ K` with `D = 3^(n3 + 2*n9) * 5^n5 * 7^n7`.
   All 174 feasible digit-count tuples strictly violate this inequality (checked
   by kernel reduction), forcing some `C.x i₀ < 370`.
2. **Finite orbit exclusion (`odd s < 370`, `1 ≤ r ≤ 8`):** For all 185 odd
   starting values `s < 370`, iterating the odd-to-odd map `oddStep20` up to 8
   steps by kernel reduction shows that only `s ∈ {1, 5, 13}` can return to `s`
   within 8 odd steps; `s = 1` forces all `(1, 1)` and `s ∈ {5, 13}` forces
   even `m` and alternating `(5, 1)` / `(13, 3)`.
-/

namespace Ouroboros

/-- Structural search for the least exponent `e' ≥ e` with `D < 2^e'`. -/
private def minExpAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, e => e
  | fuel + 1, D, e => if D < 2 ^ e then e else minExpAux fuel D (e + 1)

private lemma minExpAux_le {fuel D e K : ℕ} (he : e ≤ K) (hD : D < 2 ^ K) :
    minExpAux fuel D e ≤ K := by
  induction fuel generalizing e with
  | zero => exact he
  | succ fuel ih =>
    unfold minExpAux
    split_ifs with hlt
    · exact he
    · have hle : 2 ^ e ≤ D := Nat.le_of_not_lt hlt
      have hpow : 2 ^ e < 2 ^ K := lt_of_le_of_lt hle hD
      have heK : e < K := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
      exact ih (by omega)

/-- Kernel-reducible strict inequality test for a feasible digit-count tuple at cutoff `S = 370`. -/
private def tupleOk (n1 n3 n7 n9 : ℕ) : Bool :=
  let n5 := n3 + n7
  let m := n1 + n3 + n5 + n7 + n9
  if m = 0 ∨ 8 < m then true
  else
    let D := 3 ^ (n3 + 2 * n9) * 5 ^ n5 * 7 ^ n7
    let J := minExpAux 26 D m
    decide (371 ^ n1 * 1111 ^ n3 * 1851 ^ n5 * 2591 ^ n7 * 3331 ^ n9 < 370 ^ m * 2 ^ J)

/-- Exhaustive check over all feasible digit-count tuples `(n1, n3, n5, n7, n9)` with `n5 = n3 + n7`
    and `1 ≤ m ≤ 8`. -/
private def allTuplesOk : Bool :=
  (List.range 5).all fun n3 =>
    (List.range (5 - n3)).all fun n7 =>
      let rem := 8 - 2 * (n3 + n7)
      (List.range (rem + 1)).all fun n9 =>
        (List.range (rem - n9 + 1)).all fun n1 =>
          tupleOk n1 n3 n7 n9

private lemma allTuplesOk_true : allTuplesOk = true := rfl

private lemma tuple_bound_lt {n1 n3 n7 n9 : ℕ}
    (hm1 : 1 ≤ n1 + n3 + (n3 + n7) + n7 + n9)
    (hm8 : n1 + n3 + (n3 + n7) + n7 + n9 ≤ 8) :
    371 ^ n1 * 1111 ^ n3 * 1851 ^ (n3 + n7) * 2591 ^ n7 * 3331 ^ n9 <
      370 ^ (n1 + n3 + (n3 + n7) + n7 + n9) *
        2 ^ minExpAux 26 (3 ^ (n3 + 2 * n9) * 5 ^ (n3 + n7) * 7 ^ n7)
            (n1 + n3 + (n3 + n7) + n7 + n9) := by
  have h1 := List.all_eq_true.mp allTuplesOk_true n3 (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 n7 (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 n9 (List.mem_range.mpr (by omega))
  have h4 := List.all_eq_true.mp h3 n1 (List.mem_range.mpr (by omega))
  dsimp only [tupleOk] at h4
  have hnot : ¬ (n1 + n3 + (n3 + n7) + n7 + n9 = 0 ∨ 8 < n1 + n3 + (n3 + n7) + n7 + n9) := by omega
  simp only [hnot, ↓reduceIte] at h4
  exact of_decide_eq_true h4

/-- Every odd cycle with `m ≤ 8` odd members has at least one odd member `< 370`. -/
private lemma cycle_exists_lt_370 {m : ℕ} (C : OddCycle m) (hm8 : m ≤ 8) :
    ∃ i : Fin m, C.x i < 370 := by
  by_contra hall
  push Not at hall
  have hprod := cycle_prod_eq_nat C
  have hpx_pos : 0 < ∏ i : Fin m, C.x i := Finset.prod_pos (fun i _ => C.x_pos i)
  have hstep_le : ∀ i : Fin m,
      370 * (d (C.x i) * C.x i + 1) ≤ (d (C.x i) * 370 + 1) * C.x i := by
    intro i
    have hge := hall i
    have hmul : 370 * (d (C.x i) * C.x i) = (d (C.x i) * 370) * C.x i := by ring
    nlinarith
  have hprod_le :
      ∏ i : Fin m, (370 * (d (C.x i) * C.x i + 1)) ≤
        ∏ i : Fin m, ((d (C.x i) * 370 + 1) * C.x i) :=
    Finset.prod_le_prod (fun i _ => hstep_le i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod, ← mul_assoc] at hprod_le
  have hineq : 370 ^ m * 2 ^ C.totalHalvings ≤ ∏ i : Fin m, (d (C.x i) * 370 + 1) :=
    Nat.le_of_mul_le_mul_right hprod_le hpx_pos
  have hrhs :
      (∏ i : Fin m, (d (C.x i) * 370 + 1)) =
        371 ^ C.n1 * 1111 ^ C.n3 * 1851 ^ C.n5 * 2591 ^ C.n7 * 3331 ^ C.n9 := by
    have hpt : ∀ i : Fin m,
        d (C.x i) * 370 + 1 =
          371 ^ (if d (C.x i) = 1 then 1 else 0) *
          1111 ^ (if d (C.x i) = 3 then 1 else 0) *
          1851 ^ (if d (C.x i) = 5 then 1 else 0) *
          2591 ^ (if d (C.x i) = 7 then 1 else 0) *
          3331 ^ (if d (C.x i) = 9 then 1 else 0) := by
      intro i
      rcases C.d_mem i with h | h | h | h | h <;> simp [h]
    simp_rw [hpt]
    simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_boole, Nat.cast_id]
    rfl
  rw [hrhs] at hineq
  have h5 := cycle_n5_eq_n3_add_n7 C
  have hsum := cycle_digit_counts_sum C
  have hD_fac := cycle_digitProd_factorization C
  have hD_lt := cycle_digitProd_lt_two_pow C
  have hmK := cycle_m_le_totalHalvings C
  have hD_eq : C.digitProd = 3 ^ (C.n3 + 2 * C.n9) * 5 ^ (C.n3 + C.n7) * 7 ^ C.n7 := by
    rw [hD_fac]; unfold OddCycle.aExp OddCycle.bExp OddCycle.cExp; rw [h5]
  have hJ_le : minExpAux 26 (3 ^ (C.n3 + 2 * C.n9) * 5 ^ (C.n3 + C.n7) * 7 ^ C.n7) m ≤
      C.totalHalvings :=
    minExpAux_le hmK (hD_eq ▸ hD_lt)
  have hpow_le :
      370 ^ m * 2 ^ minExpAux 26 (3 ^ (C.n3 + 2 * C.n9) * 5 ^ (C.n3 + C.n7) * 7 ^ C.n7) m ≤
        370 ^ m * 2 ^ C.totalHalvings :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hJ_le)
  have hm_eq : C.n1 + C.n3 + (C.n3 + C.n7) + C.n7 + C.n9 = m := by omega
  have hlt := tuple_bound_lt (n1 := C.n1) (n3 := C.n3) (n7 := C.n7) (n9 := C.n9)
    (by have := C.hm; omega) (by omega)
  rw [hm_eq, ← h5] at hlt
  rw [← h5] at hpow_le
  exact absurd (lt_of_le_of_lt (le_trans hpow_le hineq) hlt) (Nat.lt_irrefl _)

/-- Structural halving-stripper with fixed fuel. -/
private def strip2Fuel : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
    match Nat.beq (n % 2) 0 with
    | true => strip2Fuel fuel (n / 2)
    | false => n

private lemma strip2Fuel_spec (fuel n : ℕ) : ∃ t : ℕ, n = 2 ^ t * strip2Fuel fuel n := by
  induction fuel generalizing n with
  | zero => exact ⟨0, by simp [strip2Fuel]⟩
  | succ fuel ih =>
    unfold strip2Fuel
    cases hb : Nat.beq (n % 2) 0 with
    | true =>
      have hev : n % 2 = 0 := Nat.eq_of_beq_eq_true hb
      obtain ⟨t, ht⟩ := ih (n / 2)
      refine ⟨t + 1, ?_⟩
      rw [pow_succ', mul_assoc, ← ht]
      omega
    | false => exact ⟨0, by simp⟩

/-- Candidate odd-to-odd map using 20 halving fuel steps (sufficient whenever output is odd). -/
private def oddStep20 (x : ℕ) : ℕ := strip2Fuel 20 ((x % 10) * x + 1)

/-- Checks `steps` successive `oddStep20` steps from `cur`, verifying each output is odd and
    never returns to `s` unless `s ∈ {1, 5, 13}`. -/
private def orbitCheckAux (s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, cur =>
    let nxt := oddStep20 cur
    Nat.beq (nxt % 2) 1 &&
      (Nat.beq s 1 || Nat.beq s 5 || Nat.beq s 13 || !(Nat.beq nxt s)) &&
      orbitCheckAux s steps nxt

/-- Depth-`dep` binary-tree verifier covering all odd starts `2 * j + 1` with `lo ≤ j < lo + 2^dep`
    and `j < 185` (depth 8 avoids kernel recursion depth limits without raising `maxRecDepth`). -/
private def checkOrbitsTree (lo : ℕ) : ℕ → Bool
  | 0 =>
    match Nat.blt lo 185 with
    | true => orbitCheckAux (2 * lo + 1) 8 (2 * lo + 1)
    | false => true
  | dep + 1 => checkOrbitsTree lo dep && checkOrbitsTree (lo + 2 ^ dep) dep

private lemma checkOrbitsTree_true : checkOrbitsTree 0 8 = true := rfl

private lemma checkOrbitsTree_sound (lo dep : ℕ) (h : checkOrbitsTree lo dep = true) :
    ∀ j : ℕ, lo ≤ j → j < lo + 2 ^ dep → j < 185 →
      orbitCheckAux (2 * j + 1) 8 (2 * j + 1) = true := by
  induction dep generalizing lo with
  | zero =>
    intro j hjlo hjhi hj185
    have hjeq : j = lo := by omega
    subst hjeq
    unfold checkOrbitsTree at h
    have hblt : Nat.blt j 185 = true := Nat.blt_eq.mpr hj185
    rw [hblt] at h
    exact h
  | succ dep ih =>
    unfold checkOrbitsTree at h
    simp only [Bool.and_eq_true] at h
    intro j hjlo hjhi hj185
    by_cases hleft : j < lo + 2 ^ dep
    · exact ih lo h.1 j hjlo hleft hj185
    · have hpow : 2 ^ (dep + 1) = 2 ^ dep + 2 ^ dep := by rw [pow_succ, mul_two]
      exact ih (lo + 2 ^ dep) h.2 j (by omega) (by omega) hj185

private lemma orbitCheckAux_sound (s steps cur : ℕ) (h : orbitCheckAux s steps cur = true) :
    ∀ r : ℕ, r < steps →
      (oddStep20^[r + 1] cur) % 2 = 1 ∧
        (s = 1 ∨ s = 5 ∨ s = 13 ∨ oddStep20^[r + 1] cur ≠ s) := by
  induction steps generalizing cur with
  | zero => intro r hr; omega
  | succ steps ih =>
    unfold orbitCheckAux at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨hodd, hcond⟩, hrest⟩
    intro r hr
    cases r with
    | zero =>
      refine ⟨by simpa using Nat.eq_of_beq_eq_true hodd, ?_⟩
      rcases hcond with ((h1 | h5) | h13) | hne
      · exact Or.inl (Nat.eq_of_beq_eq_true h1)
      · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h5))
      · exact Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h13)))
      · exact Or.inr (Or.inr (Or.inr (by simpa using Nat.ne_of_beq_eq_false hne)))
    | succ r =>
      rw [Function.iterate_succ_apply]
      exact ih (oddStep20 cur) hrest r (by omega)

private lemma cycle_oddStep20_eq {m : ℕ} (C : OddCycle m) (i : Fin m)
    (hodd : oddStep20 (C.x i) % 2 = 1) :
    oddStep20 (C.x i) = C.x (finNext C.hm i) := by
  obtain ⟨t, ht⟩ := strip2Fuel_spec 20 (d (C.x i) * C.x i + 1)
  change d (C.x i) * C.x i + 1 = 2 ^ t * oddStep20 (C.x i) at ht
  have heq : 2 ^ t * oddStep20 (C.x i) = 2 ^ C.k i * C.x (finNext C.hm i) := by
    rw [← ht, C.step i]
  exact (two_pow_mul_odd_inj hodd (C.x_odd (finNext C.hm i)) heq).2

private lemma cycle_member_in_1_5_13 {m : ℕ} (C : OddCycle m) (hm8 : m ≤ 8)
    (i0 : Fin m) (hlt : C.x i0 < 370) :
    C.x i0 = 1 ∨ C.x i0 = 5 ∨ C.x i0 = 13 := by
  have hodd0 := C.x_odd i0
  have hj_lt : C.x i0 / 2 < 185 := by omega
  have hs_eq : 2 * (C.x i0 / 2) + 1 = C.x i0 := by omega
  have horb := checkOrbitsTree_sound 0 8 checkOrbitsTree_true (C.x i0 / 2)
    (Nat.zero_le _) (by omega) hj_lt
  rw [hs_eq] at horb
  have hcheck := orbitCheckAux_sound (C.x i0) 8 (C.x i0) horb
  have hiter : ∀ r : ℕ, r ≤ 8 → C.x (finAdd C.hm i0 r) = oddStep20^[r] (C.x i0) := by
    intro r hr
    induction r with
    | zero => simp [finAdd_zero]
    | succ r ih =>
      have hprev := ih (by omega)
      have hodd_next : (oddStep20^[r + 1] (C.x i0)) % 2 = 1 := (hcheck r (by omega)).1
      rw [Function.iterate_succ_apply'] at hodd_next ⊢
      rw [finAdd_succ, ← cycle_oddStep20_eq C (finAdd C.hm i0 r) (by rw [hprev]; exact hodd_next),
        hprev]
  have hm_eq := hiter m hm8
  rw [finAdd_self] at hm_eq
  have hm_pos : 0 < m := C.hm
  have hlast := (hcheck (m - 1) (by omega)).2
  have hsub : m - 1 + 1 = m := by omega
  rw [hsub, ← hm_eq] at hlast
  rcases hlast with h | h | h | hne
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd rfl hne

private lemma cycle_step_5 {m : ℕ} (C : OddCycle m) (i : Fin m) (hx : C.x i = 5) :
    C.x (finNext C.hm i) = 13 ∧ C.k i = 1 := by
  have hst := C.step i
  rw [hx] at hst
  have h26 : d 5 * 5 + 1 = 26 := by decide
  rw [h26] at hst
  have heq : 2 ^ C.k i * C.x (finNext C.hm i) = 2 ^ 1 * 13 := by omega
  have hinj := two_pow_mul_odd_inj (C.x_odd (finNext C.hm i)) (by decide : 13 % 2 = 1) heq
  exact ⟨hinj.2, hinj.1⟩

private lemma cycle_step_13 {m : ℕ} (C : OddCycle m) (i : Fin m) (hx : C.x i = 13) :
    C.x (finNext C.hm i) = 5 ∧ C.k i = 3 := by
  have hst := C.step i
  rw [hx] at hst
  have h40 : d 13 * 13 + 1 = 40 := by decide
  rw [h40] at hst
  have heq : 2 ^ C.k i * C.x (finNext C.hm i) = 2 ^ 3 * 5 := by omega
  have hinj := two_pow_mul_odd_inj (C.x_odd (finNext C.hm i)) (by decide : 5 % 2 = 1) heq
  exact ⟨hinj.2, hinj.1⟩

private lemma cycle_contains_five_classification {m : ℕ} (C : OddCycle m)
    (i5 : Fin m) (h5 : C.x i5 = 5) :
    2 ∣ m ∧
      ((∀ i : Fin m, if i.val % 2 = 0 then C.x i = 5 ∧ C.k i = 1 else C.x i = 13 ∧ C.k i = 3) ∨
       (∀ i : Fin m, if i.val % 2 = 0 then C.x i = 13 ∧ C.k i = 3 else C.x i = 5 ∧ C.k i = 1)) := by
  have halt : ∀ r : ℕ,
      if r % 2 = 0 then
        C.x (finAdd C.hm i5 r) = 5 ∧ C.k (finAdd C.hm i5 r) = 1
      else
        C.x (finAdd C.hm i5 r) = 13 ∧ C.k (finAdd C.hm i5 r) = 3 := by
    intro r
    induction r with
    | zero =>
      simp only [Nat.zero_mod, ↓reduceIte, finAdd_zero]
      exact ⟨h5, (cycle_step_5 C i5 h5).2⟩
    | succ r ih =>
      by_cases hr : r % 2 = 0
      · simp only [hr, ↓reduceIte] at ih
        have hnext_x : C.x (finAdd C.hm i5 (r + 1)) = 13 := by
          rw [finAdd_succ]; exact (cycle_step_5 C _ ih.1).1
        have hnext_k : C.k (finAdd C.hm i5 (r + 1)) = 3 := (cycle_step_13 C _ hnext_x).2
        have hne : ¬ ((r + 1) % 2 = 0) := by omega
        simp only [hne, ↓reduceIte]
        exact ⟨hnext_x, hnext_k⟩
      · simp only [hr, ↓reduceIte] at ih
        have hnext_x : C.x (finAdd C.hm i5 (r + 1)) = 5 := by
          rw [finAdd_succ]; exact (cycle_step_13 C _ ih.1).1
        have hnext_k : C.k (finAdd C.hm i5 (r + 1)) = 1 := (cycle_step_5 C _ hnext_x).2
        have hev : (r + 1) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte]
        exact ⟨hnext_x, hnext_k⟩
  have h2m : 2 ∣ m := by
    have hm_alt := halt m
    rw [finAdd_self] at hm_alt
    by_cases hm_ev : m % 2 = 0
    · exact Nat.dvd_of_mod_eq_zero hm_ev
    · simp only [hm_ev, ↓reduceIte] at hm_alt
      omega
  refine ⟨h2m, ?_⟩
  have hreach : ∀ j : Fin m, finAdd C.hm i5 ((j.val + m - i5.val) % m) = j := by
    intro j
    apply Fin.ext
    change (i5.val + (j.val + m - i5.val) % m) % m = j.val
    have hi' := i5.isLt; have hj' := j.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : i5.val + (j.val + m - i5.val) = j.val + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj']
  have hpar : ∀ j : Fin m,
      ((j.val + m - i5.val) % m) % 2 = (j.val + (m - i5.val)) % 2 := by
    intro j
    have hi' := i5.isLt
    have hrew : j.val + m - i5.val = j.val + (m - i5.val) := by omega
    rw [hrew, Nat.mod_mod_of_dvd _ h2m]
  have hm_mod : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2m
  by_cases hi5_ev : i5.val % 2 = 0
  · left
    intro j
    have hj := halt ((j.val + m - i5.val) % m)
    rw [hreach j, hpar j] at hj
    have hiff : (j.val + (m - i5.val)) % 2 = 0 ↔ j.val % 2 = 0 := by
      have hi' := i5.isLt; omega
    by_cases hj_ev : j.val % 2 = 0
    · simp only [hj_ev, ↓reduceIte]
      simpa [hiff.mpr hj_ev] using hj
    · simp only [hj_ev, ↓reduceIte]
      have hne : ¬ ((j.val + (m - i5.val)) % 2 = 0) := by omega
      simpa [hne] using hj
  · right
    intro j
    have hj := halt ((j.val + m - i5.val) % m)
    rw [hreach j, hpar j] at hj
    have hiff : (j.val + (m - i5.val)) % 2 = 0 ↔ j.val % 2 ≠ 0 := by
      have hi' := i5.isLt; omega
    by_cases hj_ev : j.val % 2 = 0
    · simp only [hj_ev, ↓reduceIte]
      have hne : ¬ ((j.val + (m - i5.val)) % 2 = 0) := by omega
      simpa [hne] using hj
    · simp only [hj_ev, ↓reduceIte]
      simpa [hiff.mpr hj_ev] using hj

/-- Unconditional pure-kernel classification of all base-10 odd cycles with `m ≤ 8` odd members
    (primitive or repeated, with no size cutoff): every such cycle is either a repetition of
    `(x, k) = (1, 1)` or an even-length alternation of `(5, 1)` and `(13, 3)`. -/
theorem cycle_m_le_8_classification {m : ℕ} (C : OddCycle m) (hm8 : m ≤ 8) :
    (∀ i : Fin m, C.x i = 1 ∧ C.k i = 1) ∨
    (2 ∣ m ∧
      ((∀ i : Fin m, if i.val % 2 = 0 then C.x i = 5 ∧ C.k i = 1 else C.x i = 13 ∧ C.k i = 3) ∨
       (∀ i : Fin m, if i.val % 2 = 0 then C.x i = 13 ∧ C.k i = 3 else C.x i = 5 ∧ C.k i = 1))) := by
  obtain ⟨i0, hlt⟩ := cycle_exists_lt_370 C hm8
  rcases cycle_member_in_1_5_13 C hm8 i0 hlt with h1 | h5 | h13
  · exact Or.inl ((cycle_contains_one_iff C).mp ⟨i0, h1⟩)
  · exact Or.inr (cycle_contains_five_classification C i0 h5)
  · exact Or.inr (cycle_contains_five_classification C (finNext C.hm i0) (cycle_step_13 C i0 h13).1)

end Ouroboros
