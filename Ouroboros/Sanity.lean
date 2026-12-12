/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Challenge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Literal-Mode Statement-Fidelity Sanity Checks for `OuroborosChallenge`
Concrete affirmative and negative tests covering all 100 kernel-checked definitions
in `Challenge.lean`, hypothesis-satisfiability witnesses and binder-inhabitation checks
for quantified theorems, and the pure-kernel `↔ ¬ NoCycleAbove10Pow15` conditional
receipt for `thm_cycle_tail_64000`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace OuroborosSanity

open OuroborosChallenge

/-! ## Helper Cycles and Orbit Invariants -/

def cycleOne : OddCycle 1 where
  hm := by decide
  x := fun _ => 1
  k := fun _ => 1
  x_pos := fun _ => by decide
  x_odd := fun _ => by decide
  k_pos := fun _ => by decide
  step := fun i => by fin_cases i; decide

def cycleOne3 : OddCycle 3 where
  hm := by decide
  x := fun _ => 1
  k := fun _ => 1
  x_pos := fun _ => by decide
  x_odd := fun _ => by decide
  k_pos := fun _ => by decide
  step := fun i => by fin_cases i <;> decide

def cycleFive : OddCycle 2 where
  hm := by decide
  x := fun i => if i.val = 0 then 5 else 13
  k := fun i => if i.val = 0 then 1 else 3
  x_pos := fun i => by fin_cases i <;> decide
  x_odd := fun i => by fin_cases i <;> decide
  k_pos := fun i => by fin_cases i <;> decide
  step := fun i => by fin_cases i <;> decide

/-- Single-orbit sanity check: `1 → 2 → 1` is a `2`-step cycle of `f`. -/
theorem sanity_pos_f_cycle_one : f^[2] 1 = 1 := by decide

/-- Single-orbit sanity check: `5 → 26 → 13 → 40 → 20 → 10 → 5` is a `6`-step cycle of `f`. -/
theorem sanity_pos_f_cycle_five : f^[6] 5 = 5 := by decide

theorem f_cycle_one_orbit : ∀ k : ℕ, f^[k] 1 = 1 ∨ f^[k] 1 = 2 := by
  intro k
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · rw [h]; right; decide
    · rw [h]; left; decide

theorem f_cycle_five_orbit : ∀ k : ℕ,
    f^[k] 5 = 5 ∨ f^[k] 5 = 26 ∨ f^[k] 5 = 13 ∨
    f^[k] 5 = 40 ∨ f^[k] 5 = 20 ∨ f^[k] 5 = 10 := by
  intro k
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h | h | h | h <;> rw [h]
    · right; left; decide
    · right; right; left; decide
    · right; right; right; left; decide
    · right; right; right; right; left; decide
    · right; right; right; right; right; decide
    · left; decide

theorem T_one_fixed : ∀ k : ℕ, T^[k] 1 = 1 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; decide

theorem fb3_one_orbit : ∀ k : ℕ, (f_b 3)^[k] 1 = 1 ∨ (f_b 3)^[k] 1 = 2 := by
  intro k
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · right; decide
    · left; decide

theorem fb3_five_runaway : ∀ k : ℕ,
    ((f_b 3)^[k] 5) % 2 = 1 ∧ ((f_b 3)^[k] 5) % 3 = 2 ∧ 5 + k ≤ (f_b 3)^[k] 5 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨hodd, hmod, hge⟩
    rw [Function.iterate_succ_apply']
    generalize (f_b 3)^[k] 5 = x at hodd hmod hge ⊢
    have hstep : f_b 3 x = 2 * x + 1 := by
      unfold f_b
      split_ifs with he
      · omega
      · rw [hmod]
    rw [hstep]
    omega

/-! ## Group A: Core Maps, Reachability, Basins, and Counts -/

theorem f_pos : f 7 = 50 := by decide
theorem f_neg : f 7 ≠ 22 := by decide

theorem f_b_pos : f_b 4 3 = 10 := by decide
theorem f_b_neg : f_b 4 3 ≠ 1 := by decide

theorem d_pos : d 37 = 7 := by decide
theorem d_neg : d 37 ≠ 3 := by decide

theorem T_pos : T 3 = 5 := by decide
theorem T_neg : T 3 ≠ 10 := by decide

theorem T_C_pos : T_C 3 = 5 := by decide
theorem T_C_neg : T_C 3 ≠ 10 := by decide

theorem T_b_pos : T_b 4 3 = 5 := by decide
theorem T_b_neg : T_b 4 3 ≠ 10 := by decide

theorem Reaches_pos : Reaches f 2 1 := ⟨1, by decide⟩
theorem Reaches_neg : ¬ Reaches f 1 5 := by
  rintro ⟨k, hk⟩
  rcases f_cycle_one_orbit k with h | h <;> omega

theorem InBasin1_pos : InBasin1 31 := ⟨6, by decide⟩
theorem InBasin1_neg : ¬ InBasin1 5 := by
  rintro ⟨k, hk⟩
  rcases f_cycle_five_orbit k with h | h | h | h | h | h <;> omega

theorem InBasin5_pos : InBasin5 3 := ⟨2, by decide⟩
theorem InBasin5_neg : ¬ InBasin5 1 := Reaches_neg

theorem N1_pos : N1 1 = 1 := by
  unfold N1
  rw [show Finset.Icc 1 1 = {1} by decide, Finset.filter_singleton]
  split_ifs with h
  · rfl
  · exact absurd ⟨rfl, ⟨0, rfl⟩⟩ h

theorem N1_neg : N1 0 ≠ 1 := by
  unfold N1
  simp

theorem N1All_pos : N1All 2 = 2 := by
  unfold N1All
  have h1 : Reaches f 1 1 := ⟨0, rfl⟩
  have h2 : Reaches f 2 1 := ⟨1, by decide⟩
  rw [show Finset.Icc 1 2 = insert 1 {2} by decide, Finset.filter_insert, Finset.filter_singleton]
  simp only [h1, h2, ite_true]
  decide

theorem N1All_neg : N1All 0 ≠ 1 := by
  unfold N1All
  simp

theorem N5_pos : N5 3 = 1 := by
  unfold N5
  rw [show Finset.Icc 1 3 = insert 1 (insert 2 {3}) by decide, Finset.filter_insert]
  split_ifs with h1
  · exact absurd h1.2 Reaches_neg
  · rw [Finset.filter_insert]
    split_ifs with h2
    · exfalso; exact absurd h2.1 (by decide)
    · rw [Finset.filter_singleton]
      split_ifs with h3
      · rfl
      · exact absurd ⟨rfl, InBasin5_pos⟩ h3

theorem N5_neg : N5 1 ≠ 1 := by
  unfold N5
  rw [show Finset.Icc 1 1 = {1} by decide, Finset.filter_singleton]
  split_ifs with h
  · exact absurd h.2 Reaches_neg
  · decide

theorem N5All_pos : N5All 3 = 1 := by
  unfold N5All
  have h25 : ¬ Reaches f 2 5 := by
    rintro ⟨k, hk⟩
    cases k with
    | zero => exact absurd hk (by decide)
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      change f^[k] 1 = 5 at hk
      exact Reaches_neg ⟨k, hk⟩
  have h35 : Reaches f 3 5 := InBasin5_pos
  rw [show Finset.Icc 1 3 = insert 1 (insert 2 {3}) by decide,
    Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  simp only [Reaches_neg, h25, h35, ite_false, ite_true]
  rfl

theorem N5All_neg : N5All 1 ≠ 1 := by
  unfold N5All
  rw [show Finset.Icc 1 1 = {1} by decide, Finset.filter_singleton]
  simp only [Reaches_neg, ite_false, Finset.card_empty]
  decide

theorem NTree_pos : NTree 3 3 = 1 := by
  unfold NTree
  have h13 : ¬ Reaches f 1 3 := by
    rintro ⟨k, hk⟩
    rcases f_cycle_one_orbit k with h | h <;> omega
  rw [show Finset.Icc 1 3 = insert 1 (insert 2 {3}) by decide, Finset.filter_insert]
  split_ifs with h1
  · exact absurd h1.2 h13
  · rw [Finset.filter_insert]
    split_ifs with h2
    · exfalso; exact absurd h2.1 (by decide)
    · rw [Finset.filter_singleton]
      split_ifs with h3
      · rfl
      · exact absurd ⟨rfl, ⟨0, rfl⟩⟩ h3

theorem NTree_neg : NTree 3 1 ≠ 1 := by
  unfold NTree
  have h13 : ¬ Reaches f 1 3 := by
    rintro ⟨k, hk⟩
    rcases f_cycle_one_orbit k with h | h <;> omega
  rw [show Finset.Icc 1 1 = {1} by decide, Finset.filter_singleton]
  split_ifs with h
  · exact absurd h.2 h13
  · decide

theorem countUpTo_pos : countUpTo ({1} : Set ℕ) 2 = 1 := by
  unfold countUpTo
  rw [show Finset.Icc 1 2 = insert 1 {2} by decide, Finset.filter_insert, Finset.filter_singleton]
  have h1 : (1 : ℕ) ∈ ({1} : Set ℕ) := rfl
  have h2 : (2 : ℕ) ∉ ({1} : Set ℕ) := by decide
  simp only [h1, h2, ite_true, ite_false]
  decide

theorem countUpTo_neg : countUpTo ({1} : Set ℕ) 2 ≠ 2 := by
  rw [countUpTo_pos]
  decide

theorem countFrac_pos : countFrac ({1} : Set ℕ) 2 = (1 : ℝ) / 2 := by
  unfold countFrac
  rw [show Finset.Icc 1 2 = insert 1 {2} by decide, Finset.filter_insert, Finset.filter_singleton]
  have h1 : (1 : ℕ) ∈ ({1} : Set ℕ) := rfl
  have h2 : (2 : ℕ) ∉ ({1} : Set ℕ) := by decide
  simp only [h1, h2, ite_true, ite_false, Finset.card_singleton]
  norm_num

theorem countFrac_neg : countFrac ({1} : Set ℕ) 2 ≠ 1 := by
  rw [countFrac_pos]
  norm_num

/-! ## Group B: Descent Sets, Affine Coding, and Densities -/

theorem E_k_pos : 3 ∈ E_k 1 := by
  refine ⟨by decide, fun j hj1 hj2 => ?_⟩
  have hj : j = 1 := by omega
  subst hj
  decide

theorem E_k_neg : 2 ∉ E_k 1 := by
  rintro ⟨_, h⟩
  have h1 := h 1 le_rfl le_rfl
  revert h1
  decide

theorem NoDescent_pos : 5 ∈ NoDescent := by
  refine ⟨by decide, fun m _ => ?_⟩
  rcases f_cycle_five_orbit m with h | h | h | h | h | h <;> omega

theorem NoDescent_neg : 2 ∉ NoDescent := by
  rintro ⟨_, h⟩
  have h1 := h 1 le_rfl
  revert h1
  decide

theorem D_k_pos : 3 ∈ D_k 10 1 := by
  refine ⟨by decide, fun j hj1 hj2 => ?_⟩
  have hj : j = 1 := by omega
  subst hj
  decide

theorem D_k_neg : 2 ∉ D_k 10 1 := by
  rintro ⟨_, h⟩
  have h1 := h 1 le_rfl le_rfl
  revert h1
  decide

theorem DescentSet_pos : 2 ∈ DescentSet 10 := ⟨by decide, 1, le_rfl, by decide⟩

theorem DescentSet_neg : 1 ∉ DescentSet 10 := by
  rintro ⟨_, m, _, hm⟩
  rcases f_cycle_one_orbit m with h | h
  · change f^[m] 1 < 1 at hm; omega
  · change f^[m] 1 < 1 at hm; omega

theorem HasNaturalDensity_pos : HasNaturalDensity (∅ : Set ℕ) 0 := by
  unfold HasNaturalDensity countUpTo
  simp [tendsto_const_nhds]

theorem HasNaturalDensity_neg : ¬ HasNaturalDensity (∅ : Set ℕ) 1 := by
  intro h
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique HasNaturalDensity_pos h
  norm_num at h01

theorem affAB_pos : affAB 10 3 1 = (3, 1) := by decide
theorem affAB_neg : affAB 10 3 1 ≠ (1, 0) := by decide

theorem SurvRes_pos : (⟨3, by decide⟩ : Fin 10) ∈ SurvRes 10 1 := by decide
theorem SurvRes_neg : (⟨2, by decide⟩ : Fin 10) ∉ SurvRes 10 1 := by decide

theorem p_k_pos : p_k 10 1 = (2 : ℝ) / 5 := by
  unfold p_k
  have hc : (SurvRes 10 1).card = 4 := by decide
  rw [hc]
  norm_num

theorem p_k_neg : p_k 10 1 ≠ 0 := by
  rw [p_k_pos]
  norm_num

theorem p_infty_pos : p_infty 2 = 0 := by
  unfold p_infty
  have hnn : ∀ k : ℕ, 0 ≤ p_k 2 (k + 1) := fun k => by
    unfold p_k
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h0 : p_k 2 1 = 0 := by
    unfold p_k
    have hc : (SurvRes 2 1).card = 0 := by decide
    rw [hc]
    norm_num
  have hbdd : BddBelow (Set.range (fun k : ℕ => p_k 2 (k + 1))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hnn k⟩
  exact le_antisymm ((ciInf_le hbdd 0).trans_eq h0) (le_ciInf hnn)

theorem p_infty_neg : p_infty 2 ≠ 1 := by
  rw [p_infty_pos]
  norm_num

/-! ## Group C: Even-Base Markov Chains and Drift -/

theorem digit4k_pos : digit4k (k := 1) ⟨1, by decide⟩ = 3 := by decide
theorem digit4k_neg : digit4k (k := 1) ⟨1, by decide⟩ ≠ 1 := by decide

theorem next4kA_pos : (next4kA 1 (by decide) ⟨0, by decide⟩).val = 0 := by decide
theorem next4kA_neg : (next4kA 1 (by decide) ⟨0, by decide⟩).val ≠ 1 := by decide

theorem next4kB_pos : (next4kB 1 (by decide) ⟨0, by decide⟩).val = 1 := by decide
theorem next4kB_neg : (next4kB 1 (by decide) ⟨0, by decide⟩).val ≠ 0 := by decide

theorem P4kOp_pos : P4kOp 1 (by decide) (fun _ => (1 : ℝ)) ⟨0, by decide⟩ = 1 := by
  unfold P4kOp
  norm_num

theorem P4kOp_neg : P4kOp 1 (by decide) (fun _ => (1 : ℝ)) ⟨0, by decide⟩ ≠ 0 := by
  rw [P4kOp_pos]
  norm_num

theorem IsStationary4k_pos : IsStationary4k 1 (by decide) (fun _ => (1 / 2 : ℝ)) := by
  refine ⟨fun _ => by norm_num, ?_, fun g => ?_⟩
  · rw [Fin.sum_univ_two]; norm_num
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    unfold P4kOp
    have hA0 : next4kA 1 (by decide) 0 = 0 := by decide
    have hB0 : next4kB 1 (by decide) 0 = 1 := by decide
    have hA1 : next4kA 1 (by decide) 1 = 0 := by decide
    have hB1 : next4kB 1 (by decide) 1 = 1 := by decide
    rw [hA0, hB0, hA1, hB1]
    ring

theorem IsStationary4k_neg : ¬ IsStationary4k 1 (by decide) (fun _ => (0 : ℝ)) := by
  rintro ⟨_, hsum, _⟩
  simp at hsum

theorem drift4k_pos :
    drift4k (k := 1) (fun i : Fin 2 => if i.val = 0 then (1 : ℝ) else 0) = -Real.log 2 := by
  unfold drift4k
  rw [Fin.sum_univ_two]
  have hd0 : digit4k (k := 1) (0 : Fin 2) = 1 := by decide
  simp [hd0]

theorem drift4k_neg :
    drift4k (k := 1) (fun i : Fin 2 => if i.val = 0 then (1 : ℝ) else 0) ≠ 0 := by
  rw [drift4k_pos]
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  linarith

theorem oddDigitNat_pos : oddDigitNat 3 2 = 5 := by decide
theorem oddDigitNat_neg : oddDigitNat 3 2 ≠ 2 := by decide

theorem hStepNat_pos : hStepNat 3 1 = 2 := by decide
theorem hStepNat_neg : hStepNat 3 1 ≠ 1 := by decide

theorem qStepNat_pos : qStepNat 3 1 = 1 := by decide
theorem qStepNat_neg : qStepNat 3 1 ≠ 0 := by decide

theorem oddDigit2M_pos : oddDigit2M 3 ⟨2, by decide⟩ = 5 := by decide
theorem oddDigit2M_neg : oddDigit2M 3 ⟨2, by decide⟩ ≠ 2 := by decide

theorem hStep2M_pos : (hStep2M 3 (by decide) ⟨1, by decide⟩).val = 2 := by decide
theorem hStep2M_neg : (hStep2M 3 (by decide) ⟨1, by decide⟩).val ≠ 1 := by decide

theorem qStep2M_pos : (qStep2M 3 (by decide) ⟨1, by decide⟩).val = 1 := by decide
theorem qStep2M_neg : (qStep2M 3 (by decide) ⟨1, by decide⟩).val ≠ 0 := by decide

theorem P2MOp_pos : P2MOp 1 (by decide) (fun _ => (1 : ℝ)) ⟨0, by decide⟩ = 1 := by
  unfold P2MOp
  have hterm : ∀ v : ℕ, (2 : ℝ) ^ (-(v + 1 : ℤ)) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ v := by
    intro v
    rw [show (-(v + 1 : ℤ)) = -((v + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      pow_succ', mul_inv, one_div, inv_pow]
  simp_rw [mul_one, hterm]
  rw [tsum_mul_left, tsum_geometric_two]
  norm_num

theorem P2MOp_neg : P2MOp 1 (by decide) (fun _ => (1 : ℝ)) ⟨0, by decide⟩ ≠ 0 := by
  rw [P2MOp_pos]
  norm_num

theorem IsStationary2M_pos : IsStationary2M 1 (by decide) (fun _ => (1 : ℝ)) := by
  refine ⟨fun _ => by norm_num, by simp, fun g => ?_⟩
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  have htsum : ∑' v : ℕ, (2 : ℝ) ^ (-(v + 1 : ℤ)) = 1 := by
    simpa [P2MOp] using P2MOp_pos
  unfold P2MOp
  have hsub : ∀ v : ℕ, (hStep2M 1 (by decide))^[v] (qStep2M 1 (by decide) 0) = 0 :=
    fun _ => Subsingleton.elim _ _
  simp_rw [hsub]
  rw [tsum_mul_right, htsum]
  ring

theorem IsStationary2M_neg : ¬ IsStationary2M 1 (by decide) (fun _ => (0 : ℝ)) := by
  rintro ⟨_, hsum, _⟩
  simp at hsum

theorem drift2M_pos : drift2M 1 (fun _ => (1 : ℝ)) = -2 * Real.log 2 := by
  unfold drift2M
  rw [Fin.sum_univ_one]
  have hd : oddDigit2M 1 0 = 1 := by decide
  rw [hd]
  simp

theorem drift2M_neg : drift2M 1 (fun _ => (1 : ℝ)) ≠ 0 := by
  rw [drift2M_pos]
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  linarith

theorem HasStationaryDriftIn_pos : HasStationaryDriftIn 2 (· < 0) := by
  unfold HasStationaryDriftIn
  simp only [show ¬ 4 ∣ 2 by decide, ite_false]
  refine ⟨by decide, fun _ => 1, IsStationary2M_pos, ?_⟩
  rw [drift2M_pos]
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  linarith

theorem HasStationaryDriftIn_neg : ¬ HasStationaryDriftIn 2 (· > 0) := by
  unfold HasStationaryDriftIn
  simp only [show ¬ 4 ∣ 2 by decide, ite_false]
  rintro ⟨_, π, ⟨_, hsum, _⟩, hpos⟩
  have hpi : π = fun _ => 1 := by
    funext i
    have hlt : i.val < 1 := i.isLt
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    rw [hi]
    simpa [Fin.sum_univ_one] using hsum
  rw [hpi, drift2M_pos] at hpos
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  linarith

theorem AllStationaryDriftsSatisfy_pos : AllStationaryDriftsSatisfy 2 (· < 0) := by
  unfold AllStationaryDriftsSatisfy
  simp only [show ¬ 4 ∣ 2 by decide, ite_false]
  intro _ π ⟨_, hsum, _⟩
  have hpi : π = fun _ => 1 := by
    funext i
    have hlt : i.val < 1 := i.isLt
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    rw [hi]
    simpa [Fin.sum_univ_one] using hsum
  rw [hpi, drift2M_pos]
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  linarith

theorem AllStationaryDriftsSatisfy_neg : ¬ AllStationaryDriftsSatisfy 2 (· > 0) := by
  unfold AllStationaryDriftsSatisfy
  simp only [show ¬ 4 ∣ 2 by decide, ite_false]
  intro h
  have hpos := h (by decide) (fun _ => 1) IsStationary2M_pos
  rw [drift2M_pos] at hpos
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-! ## Group D: Base-10 Odd Cycles -/

theorem finNext_pos : (finNext (by decide : 0 < 2) ⟨1, by decide⟩).val = 0 := by decide
theorem finNext_neg : (finNext (by decide : 0 < 2) ⟨1, by decide⟩).val ≠ 1 := by decide

theorem OddCycle_pos : Nonempty (OddCycle 1) := ⟨cycleOne⟩
theorem OddCycle_neg : ¬ Nonempty (OddCycle 0) := by
  rintro ⟨C⟩
  exact Nat.lt_irrefl 0 C.hm

theorem totalHalvings_pos : OddCycle.totalHalvings cycleFive = 4 := by decide
theorem totalHalvings_neg : OddCycle.totalHalvings cycleFive ≠ 2 := by decide

theorem countDigit_pos : OddCycle.countDigit cycleFive 5 = 1 := by decide
theorem countDigit_neg : OddCycle.countDigit cycleFive 5 ≠ 0 := by decide

theorem n1_pos : OddCycle.n1 cycleOne = 1 := by decide
theorem n1_neg : OddCycle.n1 cycleFive ≠ 1 := by decide

theorem n3_pos : OddCycle.n3 cycleFive = 1 := by decide
theorem n3_neg : OddCycle.n3 cycleOne ≠ 1 := by decide

theorem n5_pos : OddCycle.n5 cycleFive = 1 := by decide
theorem n5_neg : OddCycle.n5 cycleOne ≠ 1 := by decide

theorem n7_pos : OddCycle.n7 cycleFive = 0 := by decide
theorem n7_neg : OddCycle.n7 cycleFive ≠ 1 := by decide

theorem n9_pos : OddCycle.n9 cycleFive = 0 := by decide
theorem n9_neg : OddCycle.n9 cycleFive ≠ 1 := by decide

theorem aExp_pos : OddCycle.aExp cycleFive = 1 := by decide
theorem aExp_neg : OddCycle.aExp cycleOne ≠ 1 := by decide

theorem bExp_pos : OddCycle.bExp cycleFive = 1 := by decide
theorem bExp_neg : OddCycle.bExp cycleOne ≠ 1 := by decide

theorem cExp_pos : OddCycle.cExp cycleFive = 0 := by decide
theorem cExp_neg : OddCycle.cExp cycleFive ≠ 1 := by decide

theorem countTrans_pos : OddCycle.countTrans cycleFive 5 3 = 1 := by decide
theorem countTrans_pos_wrap : OddCycle.countTrans cycleFive 3 5 = 1 := by decide
theorem countTrans_neg : OddCycle.countTrans cycleFive 5 1 ≠ 1 := by decide

/-! ## Group E: Weighted Inverse-Tree Charging -/

theorem digitVal_pos : digitVal ⟨2, by decide⟩ = 5 := by decide
theorem digitVal_neg : digitVal ⟨2, by decide⟩ ≠ 3 := by decide

theorem predCondBool_pos : predCondBool ⟨0, by decide⟩ 2 = true := by decide
theorem predCondBool_neg : predCondBool ⟨0, by decide⟩ 1 ≠ true := by decide

theorem TypeId_pos : Nonempty (TypeId 1575) := ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩
theorem TypeId_neg : ¬ Nonempty (TypeId 0) := by
  rintro ⟨⟨i, r⟩⟩
  have hlt := r.isLt
  simp [Nat.zero_div] at hlt

theorem movesOf_pos :
    (⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ : Fin 5 × Fin 1) ∈ movesOf 5 1 ⟨1, by decide⟩ := by
  decide

theorem movesOf_neg :
    (⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ : Fin 5 × Fin 1) ∉ movesOf 5 1 ⟨0, by decide⟩ := by
  decide

theorem childType_pos :
    (childType 1575 1 (dvd_refl 1575) (by decide) ⟨1, by decide⟩
      (⟨0, by decide⟩, ⟨0, by decide⟩)).2.val = 1 := by
  decide

theorem childType_neg :
    (childType 1575 1 (dvd_refl 1575) (by decide) ⟨1, by decide⟩
      (⟨0, by decide⟩, ⟨0, by decide⟩)).2.val ≠ 0 := by
  decide

/-! ## Group F: Mod-30 Automaton and 2-Adic Cantor Closure -/

theorem InABC_pos : InABC 17 := by unfold InABC; decide
theorem InABC_neg : ¬ InABC 19 := by unfold InABC; decide

theorem AllowedMod30_pos : AllowedMod30 4 := by unfold AllowedMod30 InABC; decide
theorem AllowedMod30_neg : ¬ AllowedMod30 19 := by unfold AllowedMod30 InABC; decide

theorem Survives_pos : Survives 1 1 0 := by
  intro j hj
  unfold AllowedMod30 InABC
  interval_cases j <;> decide

theorem Survives_neg : ¬ Survives 19 0 0 := by
  intro h
  have h0 := h 0 le_rfl
  unfold AllowedMod30 InABC at h0
  revert h0
  decide

theorem ExitsAt19Or23_pos : ExitsAt19Or23 15 := by
  refine ⟨by unfold InABC; decide, 2, by decide, fun i hi => ?_, by decide⟩
  unfold AllowedMod30 InABC
  interval_cases i <;> decide

theorem ExitsAt19Or23_neg : ¬ ExitsAt19Or23 1 := by
  rintro ⟨_, j, _, _, hj⟩
  rw [T_one_fixed j] at hj
  revert hj
  decide

theorem B1Padic_pos : (1 : ℤ_[2]) ∈ B1Padic :=
  ⟨1, ⟨by decide, ⟨0, rfl⟩⟩, by simp⟩

theorem B1Padic_neg : (0 : ℤ_[2]) ∉ B1Padic := by
  rintro ⟨n, ⟨hodd, _⟩, hn⟩
  have hn0 : n = 0 := Nat.cast_eq_zero.mp hn
  omega

theorem KrPadic_pos : (0 : ℤ_[2]) ∈ KrPadic 1 :=
  ⟨0, ⟨by decide, ⟨0, rfl⟩⟩, by simp⟩

theorem KrPadic_neg : (0 : ℤ_[2]) ∉ KrPadic 2 := by
  rintro ⟨k, ⟨hodd, _⟩, _⟩
  omega

theorem KCal_pos : (0 : ℤ_[2]) ∈ KCal 1 := by
  intro h j _
  have happr : (0 : ℤ_[2]).appr h = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h1 := PadicInt.appr_spec h (0 : ℤ_[2])
    rw [zero_sub, Ideal.neg_mem_iff, Ideal.mem_span_singleton] at h1
    have hz : (((2 : ℕ) : ℤ) ^ h) ∣ ((0 : ℤ_[2]).appr h : ℤ) := by
      rw [← PadicInt.pow_p_dvd_int_iff (p := 2) h]
      simpa using h1
    have hdvd : 2 ^ h ∣ (0 : ℤ_[2]).appr h := by exact_mod_cast hz
    exact Nat.eq_zero_of_dvd_of_lt hdvd (PadicInt.appr_lt 0 h)
  rw [happr, Nat.mul_zero, Nat.zero_add, T_one_fixed j]
  unfold AllowedMod30 InABC
  decide

theorem KCal_neg : (0 : ℤ_[2]) ∉ KCal 19 := by
  intro h
  have h0 := h 0 0 le_rfl
  simp only [Function.iterate_zero_apply, AllowedMod30, InABC] at h0
  omega

theorem affine30_pos : affine30 1 0 = 1 := by
  unfold affine30
  simp

theorem affine30_neg : affine30 1 0 ≠ 0 := by
  unfold affine30
  simp

theorem prependBits_pos : prependBits [true] (fun _ => false) 0 = true := rfl
theorem prependBits_neg : prependBits [true] (fun _ => false) 0 ≠ false := by decide

theorem SigmaBits_pos : (fun _ => false) ∈ SigmaBits :=
  ⟨id, rfl, fun _ => Or.inl ⟨rfl, rfl⟩⟩

theorem SigmaBits_neg : (fun _ => true) ∉ SigmaBits := by
  rintro ⟨pos, _, h⟩
  rcases h 0 with ⟨_, hf⟩ | ⟨_, _, hf, _⟩ <;> cases hf

theorem Sigma15Bits_pos : (fun _ => false) ∈ Sigma15Bits := by
  left
  refine ⟨fun _ => false, SigmaBits_pos, funext fun j => ?_⟩
  unfold prependBits
  split_ifs with h
  · simp only [List.length_cons, List.length_nil] at h
    interval_cases j <;> rfl
  · rfl

theorem Sigma15Bits_neg : (fun _ => true) ∉ Sigma15Bits := by
  rintro (⟨x, _, hx⟩ | ⟨x, _, hx⟩) <;>
  · have h0 := congr_fun hx 0
    simp [prependBits] at h0

theorem itin_pos : itin 1 0 0 = false := by
  unfold itin
  have happr : (0 : ℤ_[2]).appr 1 = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h1 := PadicInt.appr_spec 1 (0 : ℤ_[2])
    rw [zero_sub, Ideal.neg_mem_iff, Ideal.mem_span_singleton] at h1
    have hz : (((2 : ℕ) : ℤ) ^ 1) ∣ ((0 : ℤ_[2]).appr 1 : ℤ) := by
      rw [← PadicInt.pow_p_dvd_int_iff (p := 2) 1]
      simpa using h1
    have hdvd : 2 ^ 1 ∣ (0 : ℤ_[2]).appr 1 := by exact_mod_cast hz
    exact Nat.eq_zero_of_dvd_of_lt hdvd (PadicInt.appr_lt 0 1)
  rw [happr]
  decide

theorem itin_neg : itin 1 0 0 ≠ true := by
  rw [itin_pos]
  decide

theorem boxCoverNum_singleton_one (ε : ℝ) : boxCoverNum ({0} : Set ℝ) ε = 1 := by
  unfold boxCoverNum
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ⟨{({0} : Set ℝ)}, by simp, by simp, ?_⟩
    intro U hU
    simp only [Finset.mem_singleton] at hU
    subst hU
    simp
  · refine le_csInf ⟨1, {({0} : Set ℝ)}, by simp, by simp, fun U hU => by
        simp only [Finset.mem_singleton] at hU; subst hU; simp⟩ ?_
    rintro N ⟨F, rfl, hcov, _⟩
    have h0 : (0 : ℝ) ∈ ⋃ U ∈ F, U := hcov rfl
    simp only [Set.mem_iUnion] at h0
    rcases h0 with ⟨U, hUF, _⟩
    exact Finset.card_pos.mpr ⟨U, hUF⟩

theorem boxCoverNum_pos : boxCoverNum (∅ : Set ℝ) 1 = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl ⟨∅, rfl, by simp, by simp⟩)

theorem boxCoverNum_neg : boxCoverNum ({0} : Set ℝ) 1 ≠ 0 := by
  rw [boxCoverNum_singleton_one]
  decide

theorem HasBoxDim_pos : HasBoxDim ({0} : Set ℝ) 0 := by
  unfold HasBoxDim
  simp [boxCoverNum_singleton_one, tendsto_const_nhds]

theorem HasBoxDim_neg : ¬ HasBoxDim ({0} : Set ℝ) 1 := by
  intro h
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique HasBoxDim_pos h
  norm_num at h01

/-! ## Group G: Suffix Classes and Reversed Base-`b` Expansions -/

theorem liveMod30_pos : 17 ∈ liveMod30 := by decide
theorem liveMod30_neg : 19 ∉ liveMod30 := by decide

theorem suffixH_pos : suffixH 8 = 2 := by
  unfold suffixH
  rw [show (8 : ℕ) = 2 ^ 3 by decide, Nat.Prime.factorization_pow Nat.prime_two]
  simp

theorem suffixH_neg : suffixH 8 ≠ 3 := by
  rw [suffixH_pos]
  decide

theorem suffixM_pos : suffixM 1 = 30 := by
  unfold suffixM suffixH
  simp

theorem suffixM_neg : suffixM 1 ≠ 60 := by
  rw [suffixM_pos]
  decide

theorem suffixP_pos : suffixP 15 = 15 := by
  unfold suffixP suffixM suffixH
  have hnd : ¬ 2 ∣ 15 := by decide
  rw [Nat.factorization_eq_zero_of_not_dvd hnd]
  decide

theorem suffixP_neg : suffixP 15 ≠ 1 := by
  rw [suffixP_pos]
  decide

theorem baseDigit_pos : baseDigit 10 1 47 = 4 := by decide
theorem baseDigit_neg : baseDigit 10 1 47 ≠ 7 := by decide

theorem revExp_digit_eq {b n : ℕ} (hnb : n < b) : revExp b n = (n : ℝ) / (b : ℝ) := by
  unfold revExp
  rw [tsum_eq_single 0]
  · simp [baseDigit, Nat.mod_eq_of_lt hnb]
  · intro j hj
    have hlt : n < b ^ j := by
      calc n < b := hnb
        _ = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    simp [baseDigit, Nat.div_eq_of_lt hlt]

theorem revExp_pos : revExp 10 0 = 0 := by
  unfold revExp baseDigit
  simp

theorem revExp_neg : revExp 10 1 ≠ 0 := by
  rw [revExp_digit_eq (by decide : 1 < 10)]
  norm_num

theorem suffixClosure1_pos : (1 : ℝ) / 10 ∈ suffixClosure1 10 :=
  subset_closure ⟨1, ⟨Nat.one_pos, ⟨0, rfl⟩⟩, by simpa using revExp_digit_eq (by decide : 1 < 10)⟩

theorem suffixClosure1_neg : (-1 : ℝ) ∉ suffixClosure1 10 := by
  intro hmem
  have hsub : suffixClosure1 10 ⊆ Set.Ici (0 : ℝ) := by
    refine closure_minimal ?_ isClosed_Ici
    rintro _ ⟨n, _, rfl⟩
    unfold revExp
    exact tsum_nonneg fun j => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have h0 : (0 : ℝ) ≤ -1 := hsub hmem
  linarith

theorem suffixClosure5_pos : (5 : ℝ) / 10 ∈ suffixClosure5 10 :=
  subset_closure ⟨5, ⟨by decide, ⟨0, rfl⟩⟩, by simpa using revExp_digit_eq (by decide : 5 < 10)⟩

theorem suffixClosure5_neg : (-1 : ℝ) ∉ suffixClosure5 10 := by
  intro hmem
  have hsub : suffixClosure5 10 ⊆ Set.Ici (0 : ℝ) := by
    refine closure_minimal ?_ isClosed_Ici
    rintro _ ⟨n, _, rfl⟩
    unfold revExp
    exact tsum_nonneg fun j => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have h0 : (0 : ℝ) ≤ -1 := hsub hmem
  linarith

theorem boxCoverNumber_singleton_one (δ : ℝ) : boxCoverNumber ({0} : Set ℝ) δ = 1 := by
  unfold boxCoverNumber
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ⟨{({0} : Set ℝ)}, by simp, ?_, by simp⟩
    intro U hU
    simp only [Finset.mem_singleton] at hU
    subst hU
    simp
  · refine le_csInf ⟨1, {({0} : Set ℝ)}, by simp, fun U hU => by
        simp only [Finset.mem_singleton] at hU; subst hU; simp, by simp⟩ ?_
    rintro m ⟨F, rfl, _, hcov⟩
    have h0 : (0 : ℝ) ∈ ⋃ U ∈ F, U := hcov rfl
    simp only [Set.mem_iUnion] at h0
    rcases h0 with ⟨U, hUF, _⟩
    exact Finset.card_pos.mpr ⟨U, hUF⟩

theorem boxCoverNumber_pos : boxCoverNumber (∅ : Set ℝ) 1 = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl ⟨∅, rfl, by simp, by simp⟩)

theorem boxCoverNumber_neg : boxCoverNumber ({0} : Set ℝ) 1 ≠ 0 := by
  rw [boxCoverNumber_singleton_one]
  decide

theorem lowerBoxDim_pos : lowerBoxDim ({0} : Set ℝ) = 0 := by
  unfold lowerBoxDim
  have ht : Filter.Tendsto
      (fun δ : ℝ => Real.log (boxCoverNumber ({0} : Set ℝ) δ : ℝ) / Real.log (1 / δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simp [boxCoverNumber_singleton_one, tendsto_const_nhds]
  exact ht.liminf_eq

theorem lowerBoxDim_neg : lowerBoxDim ({0} : Set ℝ) ≠ 1 := by
  rw [lowerBoxDim_pos]
  norm_num

theorem upperBoxDim_pos : upperBoxDim ({0} : Set ℝ) = 0 := by
  unfold upperBoxDim
  have ht : Filter.Tendsto
      (fun δ : ℝ => Real.log (boxCoverNumber ({0} : Set ℝ) δ : ℝ) / Real.log (1 / δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simp [boxCoverNumber_singleton_one, tendsto_const_nhds]
  exact ht.limsup_eq

theorem upperBoxDim_neg : upperBoxDim ({0} : Set ℝ) ≠ 1 := by
  rw [upperBoxDim_pos]
  norm_num

/-! ## Group H: Odd-Base Cylinders and Absorption Survey -/

theorem ZSet_pos : 3 ∈ ZSet 3 := ⟨by decide, 0, dvd_refl 3⟩

theorem ZSet_neg : 1 ∉ ZSet 3 := by
  rintro ⟨_, j, hj⟩
  rcases fb3_one_orbit j with h | h <;> rw [h] at hj <;> revert hj <;> decide

theorem RSet_pos : 3 ∈ RSet 3 := ⟨by decide, 1, by decide⟩

theorem RSet_neg : 5 ∉ RSet 3 := by
  rintro ⟨_, j, hj⟩
  have hge := (fb3_five_runaway j).2.2
  omega

theorem DivSet_pos : 5 ∈ DivSet 3 := by
  refine ⟨by decide, Filter.tendsto_atTop_atTop.mpr fun B => ⟨B, fun i hi => ?_⟩⟩
  have hge := (fb3_five_runaway i).2.2
  omega

theorem DivSet_neg : 1 ∉ DivSet 3 := by
  rintro ⟨_, ht⟩
  rcases (Filter.tendsto_atTop_atTop.mp ht 3) with ⟨N, hN⟩
  have h := hN N le_rfl
  rcases fb3_one_orbit N with h1 | h2 <;> omega

theorem CylSubset_pos : CylSubset 3 ⟨1, 3, 2⟩ ⟨1, 1, 1⟩ := by unfold CylSubset; decide
theorem CylSubset_neg : ¬ CylSubset 3 ⟨1, 1, 1⟩ ⟨1, 3, 2⟩ := by unfold CylSubset; decide

theorem cylStep_pos : cylStep 3 ⟨2, 0, 1⟩ = ⟨1, 0, 0⟩ := by
  unfold cylStep
  simp

theorem cylStep_neg : cylStep 3 ⟨2, 0, 1⟩ ≠ ⟨2, 0, 1⟩ := by
  rw [cylStep_pos]
  intro h
  cases h

theorem cylStep_3_1_1 : cylStep 3 ⟨1, 1, 1⟩ = ⟨2, 0, 1⟩ := by
  unfold cylStep
  have hv : padicValNat 2 1 = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hlt : ¬ 1 ≤ padicValNat 2 1 := fun h =>
      (by decide : ¬ 2 ^ 1 ∣ 1) ((padicValNat_dvd_iff_le (by decide)).mpr h)
    omega
  simp [hv]

theorem cylStep_3_2_orbit : ∀ k : ℕ,
    ((cylStep 3)^[k] ⟨2, 1, 1⟩).x = 2 ∧
    ((cylStep 3)^[k] ⟨2, 1, 1⟩).c % 2 = 1 ∧
    1 ≤ ((cylStep 3)^[k] ⟨2, 1, 1⟩).j := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨hx, hc, hj⟩
    rw [Function.iterate_succ_apply']
    generalize ((cylStep 3)^[k] ⟨2, 1, 1⟩) = C at hx hc hj ⊢
    have hne : C.c % 2 ≠ 0 := by omega
    have hv : padicValNat 2 2 = 1 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hge : 1 ≤ padicValNat 2 2 := (padicValNat_dvd_iff_le (by decide)).mp (by decide)
      have hlt : ¬ 2 ≤ padicValNat 2 2 := fun h =>
        (by decide : ¬ 2 ^ 2 ∣ 2) ((padicValNat_dvd_iff_le (by decide)).mpr h)
      omega
    have hstep : cylStep 3 C = ⟨(2 * 2 + 1) % 3, (2 * C.c + 1) % 2 ^ (C.j + 1), C.j + 1⟩ := by
      unfold cylStep
      simp only [hne, ite_false, hx, hv]
    rw [hstep]
    refine ⟨rfl, ?_, Nat.succ_pos _⟩
    dsimp only
    have hdvd : 2 ∣ 2 ^ (C.j + 1) := dvd_pow_self 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ hdvd]
    omega

theorem IsTrapStretch_pos : IsTrapStretch 5 2 := by
  refine ⟨1, le_rfl, fun i hi => ?_, ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0
    decide
  · simp only [Function.iterate_one]
    unfold cylStep
    simp

theorem IsTrapStretch_neg : ¬ IsTrapStretch 3 2 := by
  rintro ⟨s, _, _, hs⟩
  have hx := (cylStep_3_2_orbit s).1
  omega

theorem IsZeroStretch_pos : IsZeroStretch 3 1 1 := by
  refine ⟨by decide, by decide, 2, by decide, fun i hi => ?_, ?_⟩
  · interval_cases i
    · decide
    · simp only [Function.iterate_one, cylStep_3_1_1]; decide
  · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_one, cylStep_3_1_1, cylStep_pos]

theorem IsZeroStretch_neg : ¬ IsZeroStretch 3 1 2 := by
  rintro ⟨_, _, s, hs1, hstay, hs⟩
  by_cases h1 : s = 1
  · subst h1
    simp only [Function.iterate_one, cylStep_3_1_1] at hs
    cases hs
  · by_cases h2 : s = 2
    · subst h2
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
        Function.iterate_one, cylStep_3_1_1, cylStep_pos] at hs
      cases hs
    · have hlt : 2 < s := by omega
      have h2j := (hstay 2 hlt).2.2
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
        Function.iterate_one, cylStep_3_1_1, cylStep_pos] at h2j
      simp at h2j

theorem IsCertifiedEscape_pos : IsCertifiedEscape 3 2 := by
  refine ⟨0, 1, ⟨2, 1, 1⟩, le_rfl, fun i hi => ?_, by unfold CylSubset; decide, fun i hi => ?_, ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0
    decide
  · interval_cases i
    · decide
    · have ⟨hx, _, hj⟩ := cylStep_3_2_orbit 1
      simp only [Function.iterate_one] at hx hj ⊢
      omega
  · simp only [Function.iterate_one]
    have h := cylStep_3_2_orbit 1
    simp only [Function.iterate_one] at h
    unfold CylSubset
    refine ⟨?_, h.2.2, ?_⟩
    · rw [h.1]
    · simpa using h.2.1

theorem IsCertifiedEscape_neg : ¬ IsCertifiedEscape 3 0 := by
  rintro ⟨s, _, _, _, hstay, _, _, _⟩
  have h0 := (hstay 0 (Nat.zero_le s)).1
  simp at h0

theorem oddStretchOutcome_pos : oddStretchOutcome 5 2 = .trap := by
  unfold oddStretchOutcome
  simp only [IsTrapStretch_pos, ite_true]

theorem oddStretchOutcome_neg : oddStretchOutcome 5 2 ≠ .escape := by
  rw [oddStretchOutcome_pos]
  intro h
  cases h

theorem oddStretchOutcome_3_2 : oddStretchOutcome 3 2 = .escape := by
  unfold oddStretchOutcome
  simp only [IsTrapStretch_neg, IsCertifiedEscape_pos, ite_false, ite_true]

theorem oddTrapProb_bounds (b : ℕ) : ∀ m x : ℕ, 0 ≤ oddTrapProb b m x ∧ oddTrapProb b m x ≤ 1 := by
  intro m
  induction m with
  | zero => intro x; simp [oddTrapProb]
  | succ m ih =>
    intro x
    unfold oddTrapProb
    have h1 := ih ((x * ((b + 1) / 2)) % b)
    cases h : oddStretchOutcome b x with
    | trap => constructor <;> linarith
    | escape => constructor <;> linarith
    | toState y => have h2 := ih y; constructor <;> linarith
    | unresolved => constructor <;> linarith

theorem oddRunProb_bounds (b : ℕ) : ∀ m x : ℕ, 0 ≤ oddRunProb b m x ∧ oddRunProb b m x ≤ 1 := by
  intro m
  induction m with
  | zero => intro x; simp [oddRunProb]
  | succ m ih =>
    intro x
    unfold oddRunProb
    have h1 := ih ((x * ((b + 1) / 2)) % b)
    cases h : oddStretchOutcome b x with
    | trap => constructor <;> linarith
    | escape => constructor <;> linarith
    | toState y => have h2 := ih y; constructor <;> linarith
    | unresolved => constructor <;> linarith

theorem oddTrapProb_pos : oddTrapProb 5 1 2 = (1 / 2 : ℝ) := by
  unfold oddTrapProb
  simp [oddStretchOutcome_pos, oddTrapProb]

theorem oddTrapProb_neg : oddTrapProb 5 1 2 ≠ 0 := by
  rw [oddTrapProb_pos]
  norm_num

theorem oddRunProb_pos : oddRunProb 3 1 2 = (1 / 2 : ℝ) := by
  unfold oddRunProb
  simp [oddStretchOutcome_3_2, oddRunProb]

theorem oddRunProb_neg : oddRunProb 3 1 2 ≠ 0 := by
  rw [oddRunProb_pos]
  norm_num

theorem oddTrapStateMass_pos : (1 / 2 : ℝ) ≤ oddTrapStateMass 5 2 := by
  unfold oddTrapStateMass
  have hbdd : BddAbove (Set.range (fun m => oddTrapProb 5 m 2)) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact (oddTrapProb_bounds 5 m 2).2⟩
  calc (1 / 2 : ℝ) = oddTrapProb 5 1 2 := oddTrapProb_pos.symm
    _ ≤ ⨆ m, oddTrapProb 5 m 2 := le_ciSup hbdd 1

theorem oddTrapStateMass_neg : oddTrapStateMass 5 2 ≠ 0 := by
  have h := oddTrapStateMass_pos
  linarith

theorem oddRunStateMass_pos : (1 / 2 : ℝ) ≤ oddRunStateMass 3 2 := by
  unfold oddRunStateMass
  have hbdd : BddAbove (Set.range (fun m => oddRunProb 3 m 2)) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact (oddRunProb_bounds 3 m 2).2⟩
  calc (1 / 2 : ℝ) = oddRunProb 3 1 2 := oddRunProb_pos.symm
    _ ≤ ⨆ m, oddRunProb 3 m 2 := le_ciSup hbdd 1

theorem oddRunStateMass_neg : oddRunStateMass 3 2 ≠ 0 := by
  have h := oddRunStateMass_pos
  linarith

theorem oddTrapMass_pos : (3 / 10 : ℝ) ≤ oddTrapMass 5 := by
  unfold oddTrapMass
  have hnn : ∀ x ∈ Finset.Ico 1 5, 0 ≤ oddTrapStateMass 5 x := fun x _ => by
    unfold oddTrapStateMass
    have hbdd : BddAbove (Set.range (fun m => oddTrapProb 5 m x)) :=
      ⟨1, by rintro _ ⟨m, rfl⟩; exact (oddTrapProb_bounds 5 m x).2⟩
    exact (oddTrapProb_bounds 5 0 x).1.trans (le_ciSup hbdd 0)
  have hle : oddTrapStateMass 5 2 ≤ ∑ x ∈ Finset.Ico 1 5, oddTrapStateMass 5 x :=
    Finset.single_le_sum hnn (by decide : 2 ∈ Finset.Ico 1 5)
  have h2 := oddTrapStateMass_pos
  norm_num
  linarith

theorem oddTrapMass_neg : oddTrapMass 5 ≠ 0 := by
  have h := oddTrapMass_pos
  linarith

theorem oddRunMass_pos : (1 / 6 : ℝ) ≤ oddRunMass 3 := by
  unfold oddRunMass
  have hnn : ∀ x ∈ Finset.Ico 1 3, 0 ≤ oddRunStateMass 3 x := fun x _ => by
    unfold oddRunStateMass
    have hbdd : BddAbove (Set.range (fun m => oddRunProb 3 m x)) :=
      ⟨1, by rintro _ ⟨m, rfl⟩; exact (oddRunProb_bounds 3 m x).2⟩
    exact (oddRunProb_bounds 3 0 x).1.trans (le_ciSup hbdd 0)
  have hle : oddRunStateMass 3 2 ≤ ∑ x ∈ Finset.Ico 1 3, oddRunStateMass 3 x :=
    Finset.single_le_sum hnn (by decide : 2 ∈ Finset.Ico 1 3)
  have h2 := oddRunStateMass_pos
  norm_num
  linarith

theorem oddRunMass_neg : oddRunMass 3 ≠ 0 := by
  have h := oddRunMass_pos
  linarith

theorem allOddBases1999_pos : 3 ∈ allOddBases1999 :=
  Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide⟩

theorem allOddBases1999_neg : 2 ∉ allOddBases1999 := by
  intro h
  have hge := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
  omega

/-! ## Hypothesis-Satisfiability Witnesses and Binder-Inhabitation Checks -/

theorem cor_basin_separation_tendsto_zero_unconditional_nonvacuous :
    ∃ (ε : ℝ) (_ : 0 < ε), True := ⟨1, zero_lt_one, trivial⟩

theorem cor_basin_separation_unconditional_nonvacuous :
    ∃ (X : ℕ) (_ : 3 ≤ X), True := ⟨3, le_rfl, trivial⟩

theorem cor_drift_growth_nonvacuous :
    ∃ (b : ℕ) (_ : 2 ≤ b) (_ : b % 2 = 0), True := ⟨2, le_rfl, rfl, trivial⟩

theorem cycle_m1_unique_nonvacuous :
    ∃ (C : OddCycle 1), True := ⟨cycleOne, trivial⟩

theorem cycle_m2_classification_nonvacuous :
    ∃ (C : OddCycle 2), True := ⟨cycleFive, trivial⟩

theorem cycle_m3_unique_nonvacuous :
    ∃ (C : OddCycle 3) (i : Fin 3), True := ⟨cycleOne3, 0, trivial⟩

theorem cycle_n5_eq_n3_add_n7_nonvacuous :
    ∃ (m : ℕ) (C : OddCycle m), True := ⟨1, cycleOne, trivial⟩

theorem digitValDvd1575_nonvacuous :
    ∃ (i : Fin 5), True := ⟨0, trivial⟩

theorem digitValPos_nonvacuous :
    ∃ (i : Fin 5), True := ⟨0, trivial⟩

theorem lem_base17_runaway_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_ : n % 2 = 1) (_ : n % 17 = 16), True :=
  ⟨33, by decide, by decide, by decide, trivial⟩

theorem lem_halving_budget_nonvacuous :
    ∃ (m : ℕ) (C : OddCycle m), True := ⟨1, cycleOne, trivial⟩

theorem lem_weighted_tree3_nonvacuous :
    ∃ (Q : ℕ) (Vmax : ℕ) (hQ1575 : 1575 ∣ Q) (hQpos : 0 < Q)
      (s : ℝ) (L : ℝ) (_ : 0 < s) (_ : 0 < L)
      (w : TypeId Q → ℝ) (_ : ∀ (t : TypeId Q), 0 ≤ w t)
      (_ : ∀ (t : TypeId Q) (R : Fin Q),
        R.val % (Q / digitVal t.1) = t.2.val →
        w t ≤ ∑ mv ∈ movesOf Q Vmax R,
          ((digitVal mv.1 : ℝ) / (2 : ℝ) ^ (mv.2.val + 1)) ^ s *
            w (childType Q Vmax hQ1575 hQpos R mv))
      (_ : ∀ (R : Fin Q),
        ∑ mv ∈ movesOf Q Vmax R, w (childType Q Vmax hQ1575 hQpos R mv) ≤ L)
      (o : ℕ) (X : ℕ) (_ : 0 < o) (_ : o % 2 = 1)
      (_ : Reaches f o 3) (_ : o ≤ X)
      (t : TypeId Q) (_ : o % (Q / digitVal t.1) = t.2.val), True :=
  ⟨1575, 1, dvd_refl 1575, by decide, 1, 1, zero_lt_one, zero_lt_one,
    fun _ => 0, fun _ => le_rfl,
    fun _ _ _ => by simp,
    fun _ => by simp,
    3, 3, by decide, by decide, ⟨0, rfl⟩, le_rfl,
    ⟨⟨0, by decide⟩, ⟨3, by decide⟩⟩, by decide, trivial⟩

theorem prop_base2_reaches_one_nonvacuous :
    ∃ (n : ℕ) (_ : 0 < n), True := ⟨1, Nat.one_pos, trivial⟩

theorem prop_base4_reaches_three_iff_nonvacuous :
    ∃ (y : ℕ), True := ⟨1, trivial⟩

theorem prop_base5_reaches_one_nonvacuous :
    ∃ (n : ℕ) (_ : 0 < n), True := ⟨1, Nat.one_pos, trivial⟩

theorem prop_near_zero_band_nonvacuous :
    ∃ (b : ℕ) (_ : 2 ≤ b) (_ : b % 2 = 0), True := ⟨4, by decide, rfl, trivial⟩

theorem prop_odd_runaway_nonvacuous :
    ∃ (b : ℕ) (_ : b % 2 = 1) (S : Set ℕ)
      (_ : ∀ d ∈ S, d % 2 = 0 ∧ 2 ≤ d)
      (_ : ∀ d ∈ S, (d * d + 1) % b ∈ S)
      (n : ℕ) (_ : n % 2 = 1) (_ : n % b ∈ S) (k : ℕ), True :=
  ⟨3, rfl, {2},
    fun d hd => by rw [Set.mem_singleton_iff.mp hd]; decide,
    fun d hd => by rw [Set.mem_singleton_iff.mp hd]; show (2 * 2 + 1) % 3 = 2; decide,
    5, rfl, by show 5 % 3 = 2; decide, 1, trivial⟩

theorem thm_basin1_density_zero_nonvacuous :
    ∃ (ε : ℝ) (_ : 0 < ε), True := ⟨1, zero_lt_one, trivial⟩

theorem thm_basin1_upper_explicit_nonvacuous :
    ∃ (X : ℕ) (_ : 1 ≤ X), True := ⟨1, le_rfl, trivial⟩

theorem thm_basin5_sharp_nonvacuous :
    ∃ (X : ℕ) (_ : 3 ≤ X), True := ⟨3, le_rfl, trivial⟩

theorem thm_basin5_sharp_gt_nonvacuous :
    ∃ (X : ℕ) (_ : 3 ≤ X), True := ⟨3, le_rfl, trivial⟩

theorem thm_basin5_tight_nonvacuous :
    ∃ (X : ℕ) (_ : 3 ≤ X), True := ⟨3, le_rfl, trivial⟩

theorem thm_cantor_upper_prefactor_nonvacuous :
    ∃ (a : ℝ) (_ : 0 < a) (_ : a < 1) (_ : a + 2 * a ^ 4 = 1) (X : ℝ) (_ : 31 ≤ X), True := by
  let p : ℝ → ℝ := fun x => x + 2 * x ^ 4
  have hcont : ContinuousOn p (Set.Icc (1 / 2 : ℝ) (3 / 4 : ℝ)) :=
    (continuous_id.add (continuous_const.mul (continuous_pow 4)) : Continuous p).continuousOn
  have hmem : (1 : ℝ) ∈ Set.Icc (p (1 / 2)) (p (3 / 4)) := by
    dsimp [p]; constructor <;> norm_num
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  exact ⟨a, by linarith [ha_mem.1], by linarith [ha_mem.2], ha_eq, 31, le_rfl, trivial⟩

theorem thm_even_bases_nonvacuous :
    ∃ (b : ℕ) (_ : 2 ≤ b) (_ : b % 2 = 0), True := ⟨2, le_rfl, rfl, trivial⟩

theorem thm_even_stopping_nonvacuous :
    ∃ (b : ℕ) (_ : 2 ≤ b) (_ : b % 2 = 0), True := ⟨2, le_rfl, rfl, trivial⟩

theorem thm_odd_densities_rootless_nonvacuous :
    ∃ (b : ℕ) (p : ℕ) (_ : 3 ≤ b) (_ : b % 2 = 1)
      (_ : Nat.Prime p) (_ : p % 4 = 3) (_ : p ∣ b), True :=
  ⟨3, 3, le_rfl, rfl, Nat.prime_three, rfl, dvd_refl 3, trivial⟩

theorem thm_odd_trapdoor_rootless_nonvacuous :
    ∃ (b : ℕ) (p : ℕ) (_ : b % 2 = 1)
      (_ : Nat.Prime p) (_ : p % 4 = 3) (_ : p ∣ b), True :=
  ⟨3, 3, rfl, Nat.prime_three, rfl, dvd_refl 3, trivial⟩

theorem thm_residue_law_nonvacuous :
    ∃ (n : ℕ) (_ : n % 2 = 1) (_ : Reaches f n 1), True :=
  ⟨1, rfl, ⟨0, rfl⟩, trivial⟩

theorem thm_suffix_class_nonvacuous :
    ∃ (a : ℕ) (m : ℕ) (_ : 1 ≤ m), True := ⟨1, 1, le_rfl, trivial⟩

theorem thm_terras_bound_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k) (ε : ℝ) (_ : 0 < ε), True :=
  ⟨1, le_rfl, 1, zero_lt_one, trivial⟩

theorem thm_terras_density_one_nonvacuous :
    ∃ (ε : ℝ) (_ : 0 < ε), True := ⟨1, zero_lt_one, trivial⟩

theorem cycle_m_le_8_classification_nonvacuous :
    ∃ (m : ℕ) (_ : OddCycle m) (_ : m ≤ 8), True :=
  ⟨2, cycleFive, by decide, trivial⟩

/-! ## Conditional Receipt for `thm_cycle_tail_64000` (`↔ ¬ NoCycleAbove10Pow15`) -/

theorem thm_cycle_tail_64000_cond :
    (∃ (m : ℕ) (C : OddCycle m) (_ : ∀ (i : Fin m), 10 ^ 15 ≤ C.x i)
      (_ : 64000 < OddCycle.totalHalvings C), True) ↔
      ¬ NoCycleAbove10Pow15 := by
  constructor
  · rintro ⟨m, C, hmin, _, _⟩ hno
    exact hno m C hmin
  · intro hno
    have hex : ∃ (m : ℕ) (C : OddCycle m), ∀ i : Fin m, 10 ^ 15 ≤ C.x i := by
      by_contra hall
      apply hno
      intro m C hmin
      exact hall ⟨m, C, hmin⟩
    rcases hex with ⟨m, C, hmin⟩
    let m' : ℕ := 64001 * m
    have hm' : 0 < m' := Nat.mul_pos (by decide) C.hm
    let idx : Fin m' → Fin m := fun j => ⟨j.val % m, Nat.mod_lt j.val C.hm⟩
    let C' : OddCycle m' := {
      hm := hm'
      x := fun j => C.x (idx j)
      k := fun j => C.k (idx j)
      x_pos := fun j => C.x_pos (idx j)
      x_odd := fun j => C.x_odd (idx j)
      k_pos := fun j => C.k_pos (idx j)
      step := fun j => by
        have hnxt : idx (finNext hm' j) = finNext C.hm (idx j) := by
          apply Fin.ext
          show ((j.val + 1) % (64001 * m)) % m = (j.val % m + 1) % m
          rw [Nat.mod_mod_of_dvd _ ⟨64001, Nat.mul_comm _ _⟩,
            Nat.add_mod j.val 1 m, Nat.add_mod (j.val % m) 1 m, Nat.mod_mod]
        rw [hnxt]
        exact C.step (idx j)
    }
    refine ⟨m', C', fun j => hmin (idx j), ?_, trivial⟩
    have hsum : m' ≤ OddCycle.totalHalvings C' := by
      unfold OddCycle.totalHalvings
      calc m' = ∑ _j : Fin m', (1 : ℕ) := by simp
        _ ≤ ∑ j : Fin m', C'.k j := Finset.sum_le_sum fun j _ => C'.k_pos j
    have hm1 : 1 ≤ m := C.hm
    omega

end OuroborosSanity
