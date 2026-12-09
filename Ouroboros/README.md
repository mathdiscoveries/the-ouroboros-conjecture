# Lean 4 Formalization of the Ouroboros Conjecture Papers

Machine-checked Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization covering:

- **100% of Paper 1** ([`hughes-ouroboros.tex`](../../docs/confirmed-strong-and-novel/last-digit-collatz/publication/paper/hughes-ouroboros.tex)) — **including a 100% pure-kernel proof of `thm:basin5` and `cor:separation` with zero external certificate scripts**, plus the Section 3 base-10 cycle-length algebra, minimum-element transfer, unconditional classification of all `m = 1, 2, 3` odd-member cycles, and the Section 7 Santi (2025) alternating-map shared-cycle comparison, and
- **The core all-bases classification, structural theorems, and Section 6 cycle-bound algebra of Paper 2** ([`hughes-last-digit-family.tex`](../../docs/confirmed-strong-and-novel/last-digit-collatz/publication/paper2/hughes-last-digit-family.tex)) — all-even-base Markov drift classification, near-zero band, drift growth, even-base coding and stopping-density certificates, odd-base zero-digit trapdoor / cylinders / runaway classes / exact densities, the `A ∪ B ∪ C` move classification & no-residue-size-bound theorem, and Section 6 (`lem:halving-budget`, `lem:cycle-tail`, the exact `K > 64,000 ⇒ m ≥ 20,190` tail bound, and the lattice-box reduction of `thm:cycle-bounds-10e15`).

All **2,031 explicitly listed public `Ouroboros.*` `theorem`/`lemma` declarations** queried by `Ouroboros/Verify.lean` across **125 library and audit files in `Ouroboros/`** (`Ouroboros/` holds **126 `.lean` files** total: those 125 plus `Ouroboros/Sanity.lean`, whose 244 `OuroborosSanity.*` calibration and non-vacuity declarations are tracked separately in `receipt.json` rather than queried in `Verify.lean`; adding root `Ouroboros.lean` gives 127 files in the proved library tree: including `Ouroboros/WeightedCharging.lean` proving `lem:weighted` & `thm:basin-sharp` Part 2, `Ouroboros/SuffixClass.lean` proving `thm:suffix-class`, `Ouroboros/EvenStopping.lean` proving `thm:even-stopping`, `Ouroboros/CantorClosure.lean` proving `thm:cantor`, `Ouroboros/SuffixDimension.lean` proving `cor:suffix-dimension`, `Ouroboros/OddSurvey.lean` + `OddSurveyCert*.lean` proving `thm:odd-survey`, `Ouroboros/BasinOneSharp.lean` + `BasinOneLowerCert*.lean` proving `thm:basin-sharp` Part 1a, `Ouroboros/BasinOneUpperSharp.lean` + `BasinOneUpperCert*.lean` proving `thm:basin-sharp` Part 1b, and `Ouroboros/BasinSharpAll.lean` bundling all parts of `thm:basin-sharp` into `Ouroboros.thm_basin_sharp`) compile with **zero `sorry`**, **zero custom axioms**, and **zero `native_decide`** — every proof depends only on Lean's standard kernel axioms `[propext, Classical.choice, Quot.sound]` (see [`axioms.out`](axioms.out) and [`receipt.json`](receipt.json)).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Build and Verification

From `lean/`:

```bash
lake exe cache get          # pull prebuilt Mathlib .oleans (first time only)
lake build Ouroboros        # build the full library
lake env lean Ouroboros/Verify.lean # print kernel axioms for 2,031 public theorems and lemmas
```

Fail-closed verification gate from repo root:

```bash
lake build Ouroboros Challenge Solution Ouroboros.Verify
```

Non-zero-exit verification gates (comment-stripped source scan + strict axiom audit):

```bash
python3 -c '
import pathlib, re, sys
bad = []
for p in [pathlib.Path("Ouroboros.lean"), *sorted(pathlib.Path("Ouroboros").glob("*.lean"))]:
    s = re.sub(r"/-.*?-/", "", p.read_text(), flags=re.S)
    s = re.sub(r"--.*", "", s)
    for m in re.finditer(r"\b(sorry|admit|native_decide)\b|^\s*axiom\b", s, flags=re.M):
        bad.append(f"{p}: {m.group(0)}")
sys.exit("\n".join(bad) if bad else 0)
'
! grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' Ouroboros/axioms.out
```

To regenerate the pure-kernel `thm:basin5` certificate files deterministically:

```bash
~/venv/pt/bin/python -B Ouroboros/gen_basin5_cert.py -o Ouroboros
```

## Module Index & Paper Mapping

Statements are keyed by their LaTeX `\label{...}`.

### Paper 1 — The Base-10 Ouroboros Map (`hughes-ouroboros.tex`, 100% kernel-verified)

| Paper 1 Statement (`\label`) | Lean Module | Key Declarations |
|---|---|---|
| Core definitions (`f_b`, `f`, `d`, `T`, `T_C`, `N_1`, `N_5`, `conj:main`) & Section 1 orbit checks | [`Ouroboros/Defs.lean`](Defs.lean) | `f_b`, `f`, `d`, `T`, `T_C`, `Reaches`, `OuroborosConjecture`, `N1`, `N1All`, `N5`, `N5All`, `T_iter_is_f_iter`, `f_cycle_one`, `f_cycle_five`, `f_ex_31_reaches_1`, `f_ex_3_reaches_5`, `f_ex_7_reaches_5` |
| **Proposition `prop:base4`** — Base 4 is the Collatz problem | [`Ouroboros/BaseFamily.lean`](BaseFamily.lean) | `prop_base4_step`, `prop_base4_iter`, `prop_base4_odd_gt1_ne_one`, `prop_base4_reaches_three_iff`, `prop_base4_iff_collatz` |
| **Proposition `prop:base-regimes`** — Structure of `f_b` and `P_b` across bases | [`Ouroboros/BaseFamily.lean`](BaseFamily.lean) | `prop_base2_reaches_one`, `prop_base5_reaches_one`, `prop_mult4_single_halving`, `prop_mult4_subchain_transitions`, `prop_mult4_stationary`, `prop_mult4_drift_formula`, `prop_mult4_drift_neg_iff`, `prop_mult4_drift_pos_of_ge_two`, `prop_base6_chain`, `prop_base10_chain`, `prop_base14_chain`, `prop_odd_runaway`, `prop_base3_runaway` |
| **Lemma `lem:five`** — After a 3 or 7 comes a 5, and converse | [`Ouroboros/DensityDescent.lean`](DensityDescent.lean) | `lemma_after_3_or_7_is_5` |
| **Lemma `lem:coding`** — Coding modulo `5 * 2^k` | [`Ouroboros/DensityDescent.lean`](DensityDescent.lean) | `lemma_coding_affine`, `lemma_coding_mod`, `lemma_coding_bijective` |
| **Theorem `thm:terras`** — Density-one descent | [`Ouroboros/DensityDescent.lean`](DensityDescent.lean) | `bad_code_fraction_le`, `thm_terras_bound`, `thm_terras_density_one` |
| **Theorem `thm:residue`** — Residue law mod 30 | [`Ouroboros/BasinOne.lean`](BasinOne.lean) | `thm_residue_law`, `thm_residue_no_3_or_9` |
| **Proposition `prop:binary`** — Binary run-of-ones test | [`Ouroboros/BasinOne.lean`](BasinOne.lean) | `prop_binary_test` |
| **Theorem `thm:bounds`** — Power bounds `c X^γ ≤ N_1(X) ≤ 2.44 X^β` (`β < 0.626383`) & density zero | [`Ouroboros/BasinOne.lean`](BasinOne.lean) | `exists_unique_a1`, `exists_unique_aStar`, `aStar_quartic`, `perronH_A_eq_C`, `beta_bounds`, `thm_basin1_lower`, `thm_basin1_upper`, `thm_basin1_upper_explicit`, `thm_basin1_all_upper`, `thm_basin1_density_zero` |
| **Lemma `lem:predecessors`** — Odd predecessors mod 1575 | [`Ouroboros/BasinFive.lean`](BasinFive.lean) | `lemma_odd_predecessors`, `lemma_odd_predecessors_unique` |
| **Lemma `lem:tree-weights`** — Weighted predecessor-tree lower bound | [`Ouroboros/BasinFive.lean`](BasinFive.lean) & [`Ouroboros/BasinFiveUncond.lean`](BasinFiveUncond.lean) | `lemma_tree_weights`, `lemma_tree_weights_trunc`, `prop_basin5_elementary` |
| **Theorem `thm:basin5` (UNCONDITIONAL pure-kernel!)** — `N_5(X) ≥ 1.0766e-4 X^0.65` (and sharper `6.05e-4 X^0.65`) | [`Ouroboros/BasinFiveCertData.lean`](BasinFiveCertData.lean), `BasinFiveCert00..13.lean`, [`Ouroboros/BasinFiveCert.lean`](BasinFiveCert.lean), [`Ouroboros/BasinFiveUncond.lean`](BasinFiveUncond.lean) | `checkR_all`, `thm_basin5_tight`, `thm_basin5` (plus parametric `thm_basin5_from_certificate`) |
| **Corollary `cor:separation` (UNCONDITIONAL pure-kernel!)** — `N_1(X)/N_5(X) = O(X^{-0.0236}) → 0` | [`Ouroboros/BasinFiveUncond.lean`](BasinFiveUncond.lean) | `cor_basin_separation_unconditional`, `cor_basin_separation_all_unconditional`, `cor_basin_separation_tendsto_zero_unconditional` |

### Paper 2 — All-Bases Family & Sharp Basin Bounds (`hughes-last-digit-family.tex`)

| Paper 2 Statement (`\label`) | Lean Module | Key Declarations |
|---|---|---|
| **Lemma `lem:even-drift-bounds`** — One-step drift lower bounds for `P_{4k}` and `P_{2M}` | [`Ouroboros/EvenBases.lean`](EvenBases.lean) | `lem_even_drift_bounds_4k_all`, `lem_even_drift_bounds_4k_other`, `lem_even_drift_bounds_4k_nonpos`, `stationary_P2M_iff_stationary_KM`, `lem_even_drift_bounds_2M_step`, `lem_even_drift_bounds_2M` |
| **Theorem `thm:even-bases`** — All even bases in `P_b`: non-positive drift iff `b ∈ {2, 4, 6, 10}` | [`Ouroboros/EvenBasesCert.lean`](EvenBasesCert.lean), [`Ouroboros/EvenBases.lean`](EvenBases.lean) | `thm_even_bases`, `prop_P2_unique`, `prop_P4_unique`, `prop_P6_unique`, `prop_P10_unique` |
| **Proposition `prop:near-zero`** — Near-zero band `[-1/4, 1/4]` (`{4, 8, 10, 14}`) and `[-1/4, 0)` (`{4, 10}`) | [`Ouroboros/EvenBases.lean`](EvenBases.lean) | `prop_near_zero_P8`, `prop_near_zero_P14`, `prop_near_zero_ordering`, `prop_near_zero_outside`, `prop_near_zero_band` |
| **Corollary `cor:drift-growth`** — Unbounded growth of least drift `(1/2) ln(b + 2) - (7/2) ln 2` | [`Ouroboros/EvenBases.lean`](EvenBases.lean) | `cor_drift_growth`, `cor_drift_growth_4k` |
| **Lemma `lem:even-coding`** — Even-base coding modulo `M 2^k` and `4k`-step dichotomy | [`Ouroboros/EvenCoding.lean`](EvenCoding.lean) | `lem_even_affine`, `lem_even_coding_mod`, `lem_even_coding_bij_2M`, `lem_even_coding_4k_step`, `lem_even_coding_class_dichotomy` |
| **Proposition `prop:stopping-certs`** — Exponential stopping decay, survival lower bound, and uniform `4k` survival (`k ≥ 4, k ≠ 6`) | [`Ouroboros/EvenCoding.lean`](EvenCoding.lean) | `prop_stopping_certs_decay`, `prop_stopping_certs_survival`, `prop_stopping_certs_4k_uniform` |
| **Theorem `thm:odd-trapdoor`** — Odd-base zero-digit trapdoor (rootless vs. rooted `b`) | [`Ouroboros/OddBases.lean`](OddBases.lean) | `thm_odd_trapdoor_multiple`, `thm_odd_trapdoor_entry`, `thm_odd_trapdoor_rootless`, `thm_odd_trapdoor_rooted`, `thm_odd_trapdoor_density_count` |
| **Lemma `lem:odd-cylinders`** — Odd-base cylinders, pullback, and `Z_K` periodicity | [`Ouroboros/OddBases.lean`](OddBases.lean) | `lem_odd_cylinders_step`, `lem_odd_cylinders_pullback`, `lem_odd_cylinders_ZK_periodic` |
| **Lemma `lem:odd-runaway`** — Runaway residue classes & base-17 witness (`16 mod 17`) | [`Ouroboros/OddBases.lean`](OddBases.lean) | `lem_odd_runaway`, `lem_base17_runaway` |
| **Theorem `thm:odd-densities`** — Odd-base trapping/divergence disjointness, density squeeze, and rootless trapdoor density `τ = 1/b` (canonical convention counting positive multiples of `b` in `ZSet b`; under the alternative convention excluding multiples of `b`, zero additional odd starts enter the trapdoor) | [`Ouroboros/OddBases.lean`](OddBases.lean) | `thm_odd_densities_disjoint`, `thm_odd_densities_squeeze`, `thm_odd_densities_rootless` |
| **Lemma `lem:basin1-moves` (part 1)** & **Proposition `prop:no-residue-size-bound`** | [`Ouroboros/BasinOneMoves.lean`](BasinOneMoves.lean) | `lem_basin1_moves_classify`, `prop_no_residue_size_bound` |
| **Section 6 (`eq:cycle-chain`, `lem:halving-budget`, `lem:cycle-tail`, `thm:cycle-bounds-10e15` box & tail)** + Paper 1 §3 & §7 (`m = 1, 2, 3` short-cycle uniqueness & Santi 2025 comparison) | [`Ouroboros/CycleBounds.lean`](CycleBounds.lean) | `OddCycle.f_step`, `OddCycle.f_orbit_ge_min`, `OddCycle.f_periodic`, `cycle_prod_eq_nat`, `cycle_digitProd_factorization`, `cycle_digitProd_lt_two_pow`, `cycle_all_ones_iff`, `cycle_real_prod_eq`, `cycle_log_sandwich`, `cycle_bit_length_forced`, `lem_last_digit_transition`, `cycle_n5_eq_n3_add_n7`, `cycle_digit_parity`, `cycle_no_five_to_five`, `lem_halving_budget_sharp`, `lem_halving_budget`, `small_not_further_cycle`, `cycle_min_ge_of_descent`, `cycle_further_log_bounds`, `lem_cycle_tail`, `nine_pow_20189_lt_two_pow_64000`, `two_pow_64000_lt_nine_pow_20190`, `thm_cycle_tail_64000`, `cycle_lattice_box`, `cycle_contains_one_iff`, `cycle_m1_unique`, `cycle_m2_classification`, `cycle_m3_unique`, `santi_cycleA_shared`, `santi_cycleB_not_ouroboros`, `santi_cycleC_not_ouroboros`, `ouroboros_cycle1_not_santi` |
| **Lemma `lem:weighted`** & **Theorem `thm:basin-sharp` (Part 2)** — Individual child-weight charging (`L · H(o, X) ≥ (X/o)^s w_t`), pure-kernel row-sum cap `L = 2,269,527` across all `14,175` residues, and sharp `N_5(X) ≥ (98959 / (2269527 · 3^(13/20))) X^(13/20) > 0.02134 X^(13/20)` for all `X ≥ 3` | [`Ouroboros/WeightedCharging.lean`](WeightedCharging.lean) | `lem_weighted`, `lem_weighted_tree3`, `checkRowCap_all`, `certW_row_sum_le`, `thm_basin5_sharp`, `thm_basin5_sharp_gt` |
| **Theorem `thm:suffix-class`** — Congruence-class completions: every `a mod m` contains infinitely many `B_5` elements; `a mod m` contains infinitely many `B_1` elements iff some `x < 30·2^h` with `x ≡ a (mod gcd(m, 30·2^h))` has `T^h(x) mod 30 ∈ {0, 1, 2, 4, 8, 15, 16, 17}`, else `B_1 ∩ (a + mℕ) = ∅` | [`Ouroboros/SuffixClass.lean`](SuffixClass.lean) | `liveMod30_backward_iter`, `all_reach_digit1_30`, `T_run_prog`, `comm_hit_prog`, `thm_suffix_class_B5`, `thm_suffix_class_B1_necessity`, `thm_suffix_class_B1_sufficiency`, `thm_suffix_class` |
| **Theorem `thm:even-stopping`** — Complete all-even-base non-descent dichotomy: exact natural densities `p_k(b) = d(D_k(b))`, limit `p_∞(b) = lim_{k→∞} p_k(b)`, `p_∞(b) = 0 ↔ b ∈ {2, 4, 6, 10}`, density-one descent in `{2, 4, 6, 10}`, and uniform positive lower bound `p_k(b) ≥ η_b > 0` for every other even `b ≥ 2` | [`Ouroboros/EvenStopping.lean`](EvenStopping.lean) | `p_k_density`, `p_k_tendsto_p_infty`, `p_k_2M_eq_surviveProb`, `lem_even_coding_bij_4k`, `p_k_4k_eq_surviveProb`, `p_infty_base2`, `p_infty_base4`, `p_infty_base6`, `p_infty_base10`, `pos_all_4k`, `pos_all_2M`, `p_k_pos_lower_bound`, `p_infty_eq_zero_iff`, `descent_density_one_of_mem`, `thm_even_stopping` |
| **Theorem `thm:cantor`** — Exact `2`-adic Cantor closure `closure B1Padic = ⋃_{r ∈ {1,15,17}} (30·KCal_r + r)` (every open `2`-adic ball intersecting `closure B1Padic` meets infinitely many `B_1` and exiting elements), sheet-coordinate ultrametric isometry `itin r` (`Ψ_r`) mapping `KCal_r` onto `Σ` (`r ∈ {1,17}`) and `000Σ ⊔ 001Σ` (`r = 15`), Hausdorff measure `1/2 ≤ μH[β](closure B_1) ≤ a^{-2} + a < 3.031`, `dimH = dimB = β = -log_2 a`, and elementary bounds `a_1^9 X^γ ≤ N_1(⌊X⌋) ≤ X^β` | [`Ouroboros/CantorClosure.lean`](CantorClosure.lean) | `exists_unique_aStar_quartic`, `beta_bounds_8`, `beta_bounds_6`, `gamma_bounds_6`, `T_iter_affine`, `commutator_hit_prog`, `route_S30_to_one`, `route_S30_to_exit`, `closure_KrPadic_eq`, `closure_B1Padic_eq`, `ball_meeting_closure_B1Padic`, `isNowhereDense_closure_B1Padic`, `psiMap_isometry`, `psiMap_surjective`, `psiMap_image_KCal_1_17`, `psiMap_image_KCal_15`, `hausdorffMeasure_SigmaSet_bounds`, `hausdorffMeasure_closure_B1Padic_bounds`, `dimH_closure_B1Padic`, `hasBoxDim_closure_B1Padic`, `thm_cantor_lower_real`, `thm_cantor_upper_nat`, `thm_cantor_upper_real`, `thm_cantor` |
| **Corollary `cor:suffix-dimension`** — Exact Hausdorff & box-counting dimension `dim_H(ℰ_b) = dim_B(ℰ_b) = (log u + t log λ)/log b` of the reversed base-`b` suffix closure `ℰ_b ⊂ [0,1]` of `B_1` (`b = 2^t u`, `u` odd, `λ = 1/a ≈ 1.543689`), 8-decimal-place values in bases `2`, `10`, `7`, `ℰ_7 = [0,1]`, and `ℰ_{5,b} = [0,1]` for all `b ≥ 2` | [`Ouroboros/SuffixDimension.lean`](SuffixDimension.lean) | `suffixLambda_spec`, `exists_unique_suffixLambda`, `suffixLambda_bounds`, `suffixDimVal_eq_of_fac`, `occupied1_iff_refined`, `all_occupied5`, `all_occupied1_base7`, `suffixClosure5_eq_Icc`, `suffixClosure1_base7_eq_Icc`, `nuWeight_consistent`, `hausdorffMeasure_suffixClosure1_le`, `hausdorffMeasure_suffixClosure1_pos`, `suffixClosure1_dimH`, `suffixClosure1_boxDim_tendsto`, `suffixClosure1_lowerBoxDim`, `suffixClosure1_upperBoxDim`, `suffixDimVal_base2_eq_beta`, `suffixDimVal_base2_bounds`, `suffixDimVal_base10_bounds`, `suffixDimVal_base7`, `cor_suffix_dimension` |
| **Theorem `thm:basin-sharp` (Part 1a)** — Sharp basin-of-1 lower bounds `N_1(X) ≥ 0.0806 (X/31)^{399/800}` and `N_1(X) ≥ 0.0145 X^{0.49875}` via pure-kernel `Q_1 = 643,125` four-program certificate | [`Ouroboros/BasinOneSharp.lean`](BasinOneSharp.lean), `BasinOneLowerCert*.lean` | `checkA_all`, `checkB_all`, `checkC_all`, `nonperiodic_31`, `thm_basin1_sharp_lower_real`, `thm_basin1_sharp_lower` |
| **Theorem `thm:basin-sharp` (Part 1b)** — Sharp basin-of-1 upper bound `N_1(X) ≤ C X^{0.6245}`, strict Archimedean/`2`-adic separation, and `N_1(X)/N_5(X) = O(X^{-0.0255})` via 3-state depth/forward vectors and compressed `57,575`-weight (`128,625`-row, `Vmax = 36` + tails) pure-kernel `Q_1 = 643,125` pair certificate (`21` `rfl` shards) | [`Ouroboros/BasinOneUpperSharp.lean`](BasinOneUpperSharp.lean), [`Ouroboros/BasinOneUpperCertData.lean`](BasinOneUpperCertData.lean), `BasinOneUpperCert00..20.lean`, [`Ouroboros/BasinOneUpperCert.lean`](BasinOneUpperCert.lean) | `checkQ_all`, `admWords_weighted_bound`, `depth_backPaths_bound`, `pair_backPaths_bound`, `thm_basin1_upper_sharp`, `thm_basin1_upper_sharp_real`, `cor_basin1_archimedean_lt_2adic`, `cor_basin_separation_sharp` |
| **Theorem `thm:basin-sharp` (Complete Master Bundle)** — Unified declaration bundling Part 1a (`N_1` lower bounds), Part 1b (`N_1` upper bound `0.6245`), real-variable `limsup ≤ 0.6245 < β` & `ENNReal.ofReal 0.6245 < dimH (closure B1Padic)` (`CantorClosure`), Part 2 (`N_5` sharp lower bound), and `N_1(X)/N_5(X) = O(X^{-0.0255})` | [`Ouroboros/BasinSharpAll.lean`](BasinSharpAll.lean) | `cor_basin1_archimedean_limsup_real`, `cor_basin1_dimH_lt`, `thm_basin_sharp` |
| **Theorem `thm:odd-survey`** — Universal odd-base Section 6.2 finite-cylinder Markov absorption masses `oddTrapMass b` (`τ_b`) and `oddRunMass b` (`ρ_b`) for all odd `b ≥ 3` (lower-density bounds, fixed-point linear system, uniqueness and exact rationality when `τ_b + ρ_b = 1`), pure-kernel certification of 905 of 999 odd bases `3 ≤ b ≤ 1,999` (27 trap-only, 878 split), and Table `tab:odd` evaluations (`b = 3, 5, 7, 13`) | [`Ouroboros/OddSurvey.lean`](OddSurvey.lean), [`Ouroboros/OddSurveyCert.lean`](OddSurveyCert.lean), [`Ouroboros/OddSurveyCertData.lean`](OddSurveyCertData.lean), `OddSurveyCert00..31.lean` | `IsTrapStretch`, `IsZeroStretch`, `IsCertifiedEscape`, `oddStretchOutcome`, `oddTrapProb`, `oddRunProb`, `oddTrapStateMass`, `oddRunStateMass`, `oddTrapMass`, `oddRunMass`, `oddTrapStateMass_eq`, `oddRunStateMass_eq`, `oddTrapMass_lower_density`, `oddRunMass_lower_density`, `oddTrapStateMass_unique_of_full`, `oddRunStateMass_unique_of_full`, `oddAbsorption_rational_of_full`, `thm_odd_absorption_universal`, `thm_odd_base_certified_densities`, `allOddBases1999_card`, `thm_odd_survey`, `thm_odd_survey_resolved`, `thm_odd_table_examples` |
| Axiom audit (`#print axioms` on 2,031 explicitly listed public `Ouroboros.*` theorems and lemmas across 125 library/audit files in `Ouroboros/`, excluding the 244 `OuroborosSanity.*` declarations in `Sanity.lean` recorded separately in `receipt.json`) | [`Ouroboros/Verify.lean`](Verify.lean) | Receipt in [`axioms.out`](axioms.out) & [`receipt.json`](receipt.json) |

## Scope & Trust Boundary

- **Pure-kernel verified in Lean 4 (no external computation):**
  - **Every formal theorem, lemma, proposition, and corollary in Paper 1** (`prop:base4`, `prop:base-regimes`, `lem:five`, `lem:coding`, `thm:terras`, `thm:residue`, `prop:binary`, `thm:bounds`, `lem:predecessors`, `lem:tree-weights`, `lem:weighted`, **unconditional `thm:basin5`**, **complete `thm:basin-sharp`** (Part 1a `N_1` lower bound via `Q_1 = 643,125`, Part 1b `N_1` upper bound `O(X^{0.6245})` via 3-state depth/forward vectors + compressed `57,575`-weight / `128,625`-row `Q_1 = 643,125` pair certificate at `Vmax = 36` + tails, Part 2 `N_5` sharp lower bound via `L = 2,269,527`, real-variable `limsup ≤ 0.6245 < dimH (closure B1Padic)`, and `N_1(X)/N_5(X) = O(X^{-0.0255})`, all bundled in `Ouroboros.thm_basin_sharp`), and **unconditional `cor:separation`**), plus the Section 3 exact `2`-adic Cantor closure / Hausdorff & box-counting dimension / elementary quartic integer bounds (`thm:cantor`), Section 7 congruence-class completions (`thm:suffix-class`) and reversed base-`b` suffix-closure Hausdorff & box-counting dimension (`cor:suffix-dimension`), cycle-bound algebra & sweep-to-cycle transfer, unconditional classification of `m = 1, 2, 3` odd-member cycles, and the Section 7 Santi (2025) comparison. The finite `Q = 14175`, `Vmax = 16`, `c = 0.65` weight certificate and its per-residue row-sum cap `L = 2,269,527` are checked inside Lean's kernel via `rfl` across 14 parallel `QuadTree` shards (`BasinFiveCert00..13.lean` and `WeightedCharging.lean`), and the `Q_1 = 643,125` lower and upper certificates are checked via `rfl` across `BasinOneLowerCert*.lean` and `BasinOneUpperCert00..20.lean` with zero `native_decide`.
  - **All-even-base and odd-base classification, structural, survey, and cycle-bound theorems:** `lem:even-drift-bounds`, `thm:even-bases`, `prop:near-zero`, `cor:drift-growth` (including pure-kernel `rfl` verification of `M = 7` and all 48 odd `9 ≤ M ≤ 103` via `EvenBasesCert.lean`), `lem:even-coding`, `prop:stopping-certs`, **complete `thm:even-stopping`** (all even bases `b ≥ 2`, via exact Markov coding bridges and pure-kernel supermartingales in `EvenStopping.lean`), `thm:odd-trapdoor`, `lem:odd-cylinders`, `lem:odd-runaway`, `thm:odd-densities`, **complete `thm:odd-survey`** (canonical Section 6.2 absorption masses `τ_b, ρ_b` for every odd `b ≥ 3` plus pure-kernel 905/999 certification across `3 ≤ b ≤ 1,999` in `OddSurvey.lean` + `OddSurveyCert*.lean`), `lem:basin1-moves` (move classification), `prop:no-residue-size-bound`, `lem:halving-budget` (including the sharp `+ 4 t_{5,1}` form), `lem:cycle-tail` (including the pure-kernel `K > 64,000 ⇒ m ≥ 20,190, K + m ≥ 84,191` tail at `X = 10^{15}`), and the exact lattice-box reduction of `thm:cycle-bounds-10e15`.
- **Not in Lean 4 (verified by exact-arithmetic Python scripts / empirical sweeps):**
  - Open conjectures (`conj:main`, `conj:alpha`) and empirical sweeps (`10^{15}`, `b ≤ 8,000`, `b ≤ 5,000,000`).
  - The 94 unresolved rootless residual-mass statements in the body/figure caption of `thm:odd-survey` (distinct from the 905 resolved bases proved in Lean), `thm:halving-counts`, and the finite LLL lattice enumeration of the 298/44/32/19 survivors with `K ≤ 64,000` inside the verified box of `thm:cycle-bounds-10e15`.

## Algebraic Simplification Noted During Formalization

In the proof of Theorem `thm:bounds`, the degree-9 characteristic equation factors identically as

```text
(1 - a - a^4)((1 - a)(1 - a^4) - a^4) - a^9 = (1 - a - 2a^4)(1 - a)(1 - a^4).
```

Since `(1 - a)(1 - a^4) > 0` on `(0, 1)`, `a* ∈ (0, 1)` is equivalently the unique positive root of the quartic `a + 2a^4 = 1` (proved in `aStar_quartic`, mirroring `a_1 + a_1^4 = 1` for the lower bound). Consequently `1 - a* - (a*)^4 = (a*)^4` identically, confirming directly that Paper 1's right Perron eigenvector `h = (a*/(1 - a*), 1, a*/(1 - a*))` is exact (`perronH_A_eq_C`).

## Naming Note

The directory uses PascalCase (`lean/Ouroboros/`) to match Lean 4's module-name convention alongside `lean/DeepCollatz/`, avoiding case-sensitivity build failures on Linux filesystems.
