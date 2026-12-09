# The Ouroboros Conjecture: Competing Attractors in Base 10 Among Last-Digit Collatz Maps

Lean 4 (`v4.35.0`) + Mathlib formalization of the base-$b$ last-digit Collatz family
$f_b(n) = n / 2$ (even $n$), $f_b(n) = (n \bmod b)\,n + 1$ (odd $n$), centered on the
base-10 **Ouroboros map** $f = f_{10}$ and the open conjecture (`OuroborosConjecture`)
that every positive integer reaches either $1 \to 2 \to 1$ or
$5 \to 26 \to 13 \to 40 \to 20 \to 10 \to 5$.

**Verification Scope (Partial Lean 4):** Main results in the companion paper: 15 of 16
proved main results in Lean 4 (94%) · 1 of 16 by external computation (exhaustive sweep
and cycle lower bounds through $10^{15}$) · 0 by written proof · Global conjecture open.
Across this repository, 19 library modules in `Ouroboros/` (plus `Challenge.lean` and
`Solution.lean`) import Mathlib directly while the 104 `Init`-only certificate modules
(including 95 numbered shards across `BasinFiveCert*`, `EvenBasesCert`, `BasinOneLowerCert*`,
`BasinOneUpperCert*`, and `OddSurveyCert*`) verify finite integer inequalities by kernel
reduction (`rfl`). All 38 compared theorems in `Solution.lean` and the supporting `Ouroboros/`
library modules build with zero `sorry`, zero `native_decide`, and Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) only (while `Challenge.lean` intentionally holds
38 `sorry` specification stubs for Comparator).

## Formalized Headline Results (`Challenge.lean` / `Solution.lean`)

1. **Base-4 Collatz equivalence & convergent bases** (`prop_base4_reaches_three_iff`,
   `prop_base4_iff_collatz`, `prop_base2_reaches_one`, `prop_base5_reaches_one`):
   under $y \mapsto 2y + 1$, the two-step first-return map $f_4^2$ on odd integers is
   conjugate to shortcut Collatz $T_C$, giving the compared reachability equivalence
   (`prop_base4_reaches_three_iff`: $2y + 1$ reaches $3$ under $f_4$ iff $y$ reaches $1$
   under $T_C$) and showing that universal attraction to $\{1, 3\}$ under $f_4$ is
   equivalent to the classical Collatz conjecture (while every positive integer reaches $1$
   under $f_2$ and $f_5$).
2. **Density-one exponential Terras descent in base 10** (`thm_terras_bound`,
   `thm_terras_density_one`): upper density of the $k$-step non-descent set $E_k$ is at
   most $1.124953 \cdot (0.996423)^k$, so the set of starts with no iterate below $n$ has
   natural density $0$.
3. **Complete all-even-base stopping-time dichotomy** (`thm_even_stopping`): for every
   even base $b \ge 2$, the finite-horizon non-descent density $p_k(b) = d(D_k(b))$
   exists and converges to $p_\infty(b)$, with $p_\infty(b) = 0 \iff b \in \{2, 4, 6, 10\}$;
   descent has natural density $1$ for $b \in \{2, 4, 6, 10\}$ and $p_k(b) \ge \eta_b > 0$
   uniformly for every other even base $b \ge 2$.
4. **Basin of 1: residue law, exact $2$-adic Cantor closure, Hausdorff & box dimension, and elementary bounds**
   (`thm_residue_law`, `thm_basin1_lower`, `thm_basin1_upper_explicit`,
   `thm_basin1_density_zero`, `thm_cantor`): every odd member reaching $1$ satisfies
   $n \equiv 1, 15, \text{or } 17 \pmod{30}$; the $2$-adic closure $\overline{B_1}$ of the
   odd basin of $1$ (`B1Padic`) in $\mathbb{Z}_2$ equals
   $(30\mathcal{K}_1 + 1) \cup (30\mathcal{K}_{15} + 15) \cup (30\mathcal{K}_{17} + 17)$
   (with $\overline{K_r} = \mathcal{K}_r = \text{\texttt{KCal}}\,r$ for $r \in \{1, 15, 17\}$),
   is nowhere dense, and satisfies the infinite-hit / infinite-exit ball dichotomy.
   In sheet coordinates, `itin r` is a surjective ultrametric isometry from each coordinate
   set $\mathcal{K}_r = \text{\texttt{KCal}}\,r \subset \mathbb{Z}_2$ onto its itinerary
   image: $\Sigma = \{0, 1000, 1001\}^\omega$ for $r \in \{1, 17\}$ and
   $000\Sigma \sqcup 001\Sigma$ for $r = 15$ (whereas the affine sheet embedding
   $x \mapsto 30x + r$ halves $2$-adic distances). The closure $\overline{B_1}$ has positive
   finite $\beta$-dimensional Hausdorff measure
   $\frac{1}{2} \le \mathcal{H}^\beta(\overline{B_1}) \le a^{-2} + a < 3.031$,
   exact Hausdorff and box-counting dimension
   $\dim_H(\overline{B_1}) = \dim_B(\overline{B_1}) = \beta = -\log_2 a \approx 0.62638214$,
   and elementary bounds $a_1^9 X^\gamma \le N_1(\lfloor X \rfloor) \le X^\beta$ for all real $X \ge 1$.
5. **Sharpened basin bounds, weighted charging & strict 2-adic/Archimedean separation**
   (`lem_weighted_tree3`, `thm_basin5_tight`, `thm_basin5_sharp`, `thm_basin5_sharp_gt`,
   `cor_basin_separation_unconditional`, `cor_basin_separation_tendsto_zero_unconditional`,
   `thm_basin_sharp`): pure-kernel certificates discharge $N_1(\lfloor X \rfloor) \ge 0.0145\,X^{399/800}$
   and $N_1(\lfloor X \rfloor) \le C\,X^{0.6245}$ for all real $X \ge 1$ with strict exponent separation
   $\limsup_{X \to \infty} (\log N_1(\lfloor X \rfloor)/\log X) \le 0.6245 < \beta = \dim_H(\overline{B_1})$,
   $N_5(X) \ge \frac{98959}{2269527 \cdot 3^{13/20}} X^{13/20} > 0.02134\,X^{13/20}$ for all integer $X \ge 3$, and
   $N_1(X)/N_5(X) \le C\,X^{-0.0255}$ for all integer $X \ge 3$ (with $N_1(X)/N_5(X) \to 0$).
6. **All even bases drift classification** (`thm_even_bases`, `prop_near_zero_band`,
   `cor_drift_growth`): an even base $b \ge 2$ admits nonpositive stationary drift if and
   only if $b \in \{2, 4, 6, 10\}$; stationary drift lies in $[-1/4, 1/4]$ iff
   $b \in \{4, 8, 10, 14\}$ and in $[-1/4, 0)$ iff $b \in \{4, 10\}$; universal
   logarithmic drift growth holds for all even $b \ge 2$.
7. **Odd-base trapdoor, universal Markov absorption & certified 905/999 odd-base survey**
   (`prop_odd_runaway`, `thm_odd_trapdoor_rootless`, `lem_base17_runaway`,
   `thm_odd_densities_rootless`, `thm_odd_survey`, `thm_odd_table_examples`):
   even-digit runaway divergence, rootless odd-base trapdoor density $1/b$, certified
   base-17 divergence, universal lower-density bounds showing $\tau_b$ and $\rho_b$ lower-bound
   the lower natural densities of the trapdoor and divergence sets respectively (with
   $\tau_b + \rho_b \le 1$ for every odd $b \ge 3$, and exact rational densities whenever
   $\tau_b + \rho_b = 1$), pure-kernel
   certification of 905 of the 999 odd bases $3 \le b \le 1{,}999$ (27 trap-only + 878 split),
   and exact canonical absorption masses for $b \in \{3, 5, 7, 13\}$ together with explicit
   base-13 natural-density limits ($\tau_{13} = 13210/16991$, $\rho_{13} = 3781/16991$; for
   $b = 7$, only the canonical masses $1/7, 0$ and the rootless trapdoor density $1/7$ are
   established, not an exact divergence density).
8. **Base-10 cycle algebra & classification for $\le 3$ odd members**
   (`cycle_n5_eq_n3_add_n7`, `lem_halving_budget`, `thm_cycle_tail_64000`,
   `cycle_m1_unique`, `cycle_m2_classification`, `cycle_m3_unique`, `f_cycle_one`,
   `f_cycle_five`): $n_5 = n_3 + n_7$, halving-budget bounds, high-halving tail
   ($K > 64{,}000$ at minimum $\ge 10^{15}$ forces $m \ge 20{,}190$), and unconditional
   uniqueness/classification of all cycles with $m \in \{1, 2, 3\}$ odd members.
9. **Congruence-class completions & exact base-$b$ suffix-closure dimension**
   (`thm_suffix_class`, `cor_suffix_dimension`): every congruence class $a \pmod m$
   contains infinitely many members of $\mathcal{B}_5$ and satisfies the exact $M = 30 \cdot 2^{\max(0, v_2(m)-1)}$
   live-residue dichotomy for $\mathcal{B}_1$; for every base $b = 2^t u \ge 2$ ($u$ odd),
   the reversed base-$b$ suffix closure $\mathcal{E}_b \subset [0, 1]$ of $\mathcal{B}_1$
   has exact Hausdorff and box-counting dimension $(\log u + t \log \lambda) / \log b$
   ($\lambda^4 = \lambda^3 + 2$, yielding $\approx 0.62638214$ in base $2$, $\approx 0.88752982$
   in base $10$, and $1$ with $\mathcal{E}_7 = [0, 1]$ in base $7$), while the analogous
   closure $\mathcal{E}_{5,b}$ for $\mathcal{B}_5$ equals $[0, 1]$ in every base $b \ge 2$.

Companion working paper, external verification archive (exhaustive sweep and cycle lower
bounds through $10^{15}$), and prior-work search logs live at
https://mathdiscoveries.org/results/the-ouroboros-conjecture.

## Build & Verify

```bash
lake build Challenge Solution Ouroboros
lake comparator --inadvisably-no-sandbox
lake env lean Ouroboros/Verify.lean
```

## Disclosure & License

Generated and checked by AI systems. Configured for local mechanical checking via `lake build`,
`lake comparator`, and `Ouroboros/Verify.lean`, with Palomar mechanical checking and automated
editorial review performed in the Palomar submission pipeline; no separate automated or human
review is claimed in this repository. No human mathematician has yet refereed the proof.
Licensed under Apache-2.0.

## Prior Work and Antecedents

- **Riho Terras**, *"A stopping time problem on the positive integers"* (`https://doi.org/10.4064/aa-30-3-241-252`) — Read in full (pp. 241-252). Parity-word coding and density-one stopping time method for the classical 3x+1 map; precedent for our base-10 coding and exponential descent bound.
- **K. R. Matthews and A. M. Watts**, *"A generalization of Hasse's generalization of the Syracuse algorithm"* (`https://doi.org/10.4064/aa-43-2-167-175`) — Contextual background (read in full, pp. 167-175): congruence-cylinder coding for generalized Syracuse mappings under coprime-multiplier hypotheses.
- **G. M. Leigh**, *"A Markov process underlying the generalized Syracuse algorithm"* (`https://doi.org/10.4064/aa-46-2-125-143`) — Read in full (pp. 125-143). Residue-tracking Markov chains when multipliers share factors with the modulus.
- **Ilia Krasikov and Jeffrey C. Lagarias**, *"Bounds for the 3x+1 problem using difference inequalities"* (`https://doi.org/10.4064/aa109-3-4`) — Read in full (pp. 237-258). Inverse-orbit difference inequalities for 3x+1 motivating our weighted backward-tree bounds for the basin of 5.
- **John L. Simons**, *"On the (non-)existence of m-cycles for generalized Syracuse sequences"* (`https://doi.org/10.4064/aa131-3-2`) — Read in full (pp. 217-254). Logarithmic linear-form obstructions to nontrivial cycles of generalized Syracuse maps.
- **Emre Yolcu, Scott Aaronson, and Marijn J. H. Heule**, *"An automated approach to the Collatz conjecture"* (`https://doi.org/10.1007/s10817-022-09658-8`) — Section 4.2 read. Uses the affine change of variables n = 2y + 1 to conjugate Farkas's variant to a modified shortcut; parallels our direct base-4 conjugacy proof.
- **Augusto Santi**, *"A Collatz-type dynamical system with alternating multipliers (3 and 5): three attractors and huge excursions"* (`https://math.stackexchange.com/q/5113307`) — Original post read. Records the six-cycle 5 -> 26 -> 13 -> 40 -> 20 -> 10 -> 5 under a different rule alternating multipliers 3 and 5 without reading a decimal digit.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
