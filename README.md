# The Ouroboros Conjecture: Competing Attractors in Base 10 Among Last-Digit Collatz Maps

Lean 4 (`v4.35.0`) + Mathlib formalization of the base-$b$ last-digit Collatz family
$f_b(n) = n / 2$ (even $n$), $f_b(n) = (n \bmod b)\,n + 1$ (odd $n$), centered on the
base-10 **Ouroboros map** $f = f_{10}$ and the open conjecture (`OuroborosConjecture`)
that every positive integer reaches either $1 \to 2 \to 1$ or
$5 \to 26 \to 13 \to 40 \to 20 \to 10 \to 5$.

**Verification Scope (Partial Lean 4):** Main results in the companion paper: 15 of 17
proved main results in full in Lean 4 (88%), 1 more in Lean only for hypothetical further cycles (Theorem 24) · 1 of 17 by external computation (reported sweep
through $10^{15}$ and 4D-lattice large-cycle lower bounds) · 0 by written proof · 27 of 29 all proved
claims in full (93%) · Global conjecture open.
Across this repository, 19 library modules in `Ouroboros/` (plus `Challenge.lean` and
`Solution.lean`) import Mathlib directly, 2 library modules (`BasinSharpAll.lean` and
`CycleShortM8.lean`) import Mathlib transitively through `Ouroboros/`, and 104 `Init`-only
certificate modules (including 95 numbered shards across `BasinFiveCert*`,
`BasinOneLowerCert*`, `BasinOneUpperCert*`, and `OddSurveyCert*`) verify finite integer
inequalities by kernel reduction (`rfl`). All 39 compared theorems in `Solution.lean` and
the supporting `Ouroboros/` library modules build with zero `sorry`, zero `native_decide`,
and Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only (while
`Challenge.lean` intentionally holds 39 `sorry` specification stubs for Comparator; the
two closed single-orbit checks `f^[2] 1 = 1` and `f^[6] 5 = 5` remain as sanity checks in
`Ouroboros/Sanity.lean` and `Ouroboros/Defs.lean`).

## Formalized Headline Results (`Challenge.lean` / `Solution.lean`)

1. **Base-4 Collatz equivalence & convergent bases** (`prop_base4_reaches_three_iff`,
   `prop_base4_iff_collatz`, `prop_base2_reaches_one`, `prop_base5_reaches_one`):
   under $y \mapsto 2y + 1$, the two-step first-return map $f_4^2$ on odd integers is
   conjugate to shortcut Collatz $T_C$, giving the compared reachability equivalence
   (`prop_base4_reaches_three_iff`: $2y + 1$ reaches $3$ under $f_4$ if and only if $y$ reaches $1$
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
   (`thm_residue_law`, `thm_basin1_lower`, `thm_basin1_lower_explicit`, `thm_basin1_upper_explicit`,
   `thm_basin1_density_zero`, `thm_cantor`, `thm_cantor_upper_prefactor`): every odd member reaching $1$ satisfies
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
   and elementary bounds $a_1^9 X^\gamma \le N_1(\lfloor X \rfloor) \le X^\beta$ for all real $X \ge 1$
   (with the sharpened explicit prefactor bound $N_1(\lfloor X \rfloor) < \frac{1 + a}{(1 - a) 15^\beta} X^\beta < 0.858 X^\beta$ for all real $X \ge 31$).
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
   only if $b \in \{2, 4, 6, 10\}$; stationary drift lies in $[-1/4, 1/4]$ if and only if
   $b \in \{4, 8, 10, 14\}$ and in $[-1/4, 0)$ if and only if $b \in \{4, 10\}$; universal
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
8. **Base-10 cycle algebra & classification for $\le 8$ odd members**
   (`cycle_n5_eq_n3_add_n7`, `lem_halving_budget`, `thm_cycle_tail_64000`,
   `cycle_m1_unique`, `cycle_m2_classification`, `cycle_m3_unique`,
   `cycle_m_le_8_classification`): $n_5 = n_3 + n_7$,
   halving-budget bounds, high-halving tail
   ($K > 64{,}000$ at minimum $\ge 10^{15}$ forces $m \ge 20{,}190$), and unconditional
   uniqueness/classification of all cycles with $m \le 8$ odd members with no size cutoff
   (only repetitions of $(1)$ and even-length alternations of $(5, 13)$; the
   closed single-orbit evaluations `f^[2] 1 = 1` and `f^[6] 5 = 5` are retained as sanity checks
   in `Ouroboros/Sanity.lean` and `Ouroboros/Defs.lean`).
9. **Congruence-class completions & exact base-$b$ suffix-closure dimension**
   (`thm_suffix_class`, `cor_suffix_dimension`): every congruence class $a \pmod m$
   contains infinitely many members of $\mathcal{B}_5$ and satisfies the exact $M = 30 \cdot 2^{\max(0, v_2(m)-1)}$
   live-residue dichotomy for $\mathcal{B}_1$; for every base $b = 2^t u \ge 2$ ($u$ odd),
   the reversed base-$b$ suffix closure $\mathcal{E}_b \subset [0, 1]$ of $\mathcal{B}_1$
   has exact Hausdorff and box-counting dimension $(\log u + t \log \lambda) / \log b$
   ($\lambda^4 = \lambda^3 + 2$, yielding $\approx 0.62638214$ in base $2$, $\approx 0.88752982$
   in base $10$, and $1$ with $\mathcal{E}_7 = [0, 1]$ in base $7$), while the analogous
   closure $\mathcal{E}_{5,b}$ for $\mathcal{B}_5$ equals $[0, 1]$ in every base $b \ge 2$.

The companion paper, its AMS edition and its verification dossier (PDF) are at
https://mathdiscoveries.org/results/the-ouroboros-conjecture. The source and logs of the
sweep through $10^{15}$ and the prior-work search logs are not posted.

The theorem numbers in the docstrings of `Challenge.lean` are those of a working text, not of
the printed Draft 10. This README uses the printed numbers. The header of `Challenge.lean` counts
Theorem 24 among the main results and says 16 of 17; the 15 of 17 here counts it apart.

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
- **Ilia Krasikov and Jeffrey C. Lagarias**, *"Bounds for the 3x+1 problem using difference inequalities"* (`https://doi.org/10.4064/aa109-3-4`; arXiv:math/0205002) — Read in full (pp. 237-258). Inverse-orbit difference inequalities for 3x+1 motivating our weighted backward-tree bounds for the basin of 5.
- **John L. Simons**, *"On the (non-)existence of m-cycles for generalized Syracuse sequences"* (`https://doi.org/10.4064/aa131-3-2`) — Read in full (pp. 217-254). Logarithmic linear-form obstructions to nontrivial cycles of generalized Syracuse maps.
- **Emre Yolcu, Scott Aaronson, and Marijn J. H. Heule**, *"An automated approach to the Collatz conjecture"* (`https://doi.org/10.1007/s10817-022-09658-8`) — Section 4.2 read in the arXiv version (arXiv:2105.14697v3). Uses the affine change of variables n = 2y + 1 to conjugate Farkas's variant with an added $n/3$ branch to a modified shortcut; parallels our direct base-4 conjugacy proof.
- **Augusto Santi (2025)**, *"A Collatz-type dynamical system with alternating multipliers (3 and 5): three attractors and huge excursions"* (`https://math.stackexchange.com/q/5113307`) — Original post read. Records the six-cycle 5 -> 26 -> 13 -> 40 -> 20 -> 10 -> 5 under a different rule alternating multipliers 3 and 5 without reading a decimal digit.
- **K. Monks, K. G. Monks, K. M. Monks, and M. Monks**, *"Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1 graph"* (`https://doi.org/10.1016/j.disc.2012.11.019`; arXiv:1204.3904) — Read in the arXiv version: Section 1 (overview, p. 3) and Section 3 (classification of the groups $G_b$, from p. 5, Theorem 3.1). The groups generated modulo $b$ prime to $6$ by $x/2$ and $(3x+1)/2$ parallel our commutator translation.
- **S. Asmussen**, *"Risk theory in a Markovian environment"* (`https://doi.org/10.1080/03461238.1989.10413858`) — Full text not read. Checked via the zbMATH review only (Zbl 0684.62073, the author's summary) and the Crossref record. Background for Markov-modulated random walks, conjugate distributions, and the Cramér–Lundberg approximation.
- **H. M. Farkas**, *"Variants of the 3N+1 conjecture and multiplicative semigroups"* (`https://doi.org/10.1090/conm/387/07238`) — Full text not read. Checked via the zbMATH review only (Zbl 1120.11014), together with entry 31 of Lagarias's annotated $3x+1$ bibliography II (arXiv:math/0608208v6, pp. 12–13), which prints a variant with an added $n/3$ branch. Prior work: Farkas's map $F(n) = (\delta(n) n + 1)/2^{e(n)}$, as the review defines it, is exactly the odd-to-odd map of the base-4 map $f_4$.
- **Terence Tao**, *"Almost all orbits of the Collatz map attain almost bounded values"* (`https://doi.org/10.1017/fmp.2022.8`; arXiv:1909.03562) — Abstract and Remark 1.16 read (arXiv:1909.03562); full text not read. Proves logarithmic-density-one almost-bounded orbits for the classical $3x+1$ map; related background distinct from our base-10 density-one descent and basin-separation bounds.
- **Felipe Gonçalves, Rachel Greenfeld, and Jose Madrid**, *"Generalized Collatz Maps with Almost Bounded Orbits"* (`https://doi.org/10.1512/iumj.2025.74.60034`; arXiv:2111.06170) — Definition 1.2, Theorem 1.3, and Section 1.3 read (arXiv:2111.06170v2, pp. 1–6); full text not read. Proves logarithmic-density-one almost-bounded orbits for single-multiplier generalized Collatz maps under coprimality, $q < p^{p/(p-1)}$, and $qj + r(j) \equiv 0 \pmod p$ for every nonzero residue $j$, which excludes the five-multiplier base-10 map $f_{10}$.
- **R. K. Guy**, *"Unsolved Problems in Number Theory"* (`https://doi.org/10.1007/978-0-387-26677-0`) — Full text not read (print monograph, 3rd ed., Springer, 2004; bibliographic record checked only). Named as a prior-work search boundary (Section E16) not consulted in full.
- **G. J. Wirsching**, *"The Dynamical System Generated by the 3n+1 Function"* (`https://doi.org/10.1007/BFb0095985`) — Full text not read (Lecture Notes in Mathematics 1681, Springer, 1998; bibliographic record and keyword list checked only). Named as a prior-work search boundary not consulted in full.
- **Florian Luca**, *"On the non-trivial cycles in Collatz's problem"* (`https://doi.org/10.55937/sut/1126270660`) — Full text not read. Checked via the zbMATH review (Zbl 1085.11011) and entry 68 of Lagarias's annotated $3x+1$ bibliography II (arXiv:math/0608208v6). Qualitative finiteness for classical $3x+1$ cycles with bounded ascent counts; does not cover the base-10 map $f_{10}$.
- **Anant Gupta**, *"On Cycles of Generalized Collatz Sequences"* (`https://arxiv.org/abs/2008.11103`; arXiv:2008.11103) — Abstract read only; full text not read. Studies cycles and inheritance structure for constant-multiplier $3n+k$ generalized Collatz sequences, distinct from the last-digit multiplicative map $f_{10}$.
- **Franz Wegner**, *"The Collatz Problem generalized to 3x+k"* (`https://arxiv.org/abs/2101.08060`; arXiv:2101.08060) — Checked via the zbMATH summary (Zbl arXiv:2101.08060) only; full text not read. Studies cycles and Syracuse distributions for constant-multiplier $3x+k$ maps, distinct from the last-digit map $f_{10}$.
- **Shouvik Ahmed Antu, Raina Shrimali, and Miranda Jones**, *"An Exploration Into the Collatz Conjecture with Changed Parameters"* (`https://arxiv.org/abs/2305.01017`; arXiv:2305.01017) — Abstract read only; full text not read. Explores single-multiplier parameter variations ($5n+1$, $3n+5$) rather than digit-dependent multipliers.
- **Yagub N. Aliyev**, *"On integer linear combinations of terms of rational cycles for the generalized 3x+1 problem"* (`https://arxiv.org/abs/2307.11990`; arXiv:2307.11990) — Abstract read only; full text not read. Studies integer linear combinations of terms in rational cycles of generalized $3x+1$ maps, distinct from the base-10 last-digit map $f_{10}$.
- **Abderrahman Bouhamidi**, *"An Extension of the Collatz Conjecture modulo 2^p+2^q"* (`https://arxiv.org/abs/2601.06208`; arXiv:2601.06208) — Abstract read only; full text not read. Proposes a modulo-10 variant dividing multiples of 10 by 10 and otherwise computing $(12n + 8d)/10$, using the last digit as an additive term rather than the odd-step multiplier.
- **Steffen Kionke**, *"A geometric approach to divergent points of higher dimensional Collatz mappings"* (`https://arxiv.org/abs/1511.05893`; arXiv:1511.05893) — Abstract read only; full text not read. Describes cones of points with divergent trajectories for generalized Collatz mappings on free abelian groups of finite rank; not a last-digit map on the positive integers.
- **Robert Santos**, *"On the Collatz general problem qn+1"* (`https://arxiv.org/abs/2005.00346`; arXiv:2005.00346) — Abstract read only; full text not read. Studies qn+1 maps with one odd multiplier q, partly through a probabilistic model; none of its conclusions is used here.
- **Aleksandar Petojević and Shunya Tamura**, *"Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps"* (`https://arxiv.org/abs/2611.39424`; arXiv:2611.39424) — Abstract read only; full text not read. Studies how often two trajectories merge for generalized Collatz maps with coprime parameters, so with one multiplier.
- **Takehiko Mori**, *"Representations of the Cuntz Algebra Associated with Certain qx+r Problems"* (`https://arxiv.org/abs/2612.16290`; arXiv:2612.16290) — Abstract read only; full text not read. Studies qx+r problems, with one multiplier, through operator algebras.
- **Russell Beale**, *"Three is a Magic Number: Minimum-budget coalescence in generalised Collatz maps -the exceptional case of multiplier three"* (`https://arxiv.org/abs/2612.31375`; arXiv:2612.31375) — Abstract read only; full text not read. Studies meetings of two trajectories for shortcut maps with one odd multiplier a >= 3.
- **Abderrahman Bouhamidi**, *"Strongly and Weakly Admissible Integer Triplets for a Class of Modular Discrete Dynamical Systems"* (`https://arxiv.org/abs/2601.17573`; arXiv:2601.17573) — Abstract and introduction read; rest of the text not read. Studies maps that send a multiple n of d to n/d and every other n to (alpha n + beta (n mod d))/d with one multiplier alpha, among them a decimal map with (12 n + 8 (n mod 10))/10 for n not divisible by 10; the last digit is added there and is not the multiplier.
- **Oleg Vasilyev**, *"Up or down by half: a family of Collatz-type maps"* (`https://arxiv.org/abs/2611.10311`; arXiv:2611.10311) — Abstract and introduction read; rest of the text not read. Studies maps with multiplier 3 whose direction depends on the 2-adic valuation, with density results on both sides of a drift threshold; another family than the last-digit maps.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
