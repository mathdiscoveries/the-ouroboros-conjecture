# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic pure-stdlib numerical verifier for the Ouroboros manuscript. | Sections 1, 5, 6, 8 | 15 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Thm. 10: Conditional on reported 10^15 sweep, every integer 1 <= n <= 10^15 reaches {1, 5} and any further odd cycle (all odd members >= 10^15) obeys K >= 34,905, m >= 15,496, and K + m >= 53,185. | The full claim relies on a certificate. Partial Lean result: `Ouroboros.thm_cycle_tail_64000`. That every n with 7 <= n < 10^15 reaches a smaller number is assumed from a C/GMP run that is reported and was not repeated here. compute.py does not rerun it: it checks that the recorded table of 10,000 windows (inputs/windows.csv.gz) is consistent, replays the recorded longest descent and the two trajectories with the largest numbers, and repeats the four-dimensional lattice screen (inputs/screen.csv, 19 survivors). The screen takes logarithms as decimals of 60 digits, for its three scaled floors and for its gap test 0 < 10^15 Lambda < K; no error bound for these two steps is proved. Its determinant, its enumeration and its other tests use exact integers or fractions. In Lean are cycle_lattice_box, and thm_cycle_tail_64000, which speaks only of hypothetical further cycles with K > 64,000 and all odd members at least 10^15. | `paper/compute.py` (Hermetic pure-stdlib verifier for the 10^15 sweep summary, 4D lattice screen, and all printed tables/boxes.) |

The paper lists these external checks.

- `paper/compute.py` checks the hypothesis Hermetic stdlib validation of the recorded 10,000-window [7, 10^15) C/GMP sweep summary table (inputs/windows.csv.gz: 499,999,999,999,997 odd starts, 1,009,968,528 GMP continuations, zero fallbacks/skips, direct replay of global longest-descent 11,074 and tied 268-bit peak records) and the 4D lattice enumeration with its screen, which takes logarithms as decimals of 60 digits, (412 -> 298 -> 44 rows of inputs/screen.csv -> 32 -> 19 survivors forcing K >= 34,905, m >= 15,496, K+m >= 53,185), plus numerical checks by compute.py of Tables 1-2, of the Cramer-Lundberg root and of the quartic and model roots, and its survey of 999 odd bases, of which it resolves 905 and does not resolve 94.

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2027-01-01-v12 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2027-01-01-v14 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `c69d04dbc31d8d4e6cc05f504266492a4f3cccecd956d45989d168bbcbfff106`; of this copy: `7fd6ad725367b6e829ade4193b11f45c90dd813e9b5eac2f19796693f840e60f`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
