# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic pure-stdlib numerical verifier for the Ouroboros manuscript. | Sections 1, 5, 6, 8 | 14 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Thm. 10: Conditional on reported 10^15 sweep, every n <= 10^15 reaches {1, 5} and any further odd cycle (all odd members >= 10^15) obeys K >= 34,905, m >= 15,496, and K + m >= 53,185. | by the program, not in Lean | `paper/compute.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
They need Python 3 and no other package.

These files belong to the edition 2026-12-27-v12 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `c69d04dbc31d8d4e6cc05f504266492a4f3cccecd956d45989d168bbcbfff106`; of this copy: `7fd6ad725367b6e829ade4193b11f45c90dd813e9b5eac2f19796693f840e60f`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
