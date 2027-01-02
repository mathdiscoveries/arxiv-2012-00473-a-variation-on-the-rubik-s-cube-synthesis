# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic zero-dependency exact permutation-group verification for cubic maps. | Sections 1, 4, 5, 6, 7 | 23 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Assuming Jones's cycle theorem (Jones 2014, Theorem 1.2 and Corollary 1.3), every oriented cubic map with $f \ge 4$ faces admits a degree-$d$ face-preserving graph covering $M \to Q$ onto a minimal quotient $Q$ (every further face-preserving covering from $Q$ has degree $1$), compatible spanning-tree sheet coordinates, monodromy $G$, coupling subgroup $T$, exact coordinate characterization of $R$, kernels $H_1 \cong W_m(2)$, $H_2 \cong D_m(G) \rtimes A_m$, $H_3 \cong W_n(3)$, and exact orders $\|R_V\|$ and $\|R\|$. | Lean proof assuming Jones 2014 (CFSG) Atomic citation hypothesis JonesCycleTheorem (Jones 2014, Bull. Aust. Math. Soc. 89(1), 159-165 / arXiv:1209.5169v1, Theorem 1.2 and Corollary 1.3; CFSG). | none named |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2027-01-02-v5 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2027-01-02-v7 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `f8650ddd5d7263057ab52b7560842c90c008b9f8621f509252b9f4537d980924`; of this copy: `6d33c808c1bfa573643d7548bc66895aff086c9ff9aa30aa7f9df8ec87879cdd`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
