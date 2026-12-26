# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic zero-dependency exact permutation-group verification for cubic maps. | Sections 1, 4, 5, 6, 7 | 20 s |
| `paper/figures/make_fig_architecture.py` | Generate Section 1 Discovery & Proof Architecture figure (PDF + PNG). | not named in the text | 2 s |
| `paper/figures/make_fig_three_face.py` | Generate Section 5 three-face bipartite matching & non-monotone extrema figure. | not named in the text | 1 s |
| `paper/figures/make_hero_rubik_covering.py` | Generate Page-1 wide hero graphic (3.62:1) for oriented cubic map Rubik groups. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

These files belong to the edition 2026-12-22-v3 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `f8650ddd5d7263057ab52b7560842c90c008b9f8621f509252b9f4537d980924`; of this copy: `6d33c808c1bfa573643d7548bc66895aff086c9ff9aa30aa7f9df8ec87879cdd`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
