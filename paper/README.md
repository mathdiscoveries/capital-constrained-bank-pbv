# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact rational computations for the bank equity valuation paper. | not named in the text | 1 s |
| `paper/figures/carw_and_shock_cliff.py` | Body figure: Basel III CARW risk-density kink (Prop. | not named in the text | 2 s |
| `paper/figures/discovery_architecture.py` | Section 1 figure: discovery and proof architecture of the paper. | not named in the text | 2 s |
| `paper/figures/hero.py` | Page-1 hero figure: (k*+2)-piece Bellman ladder and 4-regime growth-kink phase diagram. | not named in the text | 2 s |
| `paper/figures/reverse_ptbv_and_rotce_cone.py` | Body figure: two-branch reverse-P/TBV non-injectivity (Thm. | not named in the text | 2 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

These files belong to the edition 2026-12-17-v3 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `5ea1c9ce390c9800b85b58a52f00245c44f73825517ff6695a6028fe0b9e9a76`; of this copy: `e4200a5af31c052b54b42ec82aedf515bc11d1d7a98c0d76793a7e5f6f9b1452`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
