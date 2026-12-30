# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact rational computations for the bank equity valuation paper. | Section 3 | 1 s |
| `paper/figures/carw_and_shock_cliff.py` | Body figure: Basel III CARW risk-density kink (Prop. 10) and pre-floor charge-off cliff (Cor. 12). | not named in the text | 2 s |
| `paper/figures/discovery_architecture.py` | Section 1 figure: discovery and proof architecture of the paper. | not named in the text | 1 s |
| `paper/figures/hero.py` | Page-1 hero figure: (k*+2)-piece Bellman ladder and 4-regime growth-kink phase diagram. | not named in the text | 1 s |
| `paper/figures/reverse_ptbv_and_rotce_cone.py` | Body figure: two-branch reverse-P/TBV non-injectivity (Thm. 9) and ROTCE ranking-inversion cone (Thm. 11). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib.

These files belong to the edition 2026-12-30-v5 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `5ea1c9ce390c9800b85b58a52f00245c44f73825517ff6695a6028fe0b9e9a76`; of this copy: `e4200a5af31c052b54b42ec82aedf515bc11d1d7a98c0d76793a7e5f6f9b1452`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
