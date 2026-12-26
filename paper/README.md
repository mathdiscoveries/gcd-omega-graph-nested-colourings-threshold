# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact replay for Draft 4 of the gcd-Omega nested-colourings manuscript. | Sections 3, 4 | 1 s |
| `paper/figures/make_figures.py` | Generate all 4 publication-grade 300-DPI figures for gcd-omega-graph-nested-colourings-threshold Draft 3. | not named in the text | 3 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output, with the records that are named below. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

## Records that are not here as they were

A program below also reads records of how the paper was made. We do not publish them as they are. The program was run with them, ended without an error and gave its recorded output; with the files of this folder alone it stops where it reads them.

- `compute.py` reads `lean-inputs/lean-receipt.json`, of which the copy here differs, see Checksums
- `compute.py` reads `lean-inputs/lean-fidelity.json`, of which the copy here differs, see Checksums

These files belong to the edition 2026-12-25-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `lean-inputs/lean-fidelity.json`: the record as the Lean package here holds it. SHA-256 of the original: `7639e2bdd8f9218dcbfea47705e5b033f384f3c4b7cfcf0f1136babd8288415e`; of this copy: `4f5e63f90d371065489765dfc42468bae3ca7a9c28e85fac9bafd3e3c7256ab4`.
- `lean-inputs/lean-receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `5f4d708a66dea652ec87b3b98c4bfce6285e9b58a956c57b5c68910e2aa51ab0`; of this copy: `fcbba257bd3654e49e13548af797f8d6d50f1b92cd55ba0690656841d481f58c`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `055cfcb4296ceaae8699f526614b464273c6b57f8f439311d5522a2197df4380`; of this copy: `c7e9b4b6e74a8fdd61dd3841966e4bac0ff1c4d11f1b7f9baed5757ced73fd09`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
