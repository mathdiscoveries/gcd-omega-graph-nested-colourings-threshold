# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact replay for the gcd-Omega nested-colourings manuscript. | Sections 3, 4 | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output, with the records that are named below. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

## Records that are not here as they were

A program below also reads records of how the paper was made. We do not publish them as they are. The program was run with them, ended without an error and gave its recorded output; with the files of this folder alone it stops where it reads them. That stop is expected and no sign of a damaged file: `SHA256SUMS` shows whether the files here are whole.

- `compute.py` reads `lean-inputs/lean-receipt.json`, of which the copy here differs, see Checksums
- `compute.py` reads `lean-inputs/lean-fidelity.json`, of which the copy here differs, see Checksums

These files belong to the edition 2027-01-01-v11 of the paper.
<!-- edition folder 2027-01-01-v11 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `lean-inputs/lean-fidelity.json`: the record as the Lean package here holds it. SHA-256 of the original: `7639e2bdd8f9218dcbfea47705e5b033f384f3c4b7cfcf0f1136babd8288415e`; of this copy: `2cfa91b122fc58cbbfdf8116e50080625ae584081ad29a5533d586a7efd6df07`.
- `lean-inputs/lean-receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `5f4d708a66dea652ec87b3b98c4bfce6285e9b58a956c57b5c68910e2aa51ab0`; of this copy: `e749a8531d44bc00aea22df632360e98f4842b98ac7578eb4dd6f5d715397bd9`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `055cfcb4296ceaae8699f526614b464273c6b57f8f439311d5522a2197df4380`; of this copy: `c7e9b4b6e74a8fdd61dd3841966e4bac0ff1c4d11f1b7f9baed5757ced73fd09`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
