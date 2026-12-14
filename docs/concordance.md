# Source concordance

Brice Pouly, [Cubic-residue quadruplets: elliptic formulas and arithmetic fluctuations](https://doi.org/10.5281/zenodo.23340847). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 4 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `CUBIC_QUADRUPLETS_EN.pdf`


### `cubic_quadruplets_v1_publication/paper/CUBIC_QUADRUPLETS_EN.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 3 | 168–189 | `Exact four-window formula` |
| Theorem 1.2 | 3 | 196–209 | `Moments over the actual primes` |
| Corollary 2.1 | 4 | 261–274 | `Four-position correlation; Greene--Lennon` |
| Lemma 6.1 | 9 | 726–737 | `Fixed-object twisted averages` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
