# Cubic-residue quadruplets

Lean 4.37.0-rc2 project for [Brice Pouly’s paper](https://doi.org/10.5281/zenodo.23340847). **Partial.** The exact formula and general four-position identity are proved. The prime moments still require a twisted prime average. The [20 statements](Challenge.lean) form one proposed Palomar record. The original paper is unchanged. No submission has been made.

| Paper | Proofs | Scope |
|---|---|---|
| Theorem 1.1 | [Sectors](CubicQuadruplets/Sectors.lean), [Boundary](CubicQuadruplets/Boundary.lean), [CM](CubicQuadruplets/CM.lean), [Exact](CubicQuadruplets/Exact.lean), [Conditional](CubicQuadruplets/Conditional.lean) | Unconditional integer window count, both expressions and the twist relations |
| Theorem 1.2 | [Angle](CubicQuadruplets/Angle.lean), [Moments](CubicQuadruplets/Moments.lean), [FourthBound](CubicQuadruplets/FourthBound.lean), [PrimeLaw](CubicQuadruplets/PrimeLaw.lean) | Relative densities and all three rows for both conventions, conditional on `PrimeTwists` |
| Corollary 2.1 | [Quadratic pencil](CubicQuadruplets/Parameters.lean), [Chebyshev transport](CubicQuadruplets/Chebyshev.lean), [Mixed sum](CubicQuadruplets/Mixed.lean), [Four positions](CubicQuadruplets/Four.lean) | Unconditional, including opposite traces and the conjugate pair |
| Lemma 6.1 | [Unweight](CubicQuadruplets/Unweight.lean), [Weighted](CubicQuadruplets/Weighted.lean) | Dyadic unweighting, enumeration and degree split. The analytic input over good prime ideals remains open |
| Sections 5 and 8 | [Certificates](CubicQuadruplets/Certificates.lean), [Scan](CubicQuadruplets/Scan.lean) | Small traces, certificate theorem, symmetry and orbit labels |

See the [research log](docs/findings.md) for proof changes and obstacles, the [concordance](docs/concordance.md) for numbered statements, and [Model](CubicQuadruplets/Model.lean) for the exact hypotheses.

## Reproduce the local checks

Use the pinned Lean and Mathlib versions. The last command requires the Lean comparator and its checkers.

```sh
lake exe cache get
lake build
python3 scripts/axioms.py --check
lake comparator --paranoid --json
```

The 20 deliberate holes are confined to the independent challenge. [Solution](Solution.lean) imports the proofs through [CubicQuadruplets](CubicQuadruplets.lean). See the [declaration audit](docs/axioms.json), [validator summary](docs/validation.json), [local comparator report](docs/comparator-report.json) and [local Verso check](docs/rendering.json).

## Numerical tests

Place the pinned [release](docs/source.json) files in `release/`. The Python scripts require Python 3.11 or later with assertions enabled. The last two commands independently scan the three words by powers of a generator. They require a C++17 compiler and about 2 GiB of spare memory.

```sh
python3 scripts/check_sources.py release
python3 scripts/chebyshev.py | diff -u docs/small.json -
python3 scripts/replay.py release/cubic_quadruplets_v1_publication.zip | diff -u docs/replay.json -
c++ -O3 -std=c++17 scripts/direct.cpp -o /tmp/cubic-direct
/tmp/cubic-direct | diff -u docs/direct.csv -
```

These experiments are separate from the Lean proofs. The original article and data retain [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Apache-2.0](LICENSE) covers the software. OpenAI Codex (GPT-6) developed this formalization at the author’s request. See [NOTICE](NOTICE).
