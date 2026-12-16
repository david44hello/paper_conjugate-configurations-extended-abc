# Conjugate Configurations Flip the Discriminant Penalty Negative and Unlock Exception-Free Extended abc

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1.38` (December 16, 2026)  
**Preprint (Hexagon):** [hexagon:2612.02916](https://hexagonmath.org/2612.02916)  
**Archive (Zenodo, all versions):** [doi:10.5281/zenodo.25295346](https://doi.org/10.5281/zenodo.25295346)

This repository contains the frozen manuscript (`v1.38`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Conjugate Configurations Flip the Discriminant Penalty Negative and Unlock Exception-Free Extended abc*.

## Summary

For a smooth projective `n`-fold `X` over a number field and a point `P ∈ X(F)` over an extension `F/k` of bounded degree `m` over a varying base field `k`, separating the base-field complexity `Z(k)` from the relative logarithmic root discriminant `Δ = δ_F - δ_k` yields truncated logarithmic height inequalities with optimal discriminant slope `1` outside a proper closed subset and optimal signed slope `1 - n/2` outside a proper closed subset for conjugate configurations, unlocking exception-free extended `abc` inequalities.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/goel_relative_heights_v1.38.pdf` | Frozen `v1.38` manuscript PDF (48 pages) |
| `paper/goel_relative_heights_v1.38.tex` | Public LaTeX source for `v1.38` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization companion |
| `comparator/` | Frozen statement definitions and `lake comparator` configuration (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen Lean statement digest |

## Lean 4 Verification Scope

- **Verified declarations (`25` unconditional `PROVED` + `3` `PROVED GIVEN` = `28` mapped declarations, `0` custom axioms):** Selected proof steps in Lean 4 (`v4.35.0`, checked with `lake comparator` using `nanoda 0.4.32`), including for Theorem 8 the weight formula `(C.1)`, superadditivity, and the power-series determinant bound; for Theorem 6 the basis discriminant identity and local bound `(4.9)`; and for Theorem 4 the local bound and final division giving the slope.
- **Scope boundary:** The local bounds take geometric order estimates as explicit hypotheses, and the eight height theorems themselves remain outside the formalization.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/AUDIT.md`](lean/AUDIT.md) for the complete statement map and verification details.

## How to Verify

```bash
cd lean
bash scripts/check.sh
```

## Companion Papers in This Five-Paper Series

| Paper | Title | Repository | Hexagon | Zenodo (all versions) |
| --- | --- | --- | --- | --- |
| Paper 1 | *Conjugate Configurations Flip the Discriminant Penalty Negative and Unlock Exception-Free Extended abc* | [`david44hello/paper_conjugate-configurations-extended-abc`](https://github.com/david44hello/paper_conjugate-configurations-extended-abc) | [2612.02916](https://hexagonmath.org/2612.02916) | [doi:10.5281/zenodo.25295346](https://doi.org/10.5281/zenodo.25295346) |
| Paper 2 | *Spanning Curves Break the Wronskian Barrier That Traps Universal Logarithmic Jets* | [`david44hello/paper_spanning-curves-wronskian-barrier`](https://github.com/david44hello/paper_spanning-curves-wronskian-barrier) | [2612.02917](https://hexagonmath.org/2612.02917) | [doi:10.5281/zenodo.25295348](https://doi.org/10.5281/zenodo.25295348) |
| Paper 3 | *Berkovich Trees Rule Out the Extremal Wronskian Models That Survive Every Local Test* | [`david44hello/paper_berkovich-trees-wronskian-models`](https://github.com/david44hello/paper_berkovich-trees-wronskian-models) | [2612.02920](https://hexagonmath.org/2612.02920) | [doi:10.5281/zenodo.25295355](https://doi.org/10.5281/zenodo.25295355) |
| Paper 4 | *Relative Height Laws Halve Szpiro's Generic Discriminant Slope and Unlock Asymptotic Fermat* | [`david44hello/paper_relative-szpiro-slope-asymptotic-fermat`](https://github.com/david44hello/paper_relative-szpiro-slope-asymptotic-fermat) | [2612.02922](https://hexagonmath.org/2612.02922) | [doi:10.5281/zenodo.25295362](https://doi.org/10.5281/zenodo.25295362) |
| Paper 5 | *Six-Exponential Effective abc Scale Slashed by Ten Orders of Magnitude* | [`david44hello/paper_six-exponential-effective-abc`](https://github.com/david44hello/paper_six-exponential-effective-abc) | [2612.02923](https://hexagonmath.org/2612.02923) | [doi:10.5281/zenodo.25295367](https://doi.org/10.5281/zenodo.25295367) |

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
