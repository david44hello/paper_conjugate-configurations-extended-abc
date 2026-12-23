# Conjugate Configurations Flip the Discriminant Penalty Negative and Unlock Exception-Free Extended abc

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/KTAPX.IGBQE  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25568179  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25295346  
**Hexagon:** https://hexagonmath.org/2612.02916  

## Summary

For a smooth projective `n`-fold `X` over a number field and a point `P ∈ X(F)` over an extension `F/k` of bounded degree `m` over a varying base field `k`, separating the base-field complexity `Z(k)` from the relative logarithmic root discriminant `Δ = δ_F − δ_k` yields truncated logarithmic height inequalities with optimal discriminant slope `1` outside a proper closed subset of `X` and optimal signed slope `1 − n/2` outside a proper closed subset of `Sym^m X` when `m >= 2`. By ring-change and prime-cyclic Kummer transport we establish explicit varying-base field costs, and as applications we prove two optimal subspace inequalities, an exception-free relative form of Granville's extended `abc` inequality, uniform real-weight orbifold bounds, and sharp generalized Fermat discriminant tests.

## Repository Contents

- `paper/conjugate_configurations_extended_abc_v2.pdf` — Frozen `v2` manuscript PDF (48 pages).
- `paper/conjugate_configurations_extended_abc_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1.38`](https://github.com/david44hello/paper_conjugate-configurations-extended-abc/tree/v1.38/lean), Apache License 2.0).
- Earlier release: tag [`v1.38`](https://github.com/david44hello/paper_conjugate-configurations-extended-abc/tree/v1.38).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_conjugate-configurations-extended-abc/tree/v1.38/lean (checked with `lake comparator` using `nanoda` 0.4.32). 25 of 28 checked statements are proved unconditionally (the slope division in Section 3.3, the determinant factorization, trace pairing, conjugate discriminant, and valuation order formula in Section 4.4, twelve weight-formula, superadditivity, ramification, power-series determinant, and Step 4 cost statements in Section 5.3 and Appendix C.3, and eight group-index, double-root, optimality, fixed-point, and ratio bounds in Appendices A.8, B, and E), and 3 (the local bound of Section 3.3 and the local and weighted-sum inequalities (4.9) of Section 4.4) are proved from unformalized geometric order and residue estimates of Sections 3.2–3.3 of this paper, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 1–8 as height inequalities, varying-base field costs, transport lemmas of Appendix A, toroidalizations, logarithmic differentials, orbifold/moving-form/generalized Fermat results, and cited comparison and finite-group inputs are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:18:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
