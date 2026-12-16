# Lean proofs: steps of the proofs of "Conjugate Configurations Flip the Discriminant Penalty Negative and Unlock Exception-Free Extended abc"

This folder proves in Lean 4 selected steps of the paper's proofs, stated with Lean's mathematical library: for Theorem 8, the weight E(a) of a sorted list of valuation orders with its closed form (C.1), its shift invariance, bounds, scaling and ramification inequalities, its superadditivity on partitions into sorted sublists, the distinct-exponent bound, and the order bound for the determinant of Euler derivatives of power series, for one group and for all groups; for Theorem 6, the factorization of the determinant of conjugate logarithmic differentials into the determinant of C and a power of the discriminant, and the local inequality (4.9) with its weighted sum; for Theorem 4, the local determinant bound and the slope min(1, m/(2ℓ)); the numerical steps of Propositions E.2 and E.3 (Table 2, the alternating and summation estimates, and the averaging of fixed points); the character count of Section A.8; and two steps of the sharpness arguments in Appendix B. Every theorem is proved from Lean's standard axioms, with its hypotheses stated in full. Theorems 1–8 themselves, as height inequalities, are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 28 distinct declarations across 28 mapped rows (16 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
