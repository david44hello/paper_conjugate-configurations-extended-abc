# What to read

This folder proves in Lean 4 selected steps of the proofs of Theorems 4, 6 and 8, Propositions E.2 and E.3, Section A.8 and Appendix B, stated with Lean's mathematical library (Mathlib). Theorems 1–8 themselves, as height inequalities, are not formalized here: they rest on the field-uniform comparison inputs of [W, V, ACH], on heights of points of unbounded degree over number fields, on logarithmic differentials and toroidal resolutions of smooth projective pairs, and on the transport lemmas of Appendix A, which this development does not build. The rows below are the explicit algebraic, combinatorial and real-analytic steps of those proofs.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The definitions are in [RelHeights/Defs.lean](RelHeights/Defs.lean) and the statements in [RelHeights/Paper/Statements.lean](RelHeights/Paper/Statements.lean).

## Proved

Each summary below inherits every hypothesis of its Lean theorem; the statements in [RelHeights/Paper/Statements.lean](RelHeights/Paper/Statements.lean) are the exact claims. Here E(a) is the weight (5.4) of a list a = (a_1, …, a_s) of integers, and c_j is the sequence of (C.1).

Theorem 8, the weight E(a) (Section 5.3 and Appendix C.3):

- `thm8_c_recursion`: c_1 = a_1 and c_j = max(a_j, c_{j−1} + 1).
- `thm8_E_binom` (C.1): E(a) = binom(s, 2) − ∑_j (c_j − a_j), for every list of integers.
- `thm8_E_shift`, `thm8_E_bounds`, `thm8_E_scale`: E(a) is unchanged by a uniform shift; for a sorted list, 0 ≤ E(a) ≤ binom(s, 2), and E(a) ≤ E(qa) for every integer q ≥ 1.
- `thm8_E_superadditive`: for a sorted list and any partition of its positions into sorted sublists, the sum of the weights of the sublists is at most E(a).
- `thm8_E_ramification`: e·E(a) ≤ E(ea) + C_n(e − 1) for a list of length n, C_n = binom(n, 2) and every integer e ≥ 1.
- `thm8_distinct_exponents`: if e_1, …, e_s are distinct integers with e_j ≥ a_j for a sorted list a, then ∑_j e_j ≥ ∑_j c_j.
- `thm8_normal_order_group`: for power series g_1, …, g_s over a commutative ring with ord g_j ≥ a_j (a sorted) and δ = u d/du, every coefficient of det(δ^i g_j)_{0 ≤ i < s} below ∑_j a_j + binom(s, 2) − E(a) vanishes.
- `thm8_normal_order_blocks`: the same with the rows split into groups (the Laplace expansion along the groups in Step 3): row i applies δ^{d_i} to the series of its group, and every coefficient below ∑_j a_j + ∑_c binom(s_c, 2) − E(a) vanishes, where s_c is the size of group c.
- `thm8_step4_cost` (Step 4): W(e_w − 1) + A − q·max(0, A − E(a)) ≤ W(e_w − 1) + E(qa) for a sorted list and q ≥ 1.
- `thm8_E_single_positive`: for a = (0, …, 0, t) of length n ≥ 1 with t ≥ 0, E(a) = min(t, n − 1).

Theorem 6, the whole determinant (Section 4.4):

- `thm6_det_factor`: det(C · diag(Uᵗ, …, Uᵗ)) = det C · (det U)^n, with n diagonal blocks, over any commutative ring.
- `thm6_trace_pairing`: for a finite separable field extension L/K with a basis u and its embeddings into an algebraically closed field, UᵗU is the trace-pairing matrix (Tr(u_i u_j)), and (det U)² is the discriminant of u.
- `thm6_conjugate_discr`: for the matrix Φ written entrywise from C and the conjugates of the basis u, (det Φ)² = (det C)² · Disc(u)^n.
- `thm6_order_formula`: if (det U)² = Disc, then for every valuation v, v(det Φ)² = v(det C)² · v(Disc)^n; this is q_v = ord_v(det C) + (n/2)·d_v without division.
- `thm6_local_inequality` (4.9) and `thm6_local_to_global`: b_v − q_v ≤ a_v + (1 − n/2)·d_v, and its sum with weights ω_v ≥ 0 over a finite set of places.

Theorem 4 (Section 3.3):

- `thm4_local_bound`: 1 − q_I ≤ ∑_{i ∈ I} (1 − 1/e_i + d_i/e_i) for ramification indices e_i ≥ 1 and marks d_i ∈ {0, 1}.
- `thm4_slope_division`: if ℓh ≤ ℓR + min(ℓ, m/2)Δ + err with ℓ > 0, then h ≤ R + min(1, m/(2ℓ))Δ + err/ℓ.

Appendices A, B and E:

- `appE_table_ratio` (Table 2): every family satisfies a/b ≤ 3/7.
- `appE_alternating`, `appE_sum_rpow_le`, `appE_galois_absorb` (Proposition E.3): n ≪ (n!/2)^{3/7} for n ≥ 5; ∑_j x_j^c ≪_c (∏_j x_j)^c for x_j ≥ 2 and c > 0; (1 + log(2D) + D^{3/14})² ≪ D^{3/7} for D ≥ 1.
- `appE_fixed_point_average` (Proposition E.2): if every nonidentity element of a finite group J acting on d letters fixes at most d/2 of them, then 1 − #orbits/d ≥ (1/2)(1 − 1/|J|).
- `abelian_half_characters` (Section A.8): the elements outside a proper subgroup make up at least half of a finite group.
- `endpoint_double_root` (Section B.1): over the rationals, X^m − T_0(X − 1) and its derivative vanish at m/(m − 1), where T_0 = m^m/(m − 1)^{m−1}.
- `optimality_eta_eps` (Section B.2): for β < 1 − n/2 and b ≥ 1 there are η, ε > 0 with ε + max(2β, 2β(1 − η/b)) < 2 − n.

## Taken as given

No row assumes a cited theorem as an axiom. The following geometric inputs of the paper appear as explicit hypotheses of the rows that use them:

- `thm4_local_bound` takes q_I ≥ 0, q_I ≥ 1 when no label is marked and every e_i = 1, and q_I ≥ 1/e when no label is marked and a single index has e_i = e > 1.
- `thm6_local_inequality` and `thm6_local_to_global` take the residue fact of Section 3.2(i): if a_v = d_v = 0 and b_v = 1, then ord_v(det C) ≥ 1.

## Not formalized

Theorems 1–8 as height inequalities; the field costs Z(k) of Theorem 2 and the specializations (2.3); Remark 2.1; the lattice estimate of Section A.2; Lemmas A.1–A.3; the base-change inequality of Section 1.1; the relative Autissier inequality of Section C.2; the orbifold, moving-form and generalized Fermat results of Section 6 and Appendix D; Lemma E.1, the Pálfy–Wolf bound and Hilbert's different formula in Proposition E.2, and the classification of finite simple groups and the degree tables [GMPS] in Proposition E.3; the families of Section B.1 (Eisenstein, Hensel and discriminant valuations, reduction modulo l) and the constructions of Section B.2; and the selection of rows by tangential multi-index in Step 3 of Appendix C.3.

## Where Lean takes another route

Positions in lists are numbered from 0: Lean position i is position i + 1 in the paper, so the index term i − 1 of (5.4) is i in Lean. The sequence c is defined by its closed form, and the paper's recursion is the theorem `thm8_c_recursion`. The weight of a sublist (`EwOn`) numbers each element by its position inside the sublist. `thm6_trace_pairing` is stated for one finite separable field extension rather than for the product of local rings over k_v used in the paper. `thm6_order_formula` is stated multiplicatively, for any valuation, without dividing d_v by 2. `thm8_normal_order_blocks` allows arbitrary orders d_i in each group; the paper uses the successive orders 0, …, s_c − 1. Its proof counts distinct exponents within each group directly against the full weight E(a), without the superadditivity of E used in the paper. `thm8_distinct_exponents` states the sum bound; its proof also proves the paper's pointwise bound (the j-th smallest exponent is at least c_j) as a helper lemma. `appE_sum_rpow_le` is stated for real numbers x_j ≥ 2, which includes the integers of the paper.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the theorems of `RelHeights/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. It does not check that the statements match the paper; this guide and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) do that.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- Starting with an empty project build directory and the pinned Mathlib dependencies, `bash scripts/check.sh` passed. Lean reported exactly `propext`, `Classical.choice` and `Quot.sound` for each of the 28 mapped declarations. The separate `PrintAxioms.lean` run agreed.
- Lean’s `leanchecker` accepted all seven modules containing declarations. The root module only imports other modules. The full export included all 154 requested project declarations and contained 32,217 declaration records with dependencies.
- All seven checker runs on the full export passed. These used Lean’s default and paranoid kernels, lean4lean, con-leche and con-ron in verified mode, the bundled NanoDa and NanoDa 0.4.32. The two NanoDa runs reported no type-checking errors. Both also reported “Unable to print axioms” in the pretty-printer. Lean printed the axiom lists independently.
- Both `lake comparator` and `lake comparator --paranoid` accepted all 28 targets with NanoDa 0.4.32. The paranoid run used the same hash-checked challenge and solution exports as the standard run.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
