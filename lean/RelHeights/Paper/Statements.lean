-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelHeights.Defs
public import RelHeights.Proofs.Radical
public import RelHeights.Proofs.NormalOrder
public import RelHeights.Proofs.Elementary
public import RelHeights.Proofs.Conjugates
public import RelHeights.Proofs.AppE
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Statements

One theorem per formalized step of the paper *Conjugate Configurations Flip the Discriminant
Penalty Negative and Unlock Exception-Free Extended abc* (Dave Goel).
Each docstring names the place in the paper by section and label. Heights, varieties, number
fields with their places, and the comparison inputs of the main theorems are not formalized;
these rows are the explicit algebraic, combinatorial and real-analytic steps of the proofs.
-/

@[expose] public section

open Finset Polynomial Matrix

namespace RelHeights

/-! ## Theorem 4 (Section 3.3, `thm:4`) -/

/-- Proof of Theorem 4, the local claim `1 - q_I ≤ ∑_{i ∈ I} (1 - 1/e_i + d_i/e_i)`.
Here `e_i ≥ 1` are ramification indices and `d_i ∈ {0, 1}` mark labels meeting
`{0, 1, ∞}`. The geometric inputs of the paper enter as hypotheses: `q_I ≥ 0`;
`q_I ≥ 1` when no label is marked and every `e_i = 1`; and `q_I ≥ 1/e` when no label is
marked and a single index has `e_i = e > 1`. -/
theorem thm4_local_bound {ι : Type*} (I : Finset ι) (e d : ι → ℕ) (q : ℝ)
    (he : ∀ i ∈ I, 1 ≤ e i) (hd : ∀ i ∈ I, d i ≤ 1) (hq : 0 ≤ q)
    (hunram : (∀ i ∈ I, d i = 0) → (∀ i ∈ I, e i = 1) → 1 ≤ q)
    (hone : ∀ i₀ ∈ I, (∀ i ∈ I, d i = 0) → (∀ i ∈ I, i ≠ i₀ → e i = 1) → 2 ≤ e i₀ →
      1 / (e i₀ : ℝ) ≤ q) :
    1 - q ≤ ∑ i ∈ I, (1 - 1 / (e i : ℝ) + (d i : ℝ) / (e i : ℝ)) :=
  thm4_local_bound_proof I e d q he hd hq hunram hone

/-- Proof of Theorem 4, last step: from
`ℓ h(x) ≤ ℓ R_F(x) + min(ℓ, m/2) Δ + (error)`, dividing by `ℓ > 0` gives the slope
`β(m, ℓ) = min(1, m/(2ℓ))` on `Δ` (Figure `fig:line-fermat`). -/
theorem thm4_slope_division (ℓ m h R Δ err : ℝ) (hℓ : 0 < ℓ)
    (H : ℓ * h ≤ ℓ * R + min ℓ (m / 2) * Δ + err) :
    h ≤ R + min 1 (m / (2 * ℓ)) * Δ + err / ℓ :=
  thm4_slope_division_proof ℓ m h R Δ err hℓ H

/-! ## Theorem 6 (Section 4.4, `sec:whole-det`) -/

/-- Proof of Theorem 6: the `mn × mn` matrix `Φ = C · diag(Uᵗ, …, Uᵗ)`, with the block
`Uᵗ` repeated `n` times, has `det Φ = det C · (det U)ⁿ`. -/
theorem thm6_det_factor {R : Type*} [CommRing R] (m n : ℕ)
    (C : Matrix (Fin m × Fin n) (Fin m × Fin n) R) (U : Matrix (Fin m) (Fin m) R) :
    (C * Matrix.blockDiagonal (fun _ : Fin n => Uᵀ)).det = C.det * U.det ^ n :=
  thm6_det_factor_proof m n C U

/-- Proof of Theorem 6: for an embedding matrix `U = (τ_i(u_j))` of a basis `u`, the product
`UᵗU` is the trace-pairing matrix `(Tr(u_i u_j))`, so `(det U)²` is the discriminant.
Stated for a finite separable field extension `L/K` with embeddings into an algebraically
closed field `E`; Mathlib's matrix `embeddingsMatrixReindex K E u e` has entries
`(i, j) ↦ e j (u i)`, i.e. it is the paper's `Uᵗ`. -/
theorem thm6_trace_pairing {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L]
    [Algebra K E] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : Module.Basis ι K L) (e : ι ≃ (L →ₐ[K] E)) :
    (Algebra.traceMatrix K u).map (algebraMap K E) =
        Algebra.embeddingsMatrixReindex K E u e * (Algebra.embeddingsMatrixReindex K E u e)ᵀ ∧
      algebraMap K E (Algebra.discr K u) = (Algebra.embeddingsMatrixReindex K E u e).det ^ 2 :=
  thm6_trace_pairing_proof u e

/-- Proof of Theorem 6, the conjugate determinant: for an embedding matrix `U = (τ_i(u_j))`
of a basis `u` of `L/K` and any `C`, the matrix `Φ = C · diag(Uᵗ, …, Uᵗ)` (`n` blocks), written
entrywise, satisfies `(det Φ)² = (det C)² · Disc(u)ⁿ`. This is the source of the factor
`(Disc(F/k))^{n/2}` in `q_v = ord_v(det C) + (n/2) d_v`. -/
theorem thm6_conjugate_discr {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L]
    [Algebra K E] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed E]
    (m n : ℕ) (u : Module.Basis (Fin m) K L) (e : Fin m ≃ (L →ₐ[K] E))
    (C : Matrix (Fin m × Fin n) (Fin m × Fin n) E) :
    (Matrix.of fun row col : Fin m × Fin n =>
      ∑ j, C row (j, col.2) * e col.1 (u j)).det ^ 2 =
      C.det ^ 2 * (algebraMap K E (Algebra.discr K u)) ^ n :=
  thm6_conjugate_discr_proof m n u e C

/-- Proof of Theorem 6: the order formula `q_v = ord_v(det C) + (n/2) d_v`, where
`d_v = ord_v(Disc)` and `(det U)² = Disc`. Stated without division, for any valuation `v`
(written multiplicatively): `v(det Φ)² = v(det C)² · v(Disc)ⁿ`. -/
theorem thm6_order_formula {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation R Γ₀) (m n : ℕ) (C : Matrix (Fin m × Fin n) (Fin m × Fin n) R)
    (U : Matrix (Fin m) (Fin m) R) (Disc : R) (hU : U.det ^ 2 = Disc) :
    v (C * Matrix.blockDiagonal (fun _ : Fin n => Uᵀ)).det ^ 2 = v C.det ^ 2 * v Disc ^ n :=
  thm6_order_formula_proof v m n C U Disc hU

/-- Proof of Theorem 6, display (4.9) `whole-det-local`: `b_v - q_v ≤ a_v + (1 - n/2) d_v`,
where `q_v = ord_v(det C) + (n/2) d_v`, `b_v ∈ {0, 1}`, `a_v, d_v, ord_v(det C) ≥ 0`.
The geometric input of the paper (a zero row of `C` modulo `v`) enters as the hypothesis:
if `a_v = d_v = 0` and `b_v = 1`, then `ord_v(det C) ≥ 1`. -/
theorem thm6_local_inequality (n a d b oC : ℕ) (hb : b ≤ 1)
    (hres : a = 0 → d = 0 → b = 1 → 1 ≤ oC) :
    (b : ℝ) - ((oC : ℝ) + (n : ℝ) / 2 * d) ≤ a + (1 - (n : ℝ) / 2) * d :=
  thm6_local_inequality_proof n a d b oC hb hres

/-- Proof of Theorem 6: the weighted sum of (4.9). Multiplying the local
inequality by weights `ω_v ≥ 0` and summing over a finite set of places gives the inequality
of finite weighted sums below. (Heights and the application of Theorem 3 are not formalized.) -/
theorem thm6_local_to_global {V : Type*} (S : Finset V) (ω : V → ℝ) (n : ℕ)
    (a d b oC : V → ℕ) (hω : ∀ v ∈ S, 0 ≤ ω v) (hb : ∀ v ∈ S, b v ≤ 1)
    (hres : ∀ v ∈ S, a v = 0 → d v = 0 → b v = 1 → 1 ≤ oC v) :
    ∑ v ∈ S, ω v * ((b v : ℝ) - ((oC v : ℝ) + (n : ℝ) / 2 * d v)) ≤
      ∑ v ∈ S, ω v * ((a v : ℝ) + (1 - (n : ℝ) / 2) * d v) :=
  thm6_local_to_global_proof S ω n a d b oC hω hb hres

/-! ## Theorem 8 (Section 5.3 and Appendix C.3, `thm:8`) -/

/-- Appendix C.3, Step 1: the sequence `c` satisfies the recursion `c_1 = a_1`,
`c_j = max(a_j, c_{j-1} + 1)` that defines it in the paper. -/
theorem thm8_c_recursion {s : ℕ} (a : Fin s → ℤ) :
    (∀ h : 0 < s, cSeq a ⟨0, h⟩ = a ⟨0, h⟩) ∧
      ∀ (j : ℕ) (h : j + 1 < s),
        cSeq a ⟨j + 1, h⟩ = max (a ⟨j + 1, h⟩) (cSeq a ⟨j, Nat.lt_of_succ_lt h⟩ + 1) :=
  thm8_c_recursion_proof a

/-- Appendix C.3, display (C.1) `E-binom`: `E(a) = binom(s, 2) - ∑_j (c_j - a_j)`. -/
theorem thm8_E_binom {s : ℕ} (a : Fin s → ℤ) :
    Ew a = (s.choose 2 : ℤ) - ∑ j, (cSeq a j - a j) :=
  thm8_E_binom_proof a

/-- Appendix C.3, Step 1: `E(a)` is invariant under uniform shifts `a_j ↦ a_j + t`. -/
theorem thm8_E_shift {s : ℕ} (a : Fin s → ℤ) (t : ℤ) :
    Ew (fun j => a j + t) = Ew a :=
  thm8_E_shift_proof a t

/-- Appendix C.3, Step 1: for a sorted list, `0 ≤ E(a) ≤ binom(s, 2)`. -/
theorem thm8_E_bounds {s : ℕ} (a : Fin s → ℤ) (ha : Monotone a) :
    0 ≤ Ew a ∧ Ew a ≤ (s.choose 2 : ℤ) :=
  thm8_E_bounds_proof a ha

/-- Appendix C.3, Step 1: for a sorted list, `E(a)` does not decrease when `a` is multiplied
by an integer `q ≥ 1`. -/
theorem thm8_E_scale {s : ℕ} (a : Fin s → ℤ) (ha : Monotone a) (q : ℤ) (hq : 1 ≤ q) :
    Ew a ≤ Ew (fun j => q * a j) :=
  thm8_E_scale_proof a ha q hq

/-- Appendix C.3, Step 1: `E` is superadditive on partitions of a sorted list into sorted
sublists, `E(a) ≥ ∑_α E(a^{(α)})`. -/
theorem thm8_E_superadditive {s : ℕ} (a : Fin s → ℤ) (ha : Monotone a)
    (P : Finpartition (univ : Finset (Fin s))) :
    ∑ S ∈ P.parts, EwOn a S ≤ Ew a :=
  thm8_E_superadditive_proof a ha P

/-- Appendix C.3, Step 1: under ramification of index `e ≥ 1` the orders are multiplied by
`e`, and `E(e a) + C_n (e - 1) ≥ e E(a)` with `C_n = binom(n, 2)`. -/
theorem thm8_E_ramification {n : ℕ} (a : Fin n → ℤ) (e : ℤ) (he : 1 ≤ e) :
    e * Ew a ≤ Ew (fun j => e * a j) + (n.choose 2 : ℤ) * (e - 1) :=
  thm8_E_ramification_proof a e he

/-- Appendix C.3, Step 3, the sum bound: if the exponents `e_1, …, e_s` are distinct
integers with `e_j ≥ a_j` for a sorted list `a`, then `∑_j e_j ≥ ∑_j c_j`. (The paper proves
this via the pointwise bound "the `j`-th smallest exponent is at least `c_j`"; only the sum
is stated here.) -/
theorem thm8_distinct_exponents {s : ℕ} (a : Fin s → ℤ) (ha : Monotone a) (e : Fin s → ℤ)
    (he : Function.Injective e) (hae : ∀ j, a j ≤ e j) :
    ∑ j, cSeq a j ≤ ∑ j, e j :=
  thm8_distinct_exponents_proof a ha e he hae

/-- Appendix C.3, Step 3, the group determinant: let `δ = u ∂_u` act on power series
`g_1, …, g_s` with `ord_u(g_j) ≥ a_j` for a sorted list `a`. Then every coefficient of
`det(δ^i g_j)_{0 ≤ i < s, 1 ≤ j ≤ s}` below `∑_j c_j = ∑_j a_j + binom(s, 2) - E(a)`
vanishes, i.e. `ord_u det(δ^i g_j) ≥ ∑_j a_j + binom(s, 2) - E(a)`. -/
theorem thm8_normal_order_group {s : ℕ} {R : Type*} [CommRing R]
    (g : Fin s → PowerSeries R) (a : Fin s → ℤ) (ha : Monotone a)
    (hg : ∀ (j : Fin s) (l : ℕ), (l : ℤ) < a j → PowerSeries.coeff l (g j) = 0)
    (t : ℕ) (ht : (t : ℤ) + Ew a < (∑ j, a j) + (s.choose 2 : ℤ)) :
    PowerSeries.coeff t (Matrix.of fun i j : Fin s =>
      (fun f : PowerSeries R => PowerSeries.X * PowerSeries.derivative f)^[i.val] (g j)).det = 0 :=
  thm8_normal_order_group_proof g a ha hg t ht

/-- Appendix C.3, Step 3, all groups (Laplace expansion along the groups): rows are
partitioned into groups by `color`, row `i` applies `δ^{d_i}` (`δ = u ∂_u`) to the column
series `g_{color i, j}` of its group, and `ord_u(g_{c,j}) ≥ a_j` for a sorted list `a`. Then every
coefficient of the determinant below `∑_j a_j + ∑_c binom(s_c, 2) - E(a)` vanishes, where `s_c`
is the size of group `c`. (In the paper each group uses the successive orders `0, …, s_c - 1`;
here the orders `d_i` are arbitrary.) -/
theorem thm8_normal_order_blocks {s : ℕ} {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    (color : Fin s → κ) (d : Fin s → ℕ) (g : κ → Fin s → PowerSeries R)
    (a : Fin s → ℤ) (ha : Monotone a)
    (hg : ∀ (c : κ) (j : Fin s) (l : ℕ), (l : ℤ) < a j → PowerSeries.coeff l (g c j) = 0)
    (t : ℕ) (ht : (t : ℤ) + Ew a <
      (∑ j, a j) + ∑ c : κ, ((Finset.univ.filter (fun i => color i = c)).card.choose 2 : ℤ)) :
    PowerSeries.coeff t (Matrix.of fun i j : Fin s =>
      (fun f : PowerSeries R => PowerSeries.X * PowerSeries.derivative f)^[d i] (g (color i) j)).det = 0 :=
  thm8_normal_order_blocks_proof color d g a ha hg t ht

/-- Appendix C.3, Step 4: the local cost bound
`W(e_w - 1) + A - q max(0, A - E(a)) ≤ W(e_w - 1) + E(q a)` for a contact of order `q ≥ 1`. -/
theorem thm8_step4_cost {n : ℕ} (a : Fin n → ℤ) (ha : Monotone a) (W ew A q : ℤ)
    (hq : 1 ≤ q) :
    W * (ew - 1) + A - q * max 0 (A - Ew a) ≤ W * (ew - 1) + Ew (fun j => q * a j) :=
  thm8_step4_cost_proof a ha W ew A q hq

/-- Section 5.3, after Theorem 8: at a prime with a single positive order `t`,
`a = (0, …, 0, t)`, one has `E(a) = min(t, n - 1)`. -/
theorem thm8_E_single_positive (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (ht : 0 ≤ t) :
    Ew (fun j : Fin n => if (j : ℕ) = n - 1 then t else 0) = min t ((n : ℤ) - 1) :=
  thm8_E_single_positive_proof n hn t ht

/-! ## Appendix E (`app:tower-bounds`) and Section A.8 (`sec:cyclic-steps`) -/

/-- Proof of Proposition E.3 (`prop:galois-cost`), Table 2 (`tab:simple-groups`): every family
satisfies `a/b ≤ 3/7`. Rows: `PSL_j` (`j ≥ 2`), `PSU_j` (`j ≥ 3`), symplectic `2j` and odd
orthogonal `2j+1` (`j ≥ 1`), even orthogonal `2j` (`j ≥ 4`), and the ten exceptional and
twisted families `G₂, F₄, E₆, ²E₆, E₇, E₈, ³D₄, ²B₂, ²G₂, ²F₄`. -/
theorem appE_table_ratio :
    (∀ j : ℕ, 2 ≤ j → ((j : ℚ) - 1) / ((j : ℚ) ^ 2 - 1) ≤ 3 / 7) ∧
    (∀ j : ℕ, 3 ≤ j → (2 * (j : ℚ) - 3) / ((j : ℚ) ^ 2 - 1) ≤ 3 / 7) ∧
    (∀ j : ℕ, 1 ≤ j → (2 * (j : ℚ) - 1) / (2 * (j : ℚ) ^ 2 + j) ≤ 3 / 7) ∧
    (∀ j : ℕ, 4 ≤ j → (2 * (j : ℚ) - 2) / (2 * (j : ℚ) ^ 2 - j) ≤ 3 / 7) ∧
    (∀ p ∈ ([(5, 14), (15, 52), (16, 78), (21, 78), (27, 133), (57, 248),
        (9, 28), (2, 5), (3, 7), (10, 26)] : List (ℚ × ℚ)), p.1 / p.2 ≤ 3 / 7) :=
  appE_table_ratio_proof

/-- Proof of Proposition E.3 (`prop:galois-cost`): alternating groups act on `n` letters, and
`n ≪ (n!/2)^{3/7}` (for `n ≥ 5`, where `A_n` is simple). -/
theorem appE_alternating :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 5 ≤ n →
      (n : ℝ) ≤ C * ((n.factorial : ℝ) / 2) ^ ((3 : ℝ) / 7) :=
  appE_alternating_proof

/-- Proof of Proposition E.3 (`prop:galois-cost`): `∑_j x_j^c ≪_c (∏_j x_j)^c` for real numbers
`x_j ≥ 2` and fixed `c > 0` (the paper uses integers `x_j ≥ 2`). -/
theorem appE_sum_rpow_le (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, ∀ (S : Finset ℕ) (x : ℕ → ℝ), (∀ j ∈ S, 2 ≤ x j) →
      ∑ j ∈ S, x j ^ c ≤ K * (∏ j ∈ S, x j) ^ c :=
  appE_sum_rpow_le_proof c hc

/-- Proof of Proposition E.3 (`prop:galois-cost`), last step:
`(u_k + D_k^{3/14})² ≪ D_k^{3/7}` with `u_k = 1 + log(2 D_k)`. -/
theorem appE_galois_absorb :
    ∃ C : ℝ, ∀ D : ℝ, 1 ≤ D →
      (1 + Real.log (2 * D) + D ^ ((3 : ℝ) / 14)) ^ 2 ≤ C * D ^ ((3 : ℝ) / 7) :=
  appE_galois_absorb_proof

/-- Proof of Proposition E.2 (`prop:solvable-cost`): if every nonidentity element of a finite group
`J` acting on `d` letters fixes at most `d/2` letters, then averaging fixed points gives
`1 - #orbits(J)/d ≥ (1/2)(1 - 1/|J|)`. -/
theorem appE_fixed_point_average {J X : Type*} [Group J] [MulAction J X] [Finite J] [Finite X]
    (hX : 0 < Nat.card X)
    (hfix : ∀ g : J, g ≠ 1 → 2 * Nat.card (MulAction.fixedBy X g) ≤ Nat.card X) :
    (1 / 2 : ℝ) * (1 - 1 / (Nat.card J : ℝ)) ≤
      1 - (Nat.card (MulAction.orbitRel.Quotient J X) : ℝ) / (Nat.card X : ℝ) :=
  appE_fixed_point_average_proof hX hfix

/-- Proof of Theorem 2, abelian case (end of Section A.8): the elements outside a proper
subgroup make up at least half of a finite group (applied to the characters whose conductor
exponent at `p` is not maximal). -/
theorem abelian_half_characters {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hH : H ≠ ⊤) :
    Nat.card G ≤ 2 * Nat.card {g : G // g ∉ H} :=
  abelian_half_characters_proof H hH

/-! ## Sharpness (Appendix B, `app:optimality`) -/

/-- Section B.1, family (1): the rational identities behind the double-root test. With
`T_0 = m^m/(m-1)^{m-1}`, the polynomial `X^m - T_0 (X - 1)` and its first derivative both
vanish at `m/(m-1)`. (Reduction modulo `l` is not formalized.) -/
theorem endpoint_double_root (m : ℕ) (hm : 2 ≤ m) :
    (X ^ m - C ((m : ℚ) ^ m / ((m : ℚ) - 1) ^ (m - 1)) * (X - 1)).IsRoot ((m : ℚ) / ((m : ℚ) - 1)) ∧
      (derivative (X ^ m - C ((m : ℚ) ^ m / ((m : ℚ) - 1) ^ (m - 1)) * (X - 1))).IsRoot
        ((m : ℚ) / ((m : ℚ) - 1)) :=
  endpoint_double_root_proof m hm

/-- Section B.2, configuration scope: for a candidate slope `β < 1 - n/2` and `b ≥ 1` there
are `η, ε > 0` with `ε + max(2β, 2β(1 - η/b)) < 2 - n`. -/
theorem optimality_eta_eps (n b : ℕ) (hb : 1 ≤ b) (β : ℝ) (hβ : β < 1 - (n : ℝ) / 2) :
    ∃ η ε : ℝ, 0 < η ∧ 0 < ε ∧ ε + max (2 * β) (2 * β * (1 - η / b)) < 2 - n :=
  optimality_eta_eps_proof n b hb β hβ

end RelHeights
