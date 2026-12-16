-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelHeights.Defs
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Valuation.Basic

/-! # The determinant of conjugate logarithmic differentials

Order rows and columns by their basis and differential indices. In this
order the same embedding matrix appears once per differential index. -/

public section

namespace RelHeights

open scoped Matrix

theorem thm6_det_factor_proof {R : Type*} [CommRing R] (m n : ℕ)
    (C : Matrix (Fin m × Fin n) (Fin m × Fin n) R) (U : Matrix (Fin m) (Fin m) R) :
    (C * Matrix.blockDiagonal (fun _ : Fin n => Uᵀ)).det = C.det * U.det ^ n := by
  rw [Matrix.det_mul, Matrix.det_blockDiagonal]
  simp

theorem thm6_trace_pairing_proof {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L]
    [Algebra K E] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : Module.Basis ι K L) (e : ι ≃ (L →ₐ[K] E)) :
    (Algebra.traceMatrix K u).map (algebraMap K E) =
        Algebra.embeddingsMatrixReindex K E u e * (Algebra.embeddingsMatrixReindex K E u e)ᵀ ∧
      algebraMap K E (Algebra.discr K u) = (Algebra.embeddingsMatrixReindex K E u e).det ^ 2 := by
  exact ⟨Algebra.traceMatrix_eq_embeddingsMatrixReindex_mul_trans K E u e,
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K E u e⟩

theorem thm6_order_formula_proof {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation R Γ₀) (m n : ℕ) (C : Matrix (Fin m × Fin n) (Fin m × Fin n) R)
    (U : Matrix (Fin m) (Fin m) R) (Disc : R) (hU : U.det ^ 2 = Disc) :
    v (C * Matrix.blockDiagonal (fun _ : Fin n => Uᵀ)).det ^ 2 = v C.det ^ 2 * v Disc ^ n := by
  rw [thm6_det_factor_proof, map_mul, map_pow, mul_pow, ← hU, map_pow,
    ← pow_mul, ← pow_mul, Nat.mul_comm n 2]

/-- Expanding each column in the integral basis before applying an embedding
gives the block product, with no determinant or factorization assumption. -/
theorem thm6_conjugate_discr_proof {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L]
    [Algebra K E] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed E]
    (m n : ℕ) (u : Module.Basis (Fin m) K L) (e : Fin m ≃ (L →ₐ[K] E))
    (C : Matrix (Fin m × Fin n) (Fin m × Fin n) E) :
    (Matrix.of fun row col : Fin m × Fin n =>
      ∑ j, C row (j, col.2) * e col.1 (u j)).det ^ 2 =
      C.det ^ 2 * (algebraMap K E (Algebra.discr K u)) ^ n := by
  let U := (Algebra.embeddingsMatrixReindex K E u e)ᵀ
  have factor : (Matrix.of fun row col : Fin m × Fin n =>
      ∑ j, C row (j, col.2) * e col.1 (u j)) =
      C * Matrix.blockDiagonal (fun _ : Fin n => Uᵀ) := by
    ext row col
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
      U, Algebra.embeddingsMatrixReindex]
  rw [factor, thm6_det_factor_proof, mul_pow, (thm6_trace_pairing_proof u e).2]
  dsimp [U]
  rw [Matrix.det_transpose, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]

end RelHeights
