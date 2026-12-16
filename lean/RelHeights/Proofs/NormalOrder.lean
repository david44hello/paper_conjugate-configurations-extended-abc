-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelHeights.Proofs.Radical
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.PowerSeries.Derivative

open Finset PowerSeries Matrix

namespace RelHeights

public section
noncomputable section

variable {R : Type*} [CommRing R] {s : ℕ}

/-- The normal logarithmic derivative in a formal coordinate. -/
private def eulerD (f : PowerSeries R) := X * derivative f

private theorem eulerD_coeff (f : PowerSeries R) (t : ℕ) :
    coeff t (eulerD f) = (t : R) * coeff t f := by
  unfold eulerD
  cases t with
  | zero => simp
  | succ t =>
    rw [← pow_one (X : PowerSeries R), coeff_X_pow_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private theorem iterate_eulerD_coeff (f : PowerSeries R) (i t : ℕ) :
    coeff t (eulerD^[i] f) = (t : R) ^ i * coeff t f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', eulerD_coeff, ih, pow_succ', mul_assoc]

/-- Coefficient expansion of a determinant, grouping the exponents by column. -/
private theorem coeff_det_series (M : Matrix (Fin s) (Fin s) (PowerSeries R)) (t : ℕ) :
    coeff t M.det = ∑ e ∈ finsuppAntidiag univ t,
      (Matrix.of fun i j : Fin s => coeff (e j) (M i j)).det := by
  simp only [Matrix.det_apply', Matrix.of_apply, map_sum, coeff_intCast_mul, coeff_prod, mul_sum]
  rw [sum_comm]

/-- For successive normal derivatives the column scalars separate from a Vandermonde. -/
private theorem euler_det_expansion (g : Fin s → PowerSeries R) (t : ℕ) :
    coeff t (Matrix.of fun i j : Fin s => eulerD^[i.val] (g j)).det =
      ∑ e ∈ finsuppAntidiag (univ : Finset (Fin s)) t,
        (Matrix.vandermonde (fun j => (e j : R))).det * ∏ j, coeff (e j) (g j) := by
  rw [coeff_det_series]
  refine sum_congr rfl fun e _ => ?_
  rw [← Matrix.det_transpose (Matrix.vandermonde _)]
  simp only [Matrix.det_apply', Matrix.of_apply, Matrix.transpose_apply,
    Matrix.vandermonde_apply, iterate_eulerD_coeff, prod_mul_distrib, sum_mul, mul_assoc]

/-- Normal-order bound for a group of columns. Each column j vanishes to
order at least a j. Every coefficient below the indicated degree is zero. -/
theorem thm8_normal_order_group_proof {s : ℕ} {R : Type*} [CommRing R]
    (g : Fin s → PowerSeries R) (a : Fin s → ℤ) (ha : Monotone a)
    (hg : ∀ (j : Fin s) (l : ℕ), (l : ℤ) < a j → PowerSeries.coeff l (g j) = 0)
    (t : ℕ) (ht : (t : ℤ) + Ew a < (∑ j, a j) + (s.choose 2 : ℤ)) :
    PowerSeries.coeff t (Matrix.of fun i j : Fin s =>
      (fun f : PowerSeries R => PowerSeries.X * PowerSeries.derivative f)^[i.val] (g j)).det = 0 := by
  change coeff t (Matrix.of fun i j : Fin s => eulerD^[i.val] (g j)).det = 0
  rw [euler_det_expansion]
  refine sum_eq_zero fun e he => ?_
  by_cases hzero : ∃ j, (e j : ℤ) < a j
  · obtain ⟨j, hj⟩ := hzero
    rw [prod_eq_zero (mem_univ j) (hg j _ hj), mul_zero]
  push Not at hzero
  have hbad : ¬ Function.Injective e := by
    intro hinj
    have inj : Function.Injective (fun j => (e j : ℤ)) :=
      fun _ _ h => hinj (Int.ofNat_injective h)
    have h := thm8_distinct_exponents_proof a ha (fun j => (e j : ℤ)) inj hzero
    rw [← Nat.cast_sum, (mem_finsuppAntidiag.mp he).1] at h
    rw [thm8_E_binom_proof, sum_sub_distrib] at ht
    omega
  unfold Function.Injective at hbad
  push Not at hbad
  obtain ⟨i, j, heq, hne⟩ := hbad
  have hrow : (Matrix.vandermonde (fun k => (e k : R))) i =
      (Matrix.vandermonde (fun k => (e k : R))) j := by
    ext
    simp [Matrix.vandermonde_apply, heq]
  rw [Matrix.det_zero_of_row_eq hne hrow, zero_mul]

end
end

end RelHeights

open Finset Matrix

namespace RelHeights

public section

variable {s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

section Enumerate
variable {ι : Type*} [LinearOrder ι] {S : Finset ι}

private theorem position_enum {k : ℕ} (h : S.card = k) (r : Fin k) :
    (S.filter (· < S.orderEmbOfFin h r)).card = r.val := by
  have eq : S.filter (· < S.orderEmbOfFin h r) = (Iio r).image (S.orderEmbOfFin h) := by
    ext x
    simp only [mem_filter, mem_image, mem_Iio]
    constructor
    · rintro ⟨hx, hlt⟩
      have hr : x ∈ Set.range (S.orderEmbOfFin h) := by rw [range_orderEmbOfFin]; exact hx
      obtain ⟨j, hj⟩ := hr
      subst x
      exact ⟨j, (S.orderEmbOfFin h).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem S h j, (S.orderEmbOfFin h).strictMono hj⟩
  rw [eq, card_image_of_injective _ (S.orderEmbOfFin h).injective, Fin.card_Iio]

private theorem sum_enum {k : ℕ} (h : S.card = k) (f : ι → ℤ) :
    ∑ j ∈ S, f j = ∑ r : Fin k, f (S.orderEmbOfFin h r) := by
  calc
    _ = ∑ j ∈ univ.image (S.orderEmbOfFin h), f j := by rw [image_orderEmbOfFin_univ]
    _ = _ := sum_image (S.orderEmbOfFin h).injective.injOn

end Enumerate

private def fullTerm (a : Fin s → ℤ) (j : Fin s) :=
  (univ.filter (· ≤ j)).inf' ⟨j, by simp⟩ (fun i => a j - a i + (i : ℤ))

/-- In any sublist S, count exponents up to x, the r-th smallest.
At most i of these can be below a i, and if i ≤ j at most r can,
where j is the r-th column of S. This uses the original list indices. -/
private theorem block_column (a : Fin s → ℤ) (ha : Monotone a) (e : Fin s → ℤ)
    (hae : ∀ j, a j ≤ e j) (S : Finset (Fin s))
    (hc : (S.image e).card = S.card) (r : Fin S.card) :
    a (S.orderEmbOfFin rfl r) + (r : ℤ) ≤
      (S.image e).orderEmbOfFin hc r + fullTerm a (S.orderEmbOfFin rfl r) := by
  let j := S.orderEmbOfFin rfl r
  let enum := (S.image e).orderEmbOfFin hc
  let x := enum r
  obtain ⟨i, hi, hm⟩ := exists_mem_eq_inf'
    (show (univ.filter (· ≤ j)).Nonempty from ⟨j, by simp⟩) (fun i => a j - a i + (i : ℤ))
  have hij : i ≤ j := (mem_filter.mp hi).2
  have sub : (Iic r).image enum ⊆ (S.filter (· < i)).image e ∪ Ico (a i) (x + 1) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    have hle : enum k ≤ x := enum.monotone (mem_Iic.mp hk)
    obtain ⟨l, hlS, hl⟩ := mem_image.mp (show enum k ∈ S.image e from orderEmbOfFin_mem _ hc k)
    rcases lt_or_ge l i with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨l, mem_filter.mpr ⟨hlS, h⟩, hl⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨by rw [← hl]; exact (ha h).trans (hae l), by omega⟩)
  have count := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))
  rw [card_image_of_injective _ enum.injective, Fin.card_Iic, Int.card_Ico] at count
  have h1 : (S.filter (· < i)).card ≤ r.val := by
    rw [← position_enum (S := S) rfl r]
    exact card_le_card fun _ hh => mem_filter.mpr
      ⟨(mem_filter.mp hh).1, lt_of_lt_of_le (mem_filter.mp hh).2 hij⟩
  have h2 : (S.filter (· < i)).card ≤ i.val := by
    rw [← Fin.card_Iio]
    exact card_le_card fun _ hh => mem_Iio.mpr (mem_filter.mp hh).2
  change a j + (r : ℤ) ≤ x + fullTerm a j
  rw [fullTerm, hm]
  omega

private theorem block_sum (a : Fin s → ℤ) (ha : Monotone a) (e : Fin s → ℤ)
    (hae : ∀ j, a j ≤ e j) (S : Finset (Fin s)) (he : Set.InjOn e S) :
    (∑ j ∈ S, a j) + (S.card.choose 2 : ℤ) ≤
    (∑ j ∈ S, e j) + ∑ j ∈ S, fullTerm a j := by
  have hc : (S.image e).card = S.card := card_image_of_injOn he
  have sumr : ∑ r : Fin S.card, (r : ℤ) = (S.card.choose 2 : ℤ) := by
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.choose_two_right]
  have hs : ∑ j ∈ S, e j = ∑ x ∈ S.image e, x := (sum_image (f := fun x => x) he).symm
  rw [hs, ← sumr, sum_enum (S := S) rfl a, sum_enum hc (fun x => x),
    sum_enum (S := S) rfl (fullTerm a), ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun r _ => block_column a ha e hae S hc r

private theorem all_blocks_sum (a : Fin s → ℤ) (ha : Monotone a) (e : Fin s → ℤ)
    (hae : ∀ j, a j ≤ e j) (color f : Fin s → κ) (σ : Equiv.Perm (Fin s))
    (hf : ∀ j, color (σ j) = f j)
    (he : ∀ c, Set.InjOn e (univ.filter (fun j => f j = c))) :
    (∑ j, a j) + ∑ c : κ, ((univ.filter (fun i => color i = c)).card.choose 2 : ℤ)
    ≤ (∑ j, e j) + Ew a := by
  have hcard (c : κ) :
      (univ.filter (fun i => color i = c)).card = (univ.filter (fun j => f j = c)).card := by
    have eq : univ.filter (fun i => color i = c) =
        (univ.filter (fun j => f j = c)).image σ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h => ⟨σ.symm i, by rw [← hf, σ.apply_symm_apply, h], σ.apply_symm_apply i⟩,
        by rintro ⟨j, hj, rfl⟩; exact (hf j).trans hj⟩
    rw [eq, card_image_of_injective _ σ.injective]
  change _ ≤ (∑ j, e j) + ∑ j, fullTerm a j
  simp_rw [hcard]
  rw [← sum_fiberwise univ f a, ← sum_fiberwise univ f e, ← sum_fiberwise univ f (fullTerm a),
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun c _ => block_sum a ha e hae _ (he c)

variable {R : Type*} [CommRing R]

/-- Expand along row groups. A column is assigned to one group. Its scalar
can then be taken out, leaving zeros on all rows from other groups. -/
private theorem det_by_group (color : Fin s → κ)
    (A : Fin s → Fin s → R) (b : κ → Fin s → R) :
    (Matrix.of fun i j => A i j * b (color i) j).det =
      ∑ f : Fin s → κ, (Matrix.of fun i j =>
        if color i = f j then A i j else 0).det * ∏ j, b (f j) j := by
  classical
  simp only [Matrix.det_apply', Matrix.of_apply, prod_mul_distrib, sum_mul, mul_assoc]
  rw [sum_comm (s := (univ : Finset (Fin s → κ)))]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single_of_mem (fun j => color (σ j)) (mem_univ _)]
  · simp
  · intro f _ hne
    have : ∃ j, color (σ j) ≠ f j := by
      by_contra! h
      exact hne (funext fun j => (h j).symm)
    obtain ⟨j, hj⟩ := this
    rw [prod_eq_zero (mem_univ j) (ite_eq_right hj), zero_mul, mul_zero]

omit [Fintype κ] in
private theorem det_group_support (color f : Fin s → κ) (A : Fin s → Fin s → R)
    (h : (Matrix.of fun i j => if color i = f j then A i j else 0).det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin s), ∀ j, color (σ j) = f j := by
  by_contra! hbad
  apply h
  rw [Matrix.det_apply']
  refine sum_eq_zero fun σ _ => ?_
  obtain ⟨j, hj⟩ := hbad σ
  simp only [Matrix.of_apply]
  rw [prod_eq_zero (mem_univ j) (ite_eq_right hj), mul_zero]

omit [Fintype κ] in
/-- A nonzero masked determinant forces distinct exponents within every
column group. Otherwise two columns of the masked power matrix coincide. -/
private theorem block_inj (color f : Fin s → κ) (d : Fin s → ℕ) (e : Fin s → ℕ)
    (h : (Matrix.of fun i j => if color i = f j then (e j : R) ^ d i else 0).det ≠ 0)
    (c : κ) : Set.InjOn (fun j => (e j : ℤ)) (univ.filter (fun j => f j = c)) := by
  intro i hi j hj heq
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  have he : e i = e j := Int.ofNat_injective heq
  by_contra hne
  apply h
  exact Matrix.det_zero_of_column_eq hne fun k => by simp [hi', hj', he]

/-- Combine all groups without assuming a particular row order. Repeated
exponents are allowed when the columns are assigned to different groups. -/
theorem thm8_normal_order_blocks_proof {s : ℕ} {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    (color : Fin s → κ) (d : Fin s → ℕ) (g : κ → Fin s → PowerSeries R)
    (a : Fin s → ℤ) (ha : Monotone a)
    (hg : ∀ (c : κ) (j : Fin s) (l : ℕ), (l : ℤ) < a j → PowerSeries.coeff l (g c j) = 0)
    (t : ℕ) (ht : (t : ℤ) + Ew a <
      (∑ j, a j) + ∑ c : κ, ((Finset.univ.filter (fun i => color i = c)).card.choose 2 : ℤ)) :
    PowerSeries.coeff t (Matrix.of fun i j : Fin s =>
      (fun f : PowerSeries R => PowerSeries.X * PowerSeries.derivative f)^[d i] (g (color i) j)).det = 0 := by
  classical
  change coeff t (Matrix.of fun i j : Fin s => eulerD^[d i] (g (color i) j)).det = 0
  rw [coeff_det_series]
  refine sum_eq_zero fun e he => ?_
  simp only [Matrix.of_apply, iterate_eulerD_coeff]
  rw [det_by_group color (fun i j => (e j : R) ^ d i) (fun c j => coeff (e j) (g c j))]
  refine sum_eq_zero fun f _ => ?_
  by_cases hzero : ∃ j, (e j : ℤ) < a j
  · obtain ⟨j, hj⟩ := hzero
    rw [prod_eq_zero (mem_univ j) (hg _ j _ hj), mul_zero]
  push Not at hzero
  suffices zero : (Matrix.of fun i j => if color i = f j then (e j : R) ^ d i else 0).det = 0 by
    rw [zero, zero_mul]
  by_contra hdet
  obtain ⟨σ, hσ⟩ := det_group_support color f (fun i j => (e j : R) ^ d i) hdet
  have hsum := all_blocks_sum a ha (fun j => (e j : ℤ)) hzero color f σ hσ
    (block_inj color f d e hdet)
  have ht' : ∑ j, (e j : ℤ) = (t : ℤ) := by
    rw [← Nat.cast_sum, (mem_finsuppAntidiag.mp he).1]
  rw [ht'] at hsum
  exact ht.not_ge hsum

end

end RelHeights
