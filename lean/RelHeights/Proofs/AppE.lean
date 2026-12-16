-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Appendix E proofs

Proofs of the four Appendix E statements `appE_alternating`, `appE_sum_rpow_le`,
`appE_galois_absorb` and `appE_fixed_point_average` of `RelHeights.Paper.Statements`.
Each `<name>_proof` has exactly the type of the statement `<name>`.
-/

@[expose] public section

open Finset

namespace RelHeights

/-! ## `appE_alternating` -/

/-- The integer step `(n + 1)^4 ≤ n^7` for `n ≥ 5`. -/
theorem appE_succ_pow_four_le (k : ℕ) (hk : 5 ≤ k) : (k + 1) ^ 4 ≤ k ^ 7 := by
  have h2k : k + 1 ≤ 2 * k := by omega
  have h125 : 5 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
  calc (k + 1) ^ 4 ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left h2k 4
    _ = 16 * k ^ 4 := by ring
    _ ≤ k ^ 3 * k ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = k ^ 7 := by ring

/-- `8 n^7 ≤ (n!)^3` for `n ≥ 5`, by induction. -/
theorem appE_pow_seven_le_factorial_cube (n : ℕ) (hn : 5 ≤ n) :
    n ^ 7 * 8 ≤ n.factorial ^ 3 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    rw [Nat.factorial_succ, mul_pow]
    calc (k + 1) ^ 7 * 8 = (k + 1) ^ 3 * ((k + 1) ^ 4 * 8) := by ring
      _ ≤ (k + 1) ^ 3 * (k ^ 7 * 8) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 8 (appE_succ_pow_four_le k hk))
      _ ≤ (k + 1) ^ 3 * k.factorial ^ 3 := by gcongr

theorem appE_alternating_proof :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 5 ≤ n →
      (n : ℝ) ≤ C * ((n.factorial : ℝ) / 2) ^ ((3 : ℝ) / 7) := by
  refine ⟨1, one_pos, fun n hn => ?_⟩
  rw [one_mul]
  have hcast : ((n : ℝ) ^ 7 * 8) ≤ (n.factorial : ℝ) ^ 3 := by
    exact_mod_cast appE_pow_seven_le_factorial_cube n hn
  have hreal : (n : ℝ) ^ 7 ≤ ((n.factorial : ℝ) / 2) ^ 3 := by
    rw [div_pow, le_div_iff₀ (by norm_num)]
    norm_num
    linarith
  have hx : 0 ≤ (n : ℝ) := by positivity
  have hy : 0 ≤ (n.factorial : ℝ) / 2 := by positivity
  have hreal' : (n : ℝ) ^ (7 : ℝ) ≤ ((n.factorial : ℝ) / 2) ^ (3 : ℝ) := by
    have e7 : (n : ℝ) ^ (7 : ℝ) = (n : ℝ) ^ (7 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (n : ℝ) 7
    have e3 : ((n.factorial : ℝ) / 2) ^ (3 : ℝ) = ((n.factorial : ℝ) / 2) ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_natCast ((n.factorial : ℝ) / 2) 3
    rw [e7, e3]
    exact hreal
  calc (n : ℝ) = ((n : ℝ) ^ (7 : ℝ)) ^ ((1 : ℝ) / 7) := by
        rw [← Real.rpow_mul hx]
        norm_num
    _ ≤ (((n.factorial : ℝ) / 2) ^ (3 : ℝ)) ^ ((1 : ℝ) / 7) :=
        Real.rpow_le_rpow (by positivity) hreal' (by norm_num)
    _ = ((n.factorial : ℝ) / 2) ^ ((3 : ℝ) / 7) := by
        rw [← Real.rpow_mul hy]
        norm_num

/-! ## `appE_sum_rpow_le` -/

theorem appE_sum_rpow_le_proof (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, ∀ (S : Finset ℕ) (x : ℕ → ℝ), (∀ j ∈ S, 2 ≤ x j) →
      ∑ j ∈ S, x j ^ c ≤ K * (∏ j ∈ S, x j) ^ c := by
  set t : ℝ := (2 : ℝ) ^ c with ht
  have ht1 : 1 < t := Real.one_lt_rpow (by norm_num) hc
  refine ⟨1 + 1 / (t - 1), fun S x hx => ?_⟩
  have ha : 0 < 1 / (t - 1) := one_div_pos.mpr (by linarith)
  have hat : 1 / (t - 1) * (t - 1) = 1 := one_div_mul_cancel (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty, Real.one_rpow, mul_one]
    linarith
  | insert a S haS ih =>
    have hxS : ∀ j ∈ S, 2 ≤ x j := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hxa : 2 ≤ x a := hx a (Finset.mem_insert_self a S)
    have ih' := ih hxS
    rw [Finset.sum_insert haS, Finset.prod_insert haS]
    have hP1 : 1 ≤ ∏ j ∈ S, x j :=
      Finset.one_le_prod₀ (fun j hj => by linarith [hxS j hj])
    rw [Real.mul_rpow (by linarith) (by linarith)]
    have hu : t ≤ x a ^ c := Real.rpow_le_rpow (by norm_num) hxa hc.le
    have hg : 1 ≤ (∏ j ∈ S, x j) ^ c := Real.one_le_rpow hP1 hc.le
    set u := x a ^ c
    set g := (∏ j ∈ S, x j) ^ c
    set f := ∑ j ∈ S, x j ^ c
    set k := 1 / (t - 1)
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hu),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + k) (sub_nonneg.mpr hg))
        (by linarith : (0 : ℝ) ≤ u - 1)]

/-! ## `appE_galois_absorb` -/

theorem appE_galois_absorb_proof :
    ∃ C : ℝ, ∀ D : ℝ, 1 ≤ D →
      (1 + Real.log (2 * D) + D ^ ((3 : ℝ) / 14)) ^ 2 ≤ C * D ^ ((3 : ℝ) / 7) := by
  refine ⟨64, fun D hD => ?_⟩
  have hD0 : 0 < D := by linarith
  have hsq : D ^ ((3 : ℝ) / 7) = D ^ ((3 : ℝ) / 14) * D ^ ((3 : ℝ) / 14) := by
    rw [← Real.rpow_add hD0]
    norm_num
  have hs1 : 1 ≤ D ^ ((3 : ℝ) / 14) := Real.one_le_rpow hD (by norm_num)
  have hlogD : Real.log D ≤ D ^ ((3 : ℝ) / 14) / (3 / 14) :=
    Real.log_le_rpow_div hD0.le (by norm_num)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogD0 : 0 ≤ Real.log D := Real.log_nonneg hD
  have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [Real.log_mul (by norm_num) hD0.ne', hsq]
  set s := D ^ ((3 : ℝ) / 14)
  have hdiv : s / (3 / 14) = 14 / 3 * s := by ring
  have hA0 : 0 ≤ 1 + (Real.log 2 + Real.log D) + s := by linarith
  have hAB : 1 + (Real.log 2 + Real.log D) + s ≤ 8 * s := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hAB)
    (by linarith : (0 : ℝ) ≤ 8 * s + (1 + (Real.log 2 + Real.log D) + s))]

/-! ## `appE_fixed_point_average` -/

/-- Burnside's lemma in `Nat.card` form. -/
theorem appE_burnside_natCard {J X : Type*} [Group J] [MulAction J X] [Finite J] [Finite X] :
    (∑ᶠ g : J, Nat.card (MulAction.fixedBy X g)) =
      Nat.card (MulAction.orbitRel.Quotient J X) * Nat.card J := by
  classical
  have : Fintype J := Fintype.ofFinite J
  have : Fintype X := Fintype.ofFinite X
  rw [finsum_eq_sum_of_fintype]
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group J X
  simp only [← Nat.card_eq_fintype_card] at h
  exact h

/-- The counting inequality `2 · #orbits · |J| ≤ |X| · (|J| + 1)`. -/
theorem appE_orbit_count_le {J X : Type*} [Group J] [MulAction J X] [Finite J] [Finite X]
    (hfix : ∀ g : J, g ≠ 1 → 2 * Nat.card (MulAction.fixedBy X g) ≤ Nat.card X) :
    2 * (Nat.card (MulAction.orbitRel.Quotient J X) * Nat.card J) ≤
      Nat.card X * (Nat.card J + 1) := by
  classical
  have : Fintype J := Fintype.ofFinite J
  rw [← appE_burnside_natCard, finsum_eq_sum_of_fintype, Finset.mul_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : J))]
  have h1 : Nat.card (MulAction.fixedBy X (1 : J)) = Nat.card X := by
    rw [MulAction.fixedBy_one_eq_univ, Nat.card_univ]
  have h2 : ∑ g ∈ univ.erase (1 : J), 2 * Nat.card (MulAction.fixedBy X g) ≤
      ∑ g ∈ univ.erase (1 : J), Nat.card X :=
    Finset.sum_le_sum (fun g hg => hfix g (Finset.ne_of_mem_erase hg))
  have h3 : ∑ g ∈ univ.erase (1 : J), Nat.card X = (Nat.card J - 1) * Nat.card X := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      smul_eq_mul, Nat.card_eq_fintype_card (α := J)]
  have hJ : 1 ≤ Nat.card J := Nat.card_pos
  obtain ⟨m, hm⟩ : ∃ m, Nat.card J = m + 1 := ⟨Nat.card J - 1, by omega⟩
  rw [h1]
  rw [h3, hm] at h2
  rw [hm]
  simp only [Nat.add_sub_cancel] at h2
  nlinarith

theorem appE_fixed_point_average_proof {J X : Type*} [Group J] [MulAction J X] [Finite J]
    [Finite X]
    (hX : 0 < Nat.card X)
    (hfix : ∀ g : J, g ≠ 1 → 2 * Nat.card (MulAction.fixedBy X g) ≤ Nat.card X) :
    (1 / 2 : ℝ) * (1 - 1 / (Nat.card J : ℝ)) ≤
      1 - (Nat.card (MulAction.orbitRel.Quotient J X) : ℝ) / (Nat.card X : ℝ) := by
  have hkey := appE_orbit_count_le hfix
  have hm : (0 : ℝ) < Nat.card J := by exact_mod_cast (Nat.card_pos : 0 < Nat.card J)
  have hn : (0 : ℝ) < Nat.card X := by exact_mod_cast hX
  have hkeyR : 2 * ((Nat.card (MulAction.orbitRel.Quotient J X) : ℝ) * Nat.card J) ≤
      (Nat.card X : ℝ) * (Nat.card J + 1) := by exact_mod_cast hkey
  have e1 : (Nat.card (MulAction.orbitRel.Quotient J X) : ℝ) / Nat.card X ≤
      ((Nat.card J : ℝ) + 1) / (2 * Nat.card J) := by
    rw [div_le_div_iff₀ hn (by positivity)]
    nlinarith
  have e2 : (1 / 2 : ℝ) * (1 - 1 / (Nat.card J : ℝ)) =
      1 - ((Nat.card J : ℝ) + 1) / (2 * Nat.card J) := by
    field_simp
    ring
  linarith

end RelHeights
