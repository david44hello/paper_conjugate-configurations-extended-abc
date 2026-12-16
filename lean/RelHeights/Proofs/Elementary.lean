-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Elementary steps

Proofs of the real-arithmetic, group-theoretic and polynomial steps: Theorem 4 (local bound,
slope division), Theorem 6 (local inequality (4.9) and its weighted sum), Table 2 of
Appendix E, the abelian half-characters step of Section A.8, and the two steps of
Appendix B.
-/

@[expose] public section

open Finset Polynomial

namespace RelHeights

theorem thm4_local_bound_proof {ι : Type*} (I : Finset ι) (e d : ι → ℕ) (q : ℝ)
    (he : ∀ i ∈ I, 1 ≤ e i) (hd : ∀ i ∈ I, d i ≤ 1) (hq : 0 ≤ q)
    (hunram : (∀ i ∈ I, d i = 0) → (∀ i ∈ I, e i = 1) → 1 ≤ q)
    (hone : ∀ i₀ ∈ I, (∀ i ∈ I, d i = 0) → (∀ i ∈ I, i ≠ i₀ → e i = 1) → 2 ≤ e i₀ →
      1 / (e i₀ : ℝ) ≤ q) :
    1 - q ≤ ∑ i ∈ I, (1 - 1 / (e i : ℝ) + (d i : ℝ) / (e i : ℝ)) := by
  classical
  have hterm : ∀ i ∈ I, 0 ≤ (1 - 1 / (e i : ℝ) + (d i : ℝ) / (e i : ℝ)) := by
    intro i hi
    have h1 : (1 : ℝ) ≤ e i := by exact_mod_cast he i hi
    have h2 : 1 / (e i : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact h1
    have h3 : 0 ≤ (d i : ℝ) / (e i : ℝ) := by positivity
    linarith
  have half : ∀ i ∈ I, 2 ≤ e i → (1 : ℝ) / 2 ≤ 1 - 1 / (e i : ℝ) + (d i : ℝ) / (e i : ℝ) := by
    intro i _ h2
    have h2' : (2 : ℝ) ≤ e i := by exact_mod_cast h2
    have h3 : 1 / (e i : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2'
    have h4 : 0 ≤ (d i : ℝ) / (e i : ℝ) := by positivity
    linarith
  have hsum0 : 0 ≤ ∑ i ∈ I, (1 - 1 / (e i : ℝ) + (d i : ℝ) / (e i : ℝ)) :=
    Finset.sum_nonneg hterm
  by_cases hD : ∃ i ∈ I, d i ≠ 0
  · obtain ⟨i, hi, hdi⟩ := hD
    have hdi1 : d i = 1 := by have := hd i hi; omega
    have hone' : (1 - 1 / (e i : ℝ) + (d i : ℝ) / (e i : ℝ)) = 1 := by
      rw [hdi1]; push_cast; ring
    have hle := Finset.single_le_sum hterm hi
    linarith
  push Not at hD
  by_cases hE : ∃ i ∈ I, e i ≠ 1
  · obtain ⟨i₀, hi₀, hei₀⟩ := hE
    have h2 : 2 ≤ e i₀ := by have := he i₀ hi₀; omega
    by_cases hE2 : ∃ i ∈ I, i ≠ i₀ ∧ e i ≠ 1
    · obtain ⟨i₁, hi₁, hne, hei₁⟩ := hE2
      have h2' : 2 ≤ e i₁ := by have := he i₁ hi₁; omega
      have hsub : ({i₀, i₁} : Finset ι) ⊆ I := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hterm i hi)
      rw [Finset.sum_pair (Ne.symm hne)] at hpair
      have t0 := half i₀ hi₀ h2
      have t1 := half i₁ hi₁ h2'
      linarith
    · push Not at hE2
      have hq' := hone i₀ hi₀ hD hE2 h2
      have hsum : ∑ i ∈ I, (1 - 1 / (e i : ℝ) + (d i : ℝ) / (e i : ℝ)) =
          1 - 1 / (e i₀ : ℝ) := by
        rw [Finset.sum_eq_single_of_mem i₀ hi₀ (fun i hi hne => by
          rw [hE2 i hi hne, hD i hi]; simp)]
        rw [hD i₀ hi₀]; simp
      linarith
  · push Not at hE
    have := hunram hD hE
    linarith

theorem thm4_slope_division_proof (ℓ m h R Δ err : ℝ) (hℓ : 0 < ℓ)
    (H : ℓ * h ≤ ℓ * R + min ℓ (m / 2) * Δ + err) :
    h ≤ R + min 1 (m / (2 * ℓ)) * Δ + err / ℓ := by
  have hmin : min ℓ (m / 2) = ℓ * min 1 (m / (2 * ℓ)) := by
    rw [mul_min_of_nonneg _ _ hℓ.le, mul_one]
    congr 1
    field_simp
  rw [hmin] at H
  have herr : ℓ * (err / ℓ) = err := by field_simp
  have key : ℓ * h ≤ ℓ * (R + min 1 (m / (2 * ℓ)) * Δ + err / ℓ) := by
    calc ℓ * h ≤ ℓ * R + ℓ * min 1 (m / (2 * ℓ)) * Δ + err := H
      _ = ℓ * (R + min 1 (m / (2 * ℓ)) * Δ + err / ℓ) := by
        rw [mul_add, mul_add, herr]; ring
  exact le_of_mul_le_mul_left key hℓ

theorem thm6_local_inequality_proof (n a d b oC : ℕ) (hb : b ≤ 1)
    (hres : a = 0 → d = 0 → b = 1 → 1 ≤ oC) :
    (b : ℝ) - ((oC : ℝ) + (n : ℝ) / 2 * d) ≤ a + (1 - (n : ℝ) / 2) * d := by
  rcases Nat.eq_zero_or_pos (a + d) with h | h
  · have ha : a = 0 := by omega
    have hd : d = 0 := by omega
    subst ha hd
    rcases Nat.lt_or_ge b 1 with hb0 | hb1
    · have : b = 0 := by omega
      subst this
      have : (0 : ℝ) ≤ oC := Nat.cast_nonneg _
      simp only [Nat.cast_zero, mul_zero, add_zero, zero_sub]
      linarith
    · have hb1' : b = 1 := by omega
      have h1 := hres rfl rfl hb1'
      subst hb1'
      have : (1 : ℝ) ≤ oC := by exact_mod_cast h1
      simp only [Nat.cast_zero, Nat.cast_one, mul_zero, add_zero]
      linarith
  · have hbR : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    have hoC : (0 : ℝ) ≤ oC := Nat.cast_nonneg _
    have had : (1 : ℝ) ≤ a + d := by exact_mod_cast h
    linarith

theorem thm6_local_to_global_proof {V : Type*} (S : Finset V) (ω : V → ℝ) (n : ℕ)
    (a d b oC : V → ℕ) (hω : ∀ v ∈ S, 0 ≤ ω v) (hb : ∀ v ∈ S, b v ≤ 1)
    (hres : ∀ v ∈ S, a v = 0 → d v = 0 → b v = 1 → 1 ≤ oC v) :
    ∑ v ∈ S, ω v * ((b v : ℝ) - ((oC v : ℝ) + (n : ℝ) / 2 * d v)) ≤
      ∑ v ∈ S, ω v * ((a v : ℝ) + (1 - (n : ℝ) / 2) * d v) := by
  apply Finset.sum_le_sum
  intro v hv
  exact mul_le_mul_of_nonneg_left
    (thm6_local_inequality_proof n (a v) (d v) (b v) (oC v) (hb v hv) (hres v hv)) (hω v hv)

theorem appE_table_ratio_proof :
    (∀ j : ℕ, 2 ≤ j → ((j : ℚ) - 1) / ((j : ℚ) ^ 2 - 1) ≤ 3 / 7) ∧
    (∀ j : ℕ, 3 ≤ j → (2 * (j : ℚ) - 3) / ((j : ℚ) ^ 2 - 1) ≤ 3 / 7) ∧
    (∀ j : ℕ, 1 ≤ j → (2 * (j : ℚ) - 1) / (2 * (j : ℚ) ^ 2 + j) ≤ 3 / 7) ∧
    (∀ j : ℕ, 4 ≤ j → (2 * (j : ℚ) - 2) / (2 * (j : ℚ) ^ 2 - j) ≤ 3 / 7) ∧
    (∀ p ∈ ([(5, 14), (15, 52), (16, 78), (21, 78), (27, 133), (57, 248),
        (9, 28), (2, 5), (3, 7), (10, 26)] : List (ℚ × ℚ)), p.1 / p.2 ≤ 3 / 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hj' : (2 : ℚ) ≤ j := by exact_mod_cast hj
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  · intro j hj
    have hj' : (3 : ℚ) ≤ j := by exact_mod_cast hj
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  · intro j hj
    have hj' : (1 : ℚ) ≤ j := by exact_mod_cast hj
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  · intro j hj
    have hj' : (4 : ℚ) ≤ j := by exact_mod_cast hj
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h <;> subst h <;> norm_num

theorem abelian_half_characters_proof {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hH : H ≠ ⊤) :
    Nat.card G ≤ 2 * Nat.card {g : G // g ∉ H} := by
  classical
  have hidx : 2 ≤ H.index := by
    have h1 : H.index ≠ 1 := by rwa [Ne, Subgroup.index_eq_one]
    have h0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    omega
  have hmul : Nat.card H * H.index = Nat.card G := Subgroup.card_mul_index H
  have hsplit : Nat.card {g : G // g ∈ H} + Nat.card {g : G // g ∉ H} = Nat.card G := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun g : G => g ∈ H))
  have hH' : Nat.card H = Nat.card {g : G // g ∈ H} := rfl
  nlinarith

theorem endpoint_double_root_proof (m : ℕ) (hm : 2 ≤ m) :
    (X ^ m - C ((m : ℚ) ^ m / ((m : ℚ) - 1) ^ (m - 1)) * (X - 1)).IsRoot ((m : ℚ) / ((m : ℚ) - 1)) ∧
      (derivative (X ^ m - C ((m : ℚ) ^ m / ((m : ℚ) - 1) ^ (m - 1)) * (X - 1))).IsRoot
        ((m : ℚ) / ((m : ℚ) - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : (k : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith
  have hsub : ((k + 1 : ℕ) : ℚ) - 1 = k := by push_cast; ring
  simp only [Nat.add_sub_cancel, hsub]
  constructor
  · simp only [IsRoot, eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_one]
    push_cast
    simp only [div_pow]
    field_simp
    ring
  · simp only [IsRoot, derivative_sub, derivative_X_pow, derivative_mul, derivative_C,
      zero_mul, zero_add, derivative_X, derivative_one, sub_zero, mul_one, eval_sub, eval_mul,
      eval_pow, eval_C, eval_X]
    push_cast
    simp only [div_pow]
    field_simp
    ring

theorem optimality_eta_eps_proof (n b : ℕ) (hb : 1 ≤ b) (β : ℝ) (hβ : β < 1 - (n : ℝ) / 2) :
    ∃ η ε : ℝ, 0 < η ∧ 0 < ε ∧ ε + max (2 * β) (2 * β * (1 - η / b)) < 2 - n := by
  set g : ℝ := 2 - (n : ℝ) - 2 * β with hg
  have hgpos : 0 < g := by rw [hg]; linarith
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hab : 0 < |β| + 1 := by positivity
  refine ⟨b * g / (4 * (|β| + 1)), g / 4, by positivity, by positivity, ?_⟩
  have key : 2 * β * (1 - b * g / (4 * (|β| + 1)) / b) =
      2 * β - β * g / (2 * (|β| + 1)) := by
    field_simp
    ring
  have h2 : -(g / 2) ≤ β * g / (2 * (|β| + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le β) hgpos.le]
  have hmax : max (2 * β) (2 * β * (1 - b * g / (4 * (|β| + 1)) / b)) < 2 - n - g / 4 := by
    apply max_lt
    · linarith
    · rw [key]; linarith
  linarith

end RelHeights
