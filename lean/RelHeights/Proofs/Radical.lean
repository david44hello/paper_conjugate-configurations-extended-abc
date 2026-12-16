-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RelHeights.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The min formula for the extended radical

All indices are zero based. Exponents need not initially be sorted.
Reindex their image by its increasing enumeration, and count values in
each interval to compare that enumeration with the greedy sequence. -/

open Finset

namespace RelHeights

public section

variable {s : ℕ} {a : Fin s → ℤ}

private theorem pos_full (i : Fin s) : (univ.filter (· < i)).card = i.val := by
  rw [show univ.filter (· < i) = Iio i by ext; simp, Fin.card_Iio]

/-- Compare each term to the one at the same column of the full sorted list.
Take the first index of the sublist at or after a minimizing full index. -/
theorem thm8_E_superadditive_proof {s : ℕ} (a : Fin s → ℤ) (ha : Monotone a)
    (P : Finpartition (univ : Finset (Fin s))) :
    ∑ S ∈ P.parts, EwOn a S ≤ Ew a := by
  let cost := fun j : Fin s =>
    (univ.filter (· ≤ j)).inf' ⟨j, by simp⟩ (fun i => a j - a i + (i : ℤ))
  have partition : Ew a = ∑ S ∈ P.parts, ∑ j ∈ S, cost j := by
    have hsum := sum_biUnion (f := cost) P.disjoint
    rw [P.biUnion_parts] at hsum
    exact hsum
  rw [partition]
  unfold EwOn
  refine sum_le_sum fun S _ => sum_le_sum fun j hj => ?_
  dsimp only [cost]
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf'
    (show (univ.filter (· ≤ j)).Nonempty from ⟨j, by simp⟩)
    (fun i => a j - a i + (i : ℤ))
  have hij := (mem_filter.mp hi).2
  let tail := S.filter (i ≤ ·)
  have htail : tail.Nonempty := ⟨j, mem_filter.mpr ⟨hj, hij⟩⟩
  let k := tail.min' htail
  obtain ⟨hk, hik⟩ := mem_filter.mp (min'_mem tail htail)
  have hkj : k ≤ j := min'_le _ _ (mem_filter.mpr ⟨hj, hij⟩)
  have hpos : (S.filter (· < k)).card ≤ i.val := by
    rw [← pos_full i]
    apply card_le_card
    intro x hx
    obtain ⟨hxS, hxk⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, lt_of_not_ge fun hix =>
      hxk.not_ge (min'_le _ _ (mem_filter.mpr ⟨hxS, hix⟩))⟩
  rw [he]
  apply Finset.inf'_le_of_le _ (mem_insert_of_mem (mem_filter.mpr ⟨hk, hkj⟩))
  exact add_le_add (sub_le_sub_left (ha hik) _) (Int.ofNat_le.mpr hpos)

theorem thm8_E_shift_proof {s : ℕ} (a : Fin s → ℤ) (t : ℤ) :
    Ew (fun j => a j + t) = Ew a := by
  simp only [Ew, add_sub_add_right_eq_sub]

theorem thm8_E_scale_proof {s : ℕ} (a : Fin s → ℤ) (ha : Monotone a) (q : ℤ) (hq : 1 ≤ q) :
    Ew a ≤ Ew (fun j => q * a j) := by
  unfold Ew
  refine sum_le_sum fun j _ => le_inf' _ _ fun i hi => ?_
  apply Finset.inf'_le_of_le _ hi
  have h := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr (ha (mem_filter.mp hi).2))
  linarith

private theorem Ew_nonneg (ha : Monotone a) : 0 ≤ Ew a := by
  unfold Ew
  exact sum_nonneg fun _ _ => le_inf' _ _ fun _ hi =>
    add_nonneg (sub_nonneg.mpr (ha (mem_filter.mp hi).2)) (Int.natCast_nonneg _)

private theorem sum_indices (s : ℕ) : ∑ i : Fin s, (i : ℤ) = (s.choose 2 : ℤ) := by
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.choose_two_right]

private theorem Ew_bound (a : Fin s → ℤ) : Ew a ≤ (s.choose 2 : ℤ) := by
  rw [← sum_indices]
  unfold Ew
  refine sum_le_sum fun j _ => ?_
  exact Finset.inf'_le_of_le _ (show j ∈ univ.filter (· ≤ j) by simp) (by simp)

theorem thm8_E_bounds_proof {s : ℕ} (a : Fin s → ℤ) (ha : Monotone a) :
    0 ≤ Ew a ∧ Ew a ≤ (s.choose 2 : ℤ) := by
  exact ⟨Ew_nonneg ha, Ew_bound a⟩

theorem thm8_E_binom_proof {s : ℕ} (a : Fin s → ℤ) :
    Ew a = (s.choose 2 : ℤ) - ∑ j, (cSeq a j - a j) := by
  rw [← sum_indices, ← sum_sub_distrib]
  unfold Ew cSeq
  refine sum_congr rfl fun j _ => ?_
  have hj : (univ.filter (· ≤ j)).Nonempty := ⟨j, by simp⟩
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hj (fun i => a i - (i : ℤ))
  rw [he]
  apply le_antisymm
  · apply Finset.inf'_le_of_le _ hi
    linarith
  · refine le_inf' _ _ fun k hk => ?_
    have h := Finset.le_sup' (fun k => a k - (k : ℤ)) hk
    rw [he] at h
    linarith

private theorem cSeq_ge (a : Fin s → ℤ) {i j : Fin s} (hij : i ≤ j) :
    a i + (j : ℤ) - (i : ℤ) ≤ cSeq a j := by
  have h := Finset.le_sup' (fun k => a k - (k : ℤ))
    (show i ∈ univ.filter (· ≤ j) by simp [hij])
  unfold cSeq
  linarith

private theorem cSeq_step (a : Fin s → ℤ) {i j : Fin s} (h : j.val = i.val + 1) :
    cSeq a j = max (a j) (cSeq a i + 1) := by
  have witness (l : Fin s) : ∃ k, k ≤ l ∧ cSeq a l = a k + (l : ℤ) - (k : ℤ) := by
    obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup'
      (show (univ.filter (· ≤ l)).Nonempty from ⟨l, by simp⟩) (fun r => a r - (r : ℤ))
    refine ⟨k, (mem_filter.mp hk).2, ?_⟩
    rw [cSeq, he]
    ring
  apply le_antisymm
  · obtain ⟨k, hk, he⟩ := witness j
    rcases hk.eq_or_lt with rfl | hlt
    · exact le_max_of_le_left (by omega)
    · have := cSeq_ge a (i := k) (j := i) (by omega)
      exact le_max_of_le_right (by omega)
  · refine max_le ?_ ?_
    · have := cSeq_ge a (le_refl j)
      omega
    obtain ⟨k, hk, he⟩ := witness i
    have := cSeq_ge a (i := k) (j := j) (by omega)
    omega

theorem thm8_c_recursion_proof {s : ℕ} (a : Fin s → ℤ) :
    (∀ h : 0 < s, cSeq a ⟨0, h⟩ = a ⟨0, h⟩) ∧
      ∀ (j : ℕ) (h : j + 1 < s),
        cSeq a ⟨j + 1, h⟩ = max (a ⟨j + 1, h⟩) (cSeq a ⟨j, Nat.lt_of_succ_lt h⟩ + 1) := by
  refine ⟨fun h => ?_, fun _ _ => cSeq_step a rfl⟩
  let j : Fin s := ⟨0, h⟩
  have hset : univ.filter (· ≤ j) = {j} := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    change k ≤ (⟨0, h⟩ : Fin s) ↔ k = ⟨0, h⟩
    simp [Fin.le_def, Fin.ext_iff]
  change cSeq a j = a j
  unfold cSeq
  simp [hset]

/-- Even for an unsorted list, a minimizing index i at j loses at most
(e - 1) times j under scaling, because i is at most j. -/
theorem thm8_E_ramification_proof {n : ℕ} (a : Fin n → ℤ) (e : ℤ) (he : 1 ≤ e) :
    e * Ew a ≤ Ew (fun j => e * a j) + (n.choose 2 : ℤ) * (e - 1) := by
  rw [← sum_indices, Ew, Ew, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hj : (univ.filter (· ≤ j)).Nonempty := ⟨j, by simp⟩
  obtain ⟨i, hi, hm⟩ := exists_mem_eq_inf' hj (fun i => e * a j - e * a i + (i : ℤ))
  rw [hm]
  have hle := Finset.inf'_le (fun k => a j - a k + (k : ℤ)) hi
  have hpos : (i : ℤ) ≤ j := by exact_mod_cast (show i.val ≤ j.val from (mem_filter.mp hi).2)
  have hmul := mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ e)
  linarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hpos)]

theorem thm8_step4_cost_proof {n : ℕ} (a : Fin n → ℤ) (ha : Monotone a) (W ew A q : ℤ)
    (hq : 1 ≤ q) :
    W * (ew - 1) + A - q * max 0 (A - Ew a) ≤ W * (ew - 1) + Ew (fun j => q * a j) := by
  have hmax : A - Ew a ≤ max 0 (A - Ew a) := le_max_right _ _
  have hqmax := mul_le_mul_of_nonneg_right hq (le_max_left (0 : ℤ) (A - Ew a))
  linarith [thm8_E_scale_proof a ha q hq]

/-- Up to the j-th exponent x in increasing order, at most i values can
come from columns before i. The rest fit in the integer interval [a i, x]. -/
private theorem ordered_exponent_ge (a : Fin s → ℤ) (ha : Monotone a)
    (e : Fin s → ℤ) (hae : ∀ j, a j ≤ e j)
    (hc : (univ.image e).card = s) (j : Fin s) :
    cSeq a j ≤ (univ.image e).orderEmbOfFin hc j := by
  let enum := (univ.image e).orderEmbOfFin hc
  let x := enum j
  obtain ⟨i, hi, hmax⟩ := exists_mem_eq_sup'
    (show (univ.filter (· ≤ j)).Nonempty from ⟨j, by simp⟩) (fun r => a r - (r : ℤ))
  have hij : i ≤ j := (mem_filter.mp hi).2
  have sub : (Iic j).image enum ⊆ (Iio i).image e ∪ Ico (a i) (x + 1) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    have hle : enum k ≤ x := enum.monotone (mem_Iic.mp hk)
    obtain ⟨l, _, hl⟩ := mem_image.mp (show enum k ∈ univ.image e from orderEmbOfFin_mem _ hc k)
    rcases lt_or_ge l i with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨l, mem_Iio.mpr h, hl⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨by rw [← hl]; exact (ha h).trans (hae l), by omega⟩)
  have count := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))
  rw [card_image_of_injective _ enum.injective, Fin.card_Iic, Fin.card_Iio, Int.card_Ico] at count
  rw [cSeq, hmax]
  change _ ≤ x
  omega

theorem thm8_distinct_exponents_proof {s : ℕ} (a : Fin s → ℤ) (ha : Monotone a) (e : Fin s → ℤ)
    (he : Function.Injective e) (hae : ∀ j, a j ≤ e j) :
    ∑ j, cSeq a j ≤ ∑ j, e j := by
  have hc : (univ.image e).card = s := by
    rw [card_image_of_injective _ he, card_univ, Fintype.card_fin]
  calc
    _ ≤ ∑ j, (univ.image e).orderEmbOfFin hc j :=
      sum_le_sum fun j _ => ordered_exponent_ge a ha e hae hc j
    _ = ∑ x ∈ univ.image e, x := by
      have h := sum_image (f := fun x => x) (s := univ)
        ((univ.image e).orderEmbOfFin hc).injective.injOn
      rw [image_orderEmbOfFin_univ] at h
      exact h.symm
    _ = _ := sum_image he.injOn

theorem thm8_E_single_positive_proof (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (ht : 0 ≤ t) :
    Ew (fun j : Fin n => if (j : ℕ) = n - 1 then t else 0) = min t ((n : ℤ) - 1) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let first : Fin n := ⟨0, hn⟩
  let a := fun j : Fin n => if j.val = n - 1 then t else 0
  have hlast : a last = t := by simp [a, last]
  have hval : (last : ℤ) = (n : ℤ) - 1 := by simp [last, Nat.cast_sub hn]
  change Ew a = _
  unfold Ew
  rw [sum_eq_single_of_mem last (mem_univ _)]
  · apply le_antisymm
    · refine le_min ?_ ?_
      · apply Finset.inf'_le_of_le _ (show first ∈ univ.filter (· ≤ last) from
          mem_filter.mpr ⟨mem_univ _, Fin.le_def.mpr (Nat.zero_le _)⟩)
        rw [hlast]
        have hfirst : 0 ≤ a first := by unfold a; split <;> omega
        change t - a first + (↑(0 : ℕ) : ℤ) ≤ t
        omega
      · apply Finset.inf'_le_of_le _ (show last ∈ univ.filter (· ≤ last) by simp)
        omega
    · refine le_inf' _ _ fun i _ => ?_
      rw [hlast]
      by_cases h : i.val = n - 1
      · have eq : i = last := Fin.ext h
        rw [eq, hlast]
        omega
      · simp only [a, ite_eq_right h]
        omega
  · intro j _ hj
    have hne : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
    apply le_antisymm
    · apply Finset.inf'_le_of_le _ (show first ∈ univ.filter (· ≤ j) from
        mem_filter.mpr ⟨mem_univ _, Fin.le_def.mpr (Nat.zero_le _)⟩)
      have hn' : 0 ≠ n - 1 := by omega
      simp [a, hne, first, hn']
    · refine le_inf' _ _ fun i hi => ?_
      have hij : i ≤ j := (mem_filter.mp hi).2
      have hi' : i.val ≠ n - 1 := by omega
      simp [a, hi', hne]

end

end RelHeights
