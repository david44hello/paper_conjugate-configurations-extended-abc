-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin

/-!
# Definitions

The weight `E(a)` of a sorted list of valuation orders (Section 5.3 of the paper,
display (5.4) `E-weight`), its restriction to a sorted sublist (used for superadditivity in the
proof of Theorem 8), and the auxiliary sequence `c_j` of display (C.1) `E-binom` (Appendix C.3).

Indices are 0-based: position `i : Fin s` stands for the paper's index `i + 1`, so the
paper's `i - 1` becomes `(i : ℤ)`.
-/

@[expose] public section

namespace RelHeights

open Finset

/-- Section 5.3, display (5.4) `E-weight`: for a list `a = (a_1, …, a_s)`,
`E(a) = ∑_{j=1}^{s} min_{1 ≤ i ≤ j} (a_j - a_i + i - 1)`.
With 0-based positions the summand of `j` is the minimum over `i ≤ j` of `a j - a i + i`. -/
def Ew {s : ℕ} (a : Fin s → ℤ) : ℤ :=
  ∑ j : Fin s, (univ.filter (· ≤ j)).inf' ⟨j, by simp⟩ (fun i => a j - a i + (i : ℤ))

/-- The weight `E` of the sorted sublist `(a_i)_{i ∈ S}` of `a` (proof of Theorem 8,
Appendix C.3, Step 1: partitions of `a` into sorted sublists). The 0-based position of
`i` inside the sublist is `#{k ∈ S | k < i}`. For `j ∈ S` the minimum runs over
`{i ∈ S | i ≤ j}`; inserting `j` (already a member) only supplies nonemptiness. -/
def EwOn {s : ℕ} (a : Fin s → ℤ) (S : Finset (Fin s)) : ℤ :=
  ∑ j ∈ S, (insert j (S.filter (· ≤ j))).inf' (insert_nonempty _ _)
    (fun i => a j - a i + ((S.filter (· < i)).card : ℤ))

/-- Appendix C.3, Step 1, display (C.1) `E-binom`: the sequence `c_1 := a_1`,
`c_j := max(a_j, c_{j-1} + 1)`, in its closed form
`c_j = j - 1 + max_{1 ≤ i ≤ j} (a_i - i + 1)`; with 0-based positions,
`c j = j + max_{i ≤ j} (a i - i)`. The recursion is the theorem `thm8_c_recursion`. -/
def cSeq {s : ℕ} (a : Fin s → ℤ) (j : Fin s) : ℤ :=
  (j : ℤ) + (univ.filter (· ≤ j)).sup' ⟨j, by simp⟩ (fun i => a i - (i : ℤ))

end RelHeights
