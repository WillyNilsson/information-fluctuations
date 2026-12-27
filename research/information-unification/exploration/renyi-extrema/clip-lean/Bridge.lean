import Clip
import Pair
open Lean.Grind PairwiseCount
namespace Clip
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

/-- Row-specific W, f, adjustment and cap. Rows with equal s may still
carry different data. In this application Aᵢ = c Δᵢ. -/
noncomputable def adjusted (B c : K) (Δ s f a k : I → K) (W : I → K → K) (i : I) :=
  coeff B (2*f i-s i) (G c Δ f i) (W i 0) (k i) (a i)

noncomputable def testValue (B c : K) (Δ s f a k : I → K) (W : I → K → K)
    (i j : I) :=
  piece B (2*f i-s i) (G c Δ f i) (W i 0) (k i) (a i) (s j) (W i (s j))

variable {B c : K} {rows : List I} {p Δ P s f a k : I → K} {W : I → K → K}

/-- The pairwise value, including its branch switch, is represented by
one coefficient per row. It does not depend on the comparison index j. -/
theorem one_coefficient (pb : 0 < B) (c : K) (Δ s f a k : I → K) (W : I → K → K) :
    C B c Δ s f (adjusted B c Δ s f a k W) (fun i j => W i (s j)) =
      testValue B c Δ s f a k W := by
  funext i j
  unfold testValue
  rw [← form pb]
  unfold C adjusted R base
  grind

theorem at_zero (pb : 0 < B) (c : K) (Δ s f a k : I → K) (W : I → K → K)
    (i j : I) (hj : s j = 0) : -k i ≤ testValue B c Δ s f a k W i j := by
  unfold testValue
  rw [hj,← form pb]
  exact zero pb _ _ _ _ _

private theorem monotone {u v : I → K} (wt : ∀ i ∈ rows, 0 < p i)
    (le : ∀ i ∈ rows, u i ≤ v i) : E rows p u ≤ E rows p v := by
  induction rows with
  | nil => simp [E]
  | cons i rows ih =>
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (le i (by simp))
      (show 0 ≤ p i by have := wt i (by simp); grind)
    have h₂ := ih (fun j hj => wt j (by simp [hj])) (fun j hj => le j (by simp [hj]))
    simp only [E,List.map_cons,List.sum_cons] at h₂ ⊢
    grind

theorem budget_preserved (wt : ∀ i ∈ rows, 0 < p i) (B c : K)
    (Δ s f a k : I → K) (W : I → K → K) :
    E rows p a ≤ E rows p (adjusted B c Δ s f a k W) :=
  monotone wt (fun _ _ => raised _ _ _ _ _ _)

/-- Pair averaging after clipping. The original, unclipped mean adjustment
may be any number strictly greater than −1. -/
theorem aggregate {groups : List (List I)}
    (cover : groups.flatten = rows) (law : Partition groups p Δ P)
    (wt : ∀ i ∈ rows, 0 < p i) (mass : E rows p (fun _ => 1) = 1)
    (dpos : ∀ i ∈ rows, 0 < Δ i)
    (price : ∀ i ∈ rows, E rows p (fun j => W i (s j)) = P i)
    (pb : 0 < B) (pk : 0 < (columns groups : K)) (ratio : c = B/columns groups)
    (adjust : -1 < E rows p a)
    (test : ∀ i ∈ rows, ∀ j ∈ rows, 0 ≤ sym (testValue B c Δ s f a k W) i j) :
    E rows p s ≤ B ∧
    (E rows p s = B ↔ (∀ i ∈ rows, f i = U c Δ P i) ∧
      ∀ i ∈ rows, ∀ j ∈ rows, sym (testValue B c Δ s f a k W) i j = 0) := by
  have adj : -1 < E rows p (adjusted B c Δ s f a k W) := by
    have := budget_preserved wt B c Δ s f a k W
    grind
  have eq := one_coefficient pb c Δ s f a k W
  rw [← eq] at test ⊢
  exact from_columns (W:=fun i j => W i (s j)) cover law wt mass dpos price pb pk ratio adj test

#print axioms one_coefficient
#print axioms at_zero
#print axioms budget_preserved
#print axioms aggregate
end Clip
