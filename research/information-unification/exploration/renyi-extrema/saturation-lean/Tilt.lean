import Grid
open Lean.Grind
namespace Saturation.Table
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {J A : Type}

/-- x is high cost, y is low cost, b is low priced gain. On a high
coordinate, y and b vanish. On a low coordinate, x vanishes. -/
structure Split (s : Table J A K) (x y b : J → K) : Prop where
  high_cost : ∀ j ∈ s.cols, 0 ≤ x j
  low_cost : ∀ j ∈ s.cols, 0 ≤ y j
  unit : total s.cols x + total s.cols y = 1
  exclusive : ∀ j ∈ s.cols, 0 < x j → y j = 0 ∧ b j = 0
  envelope : ∀ t, ∀ j ∈ s.cols, b j ≤ s.mu t*y j+s.D t j

variable {s : Table J A K} {x y b : J → K}

/-- The slack of the summed low envelope includes the full D at each
absent low coordinate. This avoids any assumption of distinct labels. -/
theorem reserve (row : s.Split x y b) (t : A) {j : J} (hj : j ∈ s.cols) (pos : 0 < x j) :
    total s.cols b ≤ s.mu t * (1-total s.cols x) + s.others j t := by
  let f := fun l => s.mu t*y l+s.D t l-b l
  have hn : ∀ l ∈ s.cols, 0 ≤ f l := by
    intro l hl
    have := row.envelope t l hl
    unfold f
    grind
  have h := bound_member hn hj
  obtain ⟨hy,hb⟩ := row.exclusive j hj pos
  unfold f at h
  rw [minus,plus,scale,hy,hb] at h
  have hz : 1-total s.cols x = total s.cols y := by have := row.unit; grind
  unfold others
  rw [hz]
  grind

/-- Move all high cost to a single active column for the purpose of the
bound. This conclusion is available for every choice of active column. -/
theorem concentrated (ok : s.Valid) (row : s.Split x y b) {j : J}
    (hj : j ∈ s.cols) (pos : 0 < x j) :
    s.g j (total s.cols x) + total s.cols b ≤ s.T := by
  have size := bound_member row.high_cost hj
  have unit := row.unit
  have ly := nonneg row.low_cost
  obtain ⟨t,upper⟩ := at_cost ok hj (show 0 < total s.cols x by grind) (by grind)
  have := reserve row t hj pos
  grind

/-- A direct convex combination. No maximum, strict convexity, or
compactness assumption is used, even with many simultaneous highs. -/
theorem split_bound (ok : s.Valid) (row : s.Split x y b) :
    total s.cols (fun j => s.g j (x j) + b j) ≤ s.T := by
  rw [plus]
  let U := total s.cols x
  let B := total s.cols b
  have hx : 0 ≤ U := nonneg row.high_cost
  have hy := nonneg row.low_cost
  have eq : U + total s.cols y = 1 := row.unit
  have upper : U ≤ 1 := by grind
  by_cases hu : 0 < U
  · have main : total s.cols (fun j => U*s.g j (x j)) ≤
        total s.cols (fun j => (s.T-B)*x j) := by
      apply mono
      intro j hj
      have small : x j ≤ U := bound_member row.high_cost hj
      have h := row.high_cost j hj
      by_cases pos : 0 < x j
      · have cv := ok.convex j hj 0 (x j) U (Std.le_refl _) h small upper
        rw [ok.zero j hj] at cv
        have hi : s.g j U+B ≤ s.T := concentrated ok row hj pos
        have cmp := OrderedRing.mul_le_mul_of_nonneg_left
          (show s.g j U ≤ s.T-B by grind) h
        grind
      · rw [show x j = 0 by grind,ok.zero j hj]
        grind
    rw [scale,scale] at main
    change U * total s.cols (fun j => s.g j (x j)) ≤ (s.T-B)*U at main
    change total s.cols (fun j => s.g j (x j)) + B ≤ s.T
    apply cancel_positive hu
    grind
  · obtain ⟨t,bound⟩ := ok.all_low
    have lows := mono (js:=s.cols) (f:=b) (g:=fun j => s.mu t*y j+s.D t j)
      (row.envelope t)
    rw [plus,scale,show total s.cols y = 1 by grind] at lows
    have high : total s.cols (fun j => s.g j (x j)) ≤ total s.cols (fun j => 0*x j) := by
      apply mono
      intro j hj
      have small : x j ≤ U := bound_member row.high_cost hj
      have := row.high_cost j hj
      rw [show x j = 0 by grind,ok.zero j hj]
      grind
    rw [scale] at high
    grind

#print axioms reserve
#print axioms concentrated
#print axioms split_bound
end Saturation.Table
