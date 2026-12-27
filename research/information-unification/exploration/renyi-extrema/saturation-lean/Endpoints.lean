import Average
open Lean.Grind
namespace Saturation
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

private theorem quadratic {x l r q D : K} (lo : l ≤ x) (hi : x ≤ r)
    (left : l*l+q*l ≤ D) (right : r*r+q*r ≤ D) : x*x+q*x ≤ D := by
  rcases (Std.le_total : x+l+q ≤ 0 ∨ 0 ≤ x+l+q) with h | h
  · have := OrderedRing.mul_nonneg (show 0 ≤ x-l by grind) (show 0 ≤ -(x+l+q) by grind)
    grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ r-x by grind) (show 0 ≤ r+x+q by grind)
    grind

variable {P z c w μ D : K}

/-- Two outward endpoints suffice for the high root. -/
theorem high_box {l r : K} (lo : l ≤ z) (hi : z ≤ r)
    (left : priced P l c ≤ D) (right : priced P r c ≤ D) : priced P z c ≤ D := by
  unfold priced raw at *
  have := quadratic (q:=-P) (D:=D+2*c) lo hi (by grind) (by grind)
  grind

/-- In the infinite band the price is the upper high root at unit cost. -/
theorem high_cap (pos : 0 ≤ z) (cap : z ≤ P) (check : -2*c ≤ D) :
    priced P z c ≤ D := by
  have := OrderedRing.mul_nonneg pos (show 0 ≤ P-z by grind)
  unfold priced raw
  grind

/-- The tangent needs to bound the actual low cost only at the tested point.
The stored endpoint floors L,R may be weakened independently. -/
theorem low_tangent {l r α β L R : K} (lo : l ≤ w) (hi : w ≤ r)
    (tilt : -2 ≤ μ) (line : α*w+β ≤ c)
    (floorL : L ≤ α*l+β) (floorR : R ≤ α*r+β)
    (left : l*l+P*l-(2+μ)*L ≤ D) (right : r*r+P*r-(2+μ)*R ≤ D) :
    priced P (-w) c ≤ μ*c+D := by
  have hp : 0 ≤ 2+μ := by grind
  have hl := OrderedRing.mul_le_mul_of_nonneg_left floorL hp
  have hr := OrderedRing.mul_le_mul_of_nonneg_left floorR hp
  have hc := OrderedRing.mul_le_mul_of_nonneg_left line hp
  have h := quadratic (q:=P-(2+μ)*α) (D:=D+(2+μ)*β) lo hi (by grind) (by grind)
  unfold priced raw
  grind

theorem low_cap {W C : K} (hw : 0 ≤ w) (hw' : w ≤ W) (hp : 0 ≤ P)
    (tilt : μ ≤ -2) (cap : c ≤ C) (bound : W*W+P*W+(-2-μ)*C ≤ D) :
    priced P (-w) c ≤ μ*c+D := by
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ W-w by grind) (show 0 ≤ W+w+P by grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left cap (show 0 ≤ -2-μ by grind)
  unfold priced raw
  grind

/-- Infinite band. η can be the positive part of −2−μ. The scaled test
is D ≥ 1/2500 + 1/5 + η/2500. -/
theorem low_tail {v η : K} (hv : 50 ≤ v) (hw : 0 ≤ w) (cap : v*w ≤ 1)
    (hp : 5*P ≤ v) (hc : 0 ≤ c) (hc' : v*v*c ≤ 1)
    (he : 0 ≤ η) (he' : -2-μ ≤ η) (bound : 501+η ≤ 2500*D) :
    priced P (-w) c ≤ μ*c+D := by
  have hw' := OrderedRing.mul_le_mul_of_nonneg_left hv hw
  have hh := OrderedRing.mul_nonneg (show 0 ≤ 1-50*w by grind) (show 0 ≤ 1+50*w by grind)
  have ht := OrderedRing.mul_le_mul_of_nonneg_left hp hw
  have vv := OrderedRing.mul_nonneg (show 0 ≤ v-50 by grind) (show 0 ≤ v+50 by grind)
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (show 2500 ≤ v*v by grind) hc
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left he' hc
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left (show 2500*c ≤ 1 by grind) he
  unfold priced raw
  grind

/-- Witness types separate the analytic interval obligations and the
arithmetic checks from the subsequent summation proof. -/
inductive High (P z c D : K) : Prop
  | finite {l r : K} : l ≤ z → z ≤ r → priced P l c ≤ D → priced P r c ≤ D → High P z c D
  | tail : 0 ≤ z → z ≤ P → -2*c ≤ D → High P z c D

inductive Low (P w c μ D : K) : Prop
  | tangent {l r α β L R : K} : l ≤ w → w ≤ r → -2 ≤ μ → α*w+β ≤ c →
      L ≤ α*l+β → R ≤ α*r+β → l*l+P*l-(2+μ)*L ≤ D → r*r+P*r-(2+μ)*R ≤ D → Low P w c μ D
  | cap {W C : K} : 0 ≤ w → w ≤ W → 0 ≤ P → μ ≤ -2 → c ≤ C →
      W*W+P*W+(-2-μ)*C ≤ D → Low P w c μ D
  | tail {v η : K} : 50 ≤ v → 0 ≤ w → v*w ≤ 1 → 5*P ≤ v → 0 ≤ c → v*v*c ≤ 1 →
      0 ≤ η → -2-μ ≤ η → 501+η ≤ 2500*D → Low P w c μ D

theorem High.bound (witness : High P z c D) : priced P z c ≤ D := by
  cases witness with
  | finite a b d e => exact high_box a b d e
  | tail a b d => exact high_cap a b d

theorem Low.bound (witness : Low P w c μ D) : priced P (-w) c ≤ μ*c+D := by
  cases witness with
  | tangent a b d e f g h i => exact low_tangent a b d e f g h i
  | cap a b d e f g => exact low_cap a b d e f g
  | tail a b d e f g h i j => exact low_tail a b d e f g h i j

#print axioms High.bound
#print axioms Low.bound
end Saturation
