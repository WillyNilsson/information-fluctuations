import Std
open Lean.Grind
namespace OrderPricing
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- The two rows of the scale table in Section 3, with m = c_*.
The inputs come from the analytic estimates on H and the tangent at L. -/
def Band (s β m L t : K) : Prop :=
  (1000*s ≤ 354 ∧ 1000*β ≤ 89 ∧ 100*m ≤ 24 ∧ 1 ≤ 10*L ∧ 256*t ≤ 103) ∨
  (1000*s ≤ 199 ∧ 1000*β ≤ 54 ∧ 1000*m ≤ 199)

/-- On x ≤ 0 the second inequality is needed only for a positive mixed
term with y ≥ 0. The coefficient 228/100 dominates 2 and .66 × 3.45. -/
theorem low_credit {s β m L t x c g : K} (band : Band s β m L t)
    (ht : t ≤ 1) (hb : 0 ≤ β) (hx : -1 ≤ x) (hc : c ≤ s)
    (cases' : (9*g = 5-3*t) ∨ (6*g = 2-t ∧ c ≤ m ∧ L ≤ 1+x)) :
    228*s*(1-c) ≤ 900*(β*x+g*((1-c)*(1-c))) := by
  have v : 0 ≤ 1-c := by unfold Band at band; grind
  have w := OrderedRing.mul_nonneg v v
  have b := OrderedRing.mul_nonneg hb (show 0 ≤ x+1 by grind)
  rcases band with ⟨hs,hβ,hm,hL,hT⟩ | ⟨hs,hβ,hm⟩
  · rcases cases' with hg | ⟨hg,hc',hx'⟩
    · have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hs v
      have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (show 420 ≤ 1000*g by grind) w
      have h₃ := OrderedRing.mul_nonneg (show 0 ≤ 1000*(1-c)-646 by grind) v
      grind
    · have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hs v
      have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (show 266 ≤ 1000*g by grind) w
      have h₃ := OrderedRing.mul_nonneg (show 0 ≤ 100*(1-c)-76 by grind) v
      have h₄ := OrderedRing.mul_nonneg hb (show 0 ≤ 10*x+9 by grind)
      grind
  · have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hs v
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (show 1 ≤ 6*g by grind) w
    have h₃ := OrderedRing.mul_nonneg (show 0 ≤ 1000*(1-c)-801 by grind) v
    grind

theorem credit_nonneg {s β m L t x c g : K} (band : Band s β m L t)
    (ht : t ≤ 1) (hb : 0 ≤ β) (hx : -1 ≤ x) (hc : c ≤ s)
    (hg : 6*g = 2-t) : 0 ≤ β*x+g*((1-c)*(1-c)) := by
  have v : 0 ≤ 1-c := by unfold Band at band; grind
  have w := OrderedRing.mul_nonneg v v
  have b := OrderedRing.mul_nonneg hb (show 0 ≤ x+1 by grind)
  rcases band with ⟨hs,hβ,hm,hL,hT⟩ | ⟨hs,hβ,hm⟩
  · have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (show 266 ≤ 1000*g by grind) w
    have h₃ := OrderedRing.mul_nonneg (show 0 ≤ 1000*(1-c)-646 by grind) v
    grind
  · have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (show 1 ≤ 6*g by grind) w
    have h₃ := OrderedRing.mul_nonneg (show 0 ≤ 1000*(1-c)-801 by grind) v
    grind

/-- Absorb the mixed term by a scaled square completion.
d = F−A and u = β x + γ(1−c)^2. -/
theorem mixed {S d u a y : K} (hS : 0 ≤ S) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (bound : a*a * (S*(y*y)) ≤ 9*d*u) :
    2*S*(a*y) ≤ 3*(S*d+u) := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left bound hS
  have h₀ := OrderedRing.mul_nonneg hS hd
  apply Classical.byContradiction
  intro hn
  have pos := OrderedRing.mul_pos
    (show 0 < 2*S*(a*y)-3*(S*d+u) by grind)
    (show 0 < 2*S*(a*y)+3*(S*d+u) by grind)
  have sq := OrderedRing.sq_nonneg (a:=S*d-u)
  grind

/-- Covers either sign convention when the mixed term is nonpositive. -/
theorem no_mixed {S d u a y : K} (hS : 0 ≤ S) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (ha : a*y ≤ 0) : 2*S*(a*y) ≤ 3*(S*d+u) := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left ha hS
  have h₀ := OrderedRing.mul_nonneg hS hd
  grind

#print axioms low_credit
#print axioms credit_nonneg
#print axioms mixed
end OrderPricing
