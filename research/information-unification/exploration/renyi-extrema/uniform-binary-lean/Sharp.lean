import Shape
open Lean.Grind
namespace BinaryUpper

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

variable {a b t M α : K}

def quad (a b : K) := a*a-a*b+b*b

/-- Equal Shannon costs and two elementary bounds suffice in place of
inverting the low-ratio branch through its singular endpoint. -/
theorem equal_cost {τ : K} (ha : 0 < a) (hb : 0 < b)
    (hi : 12*τ ≤ 6*a*a - 2*a*a*a + a*a*a*a)
    (lo : 6*b*b + 2*b*b*b ≤ 12*τ) :
    2*quad a b - a*a*a ≤ 6*(a-b) := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (show 0 < a+b by grind)
    (show 0 < 2*quad a b - a*a*a - 6*(a-b) by grind)
  have := OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos ha ha) ha) hb
  unfold quad at *
  grind

/-- The factor 3t-5 is exact. The hypothesis on a is strict. -/
theorem leading_positive (ha : 0 < a) (ht : 5 < 3*t)
    (small : (8*t+12*M)*a < 3*t*(3*t-5))
    (cost : 2*quad a b - a*a*a ≤ 6*(a-b)) :
    0 < 4*t*(a-b) + t*(t-3)*quad a b - M*a*a*a := by
  have pt : 0 < t := by grind
  have pg := OrderedRing.mul_pos pt (show 0 < 3*t-5 by grind)
  have sq : 0 ≤ (a-2*b)*(a-2*b) := by
    by_cases h : 0 ≤ a-2*b
    · exact OrderedRing.mul_nonneg h h
    have := OrderedRing.mul_nonneg (show 0 ≤ -(a-2*b) by grind) (show 0 ≤ -(a-2*b) by grind)
    grind
  have low : 3*a*a ≤ 4*quad a b := by unfold quad; grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left low (show 0 ≤ t*(3*t-5) by grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left cost (show 0 ≤ t by grind)
  have h₃ := OrderedRing.mul_pos (OrderedRing.mul_pos ha ha)
    (show 0 < 3*t*(3*t-5)-(8*t+12*M)*a by grind)
  grind

/-- Cleared lower bound for the weighted Taylor comparison. The
weights b and a give a centered displacement taking values a and -b. -/
theorem polynomial_merge {x y : K} (ha : 0 < a) (hb : 0 < b) (ab : b ≤ a)
    (nonneg : 0 ≤ M)
    (high : 4*t*a^3 + t*(t-3)*a^4 - M*a^5 ≤ 24*x)
    (low : -4*t*b^3 + t*(t-3)*b^4 - M*b^5 ≤ 24*y) :
    (a+b)*a*b*(4*t*(a-b) + t*(t-3)*quad a b - M*a*a*a) ≤ 24*(b*x+a*y) := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left high (show 0 ≤ b by grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left low (show 0 ≤ a by grind)
  have h₃ := OrderedRing.mul_nonneg (show 0 ≤ a-b by grind)
    (show 0 ≤ a*a+a*b+b*b by
      have := OrderedRing.mul_pos ha ha
      have := OrderedRing.mul_pos ha hb
      have := OrderedRing.mul_pos hb hb
      grind)
  have h₄ := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg nonneg (show 0 ≤ a*b*b by
      have := OrderedRing.mul_pos (OrderedRing.mul_pos ha hb) hb
      grind)) h₃
  unfold quad
  grind

/-- Finite sign test for the obstruction at every α>8/3. No limit is
used. U and V are the normalized powers evaluated at 1+a and 1-b. -/
theorem sharp_direction {τ U V : K} (order : 8 < 3*α) (id : t=α-1)
    (ha : 0 < a) (hb : 0 < b) (ab : b ≤ a) (nonneg : 0 ≤ M)
    (small : (8*t+12*M)*a < 3*t*(3*t-5))
    (hi : 12*τ ≤ 6*a*a - 2*a*a*a + a*a*a*a)
    (lo : 6*b*b + 2*b*b*b ≤ 12*τ)
    (high : 4*t*a^3 + t*(t-3)*a^4 - M*a^5 ≤ 24*(U-τ))
    (low : -4*t*b^3 + t*(t-3)*b^4 - M*b^5 ≤ 24*(V-τ)) :
    (a+b)*τ < b*U+a*V := by
  have lead := leading_positive ha (show 5 < 3*t by grind) small (equal_cost ha hb hi lo)
  have := OrderedRing.mul_pos (OrderedRing.mul_pos
    (OrderedRing.mul_pos (show 0 < a+b by grind) ha) hb) lead
  have := polynomial_merge ha hb ab nonneg high low
  grind

#print axioms equal_cost
#print axioms leading_positive
#print axioms polynomial_merge
#print axioms sharp_direction
end BinaryUpper
