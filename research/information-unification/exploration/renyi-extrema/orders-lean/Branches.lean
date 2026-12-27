import Bounds
open Lean.Grind
namespace OrderPricing
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- Algebraic consequences of the scalar cost estimate on the second ratio.
The associated gain remainder is used separately in the main theorem. -/
def Second (S t c y g : K) : Prop :=
  (y < 0 ∧ 9*g = 5-3*t ∧ S*(y*y) ≤ 2*(1-c)) ∨
  (0 ≤ y ∧ 6*g = 2-t ∧ 20*S*(y*y) ≤ 69*(1-c))

/-- The gap estimates are in scaled units, since c−m is a scaled cost
difference and d is s times the tangent gap. -/
def Low (s m L x c d : K) : Prop :=
  c ≤ s ∧ 0 ≤ d ∧ (m-c)*(m-c) ≤ s*d ∧
  (c < m → L ≤ 1+x ∧ 50*((m-c)*(m-c)) ≤ 33*s*d)

/-- Low ratio branch. Numeric tables, monotonicity and mixed-term absorption
are checked in the ordered field, including the boundary y = 0. -/
theorem low_branch {s S β m L t x y c d g : K} (band : Band s β m L t)
    (ht : t ≤ 1) (hb : 0 ≤ β) (hS : 0 ≤ S) (hs : 0 ≤ s)
    (hx : -1 ≤ x) (second : Second S t c y g) (low : Low s m L x c d) :
    2*S*((m-c)*y) ≤ 3*(S*d+(β*x+g*((1-c)*(1-c)))) := by
  obtain ⟨hc,hd,ha,hsharp⟩ := low
  have v : 0 ≤ 1-c := by unfold Band at band; grind
  have sd := OrderedRing.mul_nonneg hs hd
  have av := OrderedRing.mul_nonneg hs v
  have aa : 0 ≤ (m-c)*(m-c) := by
    have := OrderedRing.sq_nonneg (a:=m-c)
    grind
  rcases second with ⟨hy,hg,hY⟩ | ⟨hy,hg,hY⟩
  · have u := low_credit band ht hb hx hc (Or.inl hg)
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right u hd
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hY aa
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_right ha v
    have h₄ := OrderedRing.mul_nonneg sd v
    exact mixed hS hd (by grind) (by grind)
  · by_cases hm : c < m
    · obtain ⟨hL,hgap⟩ := hsharp hm
      have u := low_credit band ht hb hx hc (Or.inr ⟨hg,by grind,hL⟩)
      have h₁ := OrderedRing.mul_le_mul_of_nonneg_right u hd
      have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hY aa
      have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hgap v
      have h₄ := OrderedRing.mul_nonneg sd v
      exact mixed hS hd (by grind) (by grind)
    · have h₁ := OrderedRing.mul_nonneg (show 0 ≤ c-m by grind) hy
      exact no_mixed hS hd (credit_nonneg band ht hb hx hc hg) (by grind)

/-- The upper-branch chord gives d ≥ (1−c)((1−c)F+cB). With c ≥ m
only its B term is required. The price β is fixed by 9BXβ = 2. -/
theorem high_negative {S β m X B x y c d g : K}
    (hS : 0 ≤ S) (hb : 0 ≤ β) (hB : 0 ≤ B) (hg : 0 ≤ g)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (hu : c ≤ 1) (hx : 0 ≤ x)
    (hY : S*(y*y) ≤ 2*(1-c)) (order : m ≤ c)
    (slope : 9*B*X*β = 2) (bound : c*X ≤ x)
    (chord : (1-c)*c*B ≤ d) :
    2*S*((m-c)*y) ≤ 3*(S*d+(β*x+g*((1-c)*(1-c)))) := by
  have v : 0 ≤ 1-c := by grind
  have h₁ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg v hc) hB
  have hd : 0 ≤ d := by grind
  have bx := OrderedRing.mul_nonneg hb hx
  have gv := OrderedRing.mul_nonneg hg (OrderedRing.mul_nonneg v v)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right chord bx
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right bound (OrderedRing.mul_nonneg h₁ hb)
  have h₄ := congrArg (fun z => z*((1-c)*c*c)) slope
  have h₅ := OrderedRing.mul_nonneg hd gv
  have h₆ := OrderedRing.mul_nonneg hm (show 0 ≤ 2*c-m by grind)
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_right
    (show (m-c)*(m-c) ≤ c*c by grind) v
  have h₈ := OrderedRing.mul_le_mul_of_nonneg_left hY
    (show 0 ≤ (m-c)*(m-c) by have := OrderedRing.sq_nonneg (a:=m-c); grind)
  exact mixed hS hd (by grind) (by grind)

/-- For c ≤ m use the other chord term. Here m ≤ .24 gives
240γ(1−c)^2 ≥ 23, and the low gap at 1 gives F ≥ 4m². -/
theorem high_positive {S s β m F x y c d g : K}
    (hS : 0 ≤ S) (hb : 0 ≤ β) (hg : 1 ≤ 6*g) (hf : 0 ≤ F)
    (hm : 100*m ≤ 24) (hs : 1000*s ≤ 354) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hY : 20*S*(y*y) ≤ 69*(1-c)) (order : c ≤ m)
    (gap : 50*(m*m) ≤ 33*s*F) (chord : (1-c)*(1-c)*F ≤ d) :
    2*S*((m-c)*y) ≤ 3*(S*d+(β*x+g*((1-c)*(1-c)))) := by
  have v : 0 ≤ 1-c := by grind
  have vv := OrderedRing.mul_nonneg v v
  have sq : 0 ≤ (m-c)*(m-c) := by have := OrderedRing.sq_nonneg (a:=m-c); grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hs hf
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (show 4*(m*m) ≤ F by grind) vv
  have h₃ := OrderedRing.mul_nonneg hc (show 0 ≤ 1-m by grind)
  have h₄ := OrderedRing.mul_nonneg (show 0 ≤ m*(1-c)-(m-c) by grind)
    (show 0 ≤ m*(1-c)+(m-c) by grind)
  have hd : 4*((m-c)*(m-c)) ≤ d := by grind
  have bx := OrderedRing.mul_nonneg hb hx
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_right hg vv
  have h₆ := OrderedRing.mul_nonneg (show 0 ≤ 100*(1-c)-76 by grind) v
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_left
    (show 23 ≤ 240*(β*x+g*((1-c)*(1-c))) by grind) (show 0 ≤ d by grind)
  have h₈ := OrderedRing.mul_le_mul_of_nonneg_left (show 20*S*(y*y) ≤ 69 by grind) sq
  exact mixed hS (by grind) (by grind) (by grind)

#print axioms low_branch
#print axioms high_negative
#print axioms high_positive
end OrderPricing
