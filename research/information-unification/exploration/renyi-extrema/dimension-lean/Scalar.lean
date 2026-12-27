import Extension
open Lean.Grind
namespace Dimension
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {φ h E : K → K} {H a w b t κ : K}

def threshold (φ h : K → K) (H V : K) :=
  h H + (H-1)*h 0 - (φ H + H-1)*V

/-- Exact, division-free test for the improvement, at any fixed H. -/
theorem gain_identity (h : K → K) (V : K) (z : Parameters φ H a w b) :
    H*φ H*(newValue h H a w V - V) = threshold φ h H V := by
  have hw : H*w = 1 := by have := z.atom; grind
  have ha : φ H*a = 1 := by have := z.unit; grind
  calc
    _ = (H-H*w)*(φ H-φ H*a)*V +
        (φ H*a)*((H*w)*h H + (H-H*w)*h 0) - H*φ H*V := by
          unfold newValue
          grind
    _ = _ := by rw [hw,ha]; unfold threshold; grind

theorem improves_iff (h : K → K) (V : K) (z : Parameters φ H a w b) :
    V < newValue h H a w V ↔ 0 < threshold φ h H V := by
  have hφ : 0 < φ H := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ a by have := z.rare.1; grind)
      (show 0 ≤ -(φ H) by grind)
    have := z.unit
    grind
  have pos := OrderedRing.mul_pos (show 0 < H by have := z.high; grind) hφ
  rw [← gain_identity h V z]
  constructor
  · intro step
    exact OrderedRing.mul_pos pos (by grind)
  · intro step
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ H*φ H by grind)
      (show 0 ≤ V-newValue h H a w V by grind)
    grind

theorem reciprocal {x : K} (hx : 1 < x) :
    0 < 1/x ∧ 1/x < 1 ∧ 1/x*x = 1 := by
  have h : 1/x*x = 1 := Field.div_mul_cancel (by grind)
  have nx : 0 ≤ x := by grind
  refine ⟨?_,?_,h⟩
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ -(1/x) by grind) nx
    grind
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ 1/x-1 by grind) nx
    grind

/-- Scalar facts needed from the real functions. The intended E is exp,
φ is the entropy cost and h is the normalized excess at order 1+t.
Only a quadratic lower bound on E is needed. -/
structure Inputs (φ h E : K → K) (t κ : K) : Prop where
  positive : 0 < t
  norm : κ = t*(1+t)
  roots : ∀ u : K, 0 ≤ u → ∃ b : K, b*b = u
  phi0 : φ 0 = 1
  phi1 : φ 1 = 0
  h0 : -2 ≤ h 0
  h1 : h 1 = 0
  growth : ∀ x : K, 0 ≤ x → x*x ≤ 2*E x
  phiExp : ∀ x : K, 2 ≤ x → φ (E x) = E x*x - E x + 1
  hExp : ∀ x : K, 2 ≤ x → κ*t*h (E x) =
    2*(E x*E (t*x) - (1+t)*E x + t - κ*φ (E x))

/-- Given any nonnegative m, the exponential lower bound suffices to
construct a point with h(H) > m φ(H), avoiding limiting arguments. -/
theorem large_point (s : Inputs φ h E t κ) {m : K} (hm : 0 ≤ m) :
    ∃ H, 1 < H ∧ H ≤ φ H ∧ m*φ H < h H := by
  have ht := s.positive
  have hk : 0 < κ := by rw [s.norm]; exact OrderedRing.mul_pos ht (by grind)
  have hkt := OrderedRing.mul_pos hk ht
  have ht2 := OrderedRing.mul_pos ht ht
  let C := 2*(1+t)+2*κ+κ*t*m
  have hC : 0 < C := by
    have := OrderedRing.mul_nonneg (show 0 ≤ κ*t by grind) hm
    unfold C
    grind
  let x := 2 + C/(t*t)
  have hdiv : C/(t*t)*(t*t) = C := Field.div_mul_cancel (by grind)
  have hx : 2 ≤ x := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ -(C/(t*t)) by unfold x at hn; grind)
      (show 0 ≤ t*t by grind)
    grind
  have hx0 : 0 ≤ x := by grind
  have hxx := OrderedRing.mul_nonneg (show 0 ≤ x-2 by grind) (show 0 ≤ x+2 by grind)
  have eh := s.growth x hx0
  have hH : 1 < E x := by grind
  have hH0 : 0 ≤ E x := by grind
  have hcost := s.phiExp x hx
  have e1 := OrderedRing.mul_le_mul_of_nonneg_left hx hH0
  have low : E x ≤ φ (E x) := by grind
  refine ⟨E x,hH,low,?_⟩
  have high : φ (E x) ≤ E x*x := by grind
  have e2 := OrderedRing.mul_le_mul_of_nonneg_left high (show 0 ≤ C by grind)
  have e3 := OrderedRing.mul_le_mul_of_nonneg_left low (show 0 ≤ 1+t by grind)
  have e4 := OrderedRing.mul_le_mul_of_nonneg_left
    (s.growth (t*x) (OrderedRing.mul_nonneg (by grind) hx0)) hH0
  have hx2 : C ≤ x*(t*t) := by unfold x; grind
  have e5 := OrderedRing.mul_le_mul_of_nonneg_left hx2 (OrderedRing.mul_nonneg hH0 hx0)
  have ga := s.hExp x hx
  apply Classical.byContradiction
  intro hn
  have e6 := OrderedRing.mul_le_mul_of_nonneg_left
    (show h (E x) ≤ m*φ (E x) by grind) (show 0 ≤ κ*t by grind)
  unfold C at e2 e5
  grind

#print axioms gain_identity
#print axioms improves_iff
#print axioms large_point
end Dimension
