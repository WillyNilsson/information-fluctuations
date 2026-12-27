import Pricing
open Lean.Grind
namespace OrderPricing
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- At X ≤ 3/8 use x² ≤ X² c and y² ≤ X² (1−c). The cubic identity
is expressed directly in c, so the proof needs no square roots. -/
theorem small_row {x y c f h : K}
    (hx : 64*(x*x) ≤ 9*c) (hy : 64*(y*y) ≤ 9*(1-c))
    (hf : 3*f ≤ 2*c*x) (hh : 3*h ≤ 2*(1-c)*y) :
    8*(f+h) ≤ 1+4*x+4*y := by
  let a := (4*c-3)*x
  let b := (4*(1-c)-3)*y
  have ha := OrderedRing.mul_le_mul_of_nonneg_left hx
    (OrderedRing.sq_nonneg (a:=4*c-3))
  have hb := OrderedRing.mul_le_mul_of_nonneg_left hy
    (OrderedRing.sq_nonneg (a:=4*(1-c)-3))
  have h₁ : 64*(a*a+b*b) ≤ 9 := by unfold a b; grind
  have h₂ := OrderedRing.sq_nonneg (a:=a-b)
  have h₃ := OrderedRing.sq_nonneg (a:=4*(a+b)-3)
  have h₄ : 4*(a+b) ≤ 3 := by grind
  unfold a b at h₄
  grind

/-- One rare column is included by using y = h = 0. -/
theorem small_mean {rows : List (Atom K)} {f h : K → K}
    (balance : Balanced rows)
    (support : ∀ r ∈ rows, ∃ c, 64*(r.x*r.x) ≤ 9*c ∧ 64*(r.y*r.y) ≤ 9*(1-c) ∧
       3*f r.x ≤ 2*c*r.x ∧ 3*h r.y ≤ 2*(1-c)*r.y) :
    8*mean rows (fun x y => f x+h y) ≤ 1 := by
  refine cancel (P:=4) (Q:=4) balance ?_
  intro r hr
  obtain ⟨_,hx,hy,hf,hh⟩ := support r hr
  exact small_row hx hy hf hh

/-- Division-free certificate for the supremum of A v−B v² on [0,V].
The first case uses a vertex bound. The second uses the right endpoint. -/
def Quad (A B V T : K) : Prop :=
  (0 < B ∧ A*A ≤ 4*B*T) ∨
  ((B ≤ 0 ∨ 2*B*V ≤ A) ∧ A*V-B*(V*V) ≤ T)

theorem quad_bound {A B v V T : K}
    (ha : 0 ≤ A) (hv : 0 ≤ v) (hu : v ≤ V) (q : Quad A B V T) :
    A*v-B*(v*v) ≤ T := by
  rcases q with ⟨hb,hT⟩ | ⟨hb,hT⟩
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos hb (show 0 < A*v-B*(v*v)-T by grind)
    have sq := OrderedRing.sq_nonneg (a:=A-2*B*v)
    grind
  · have h₁ : 0 ≤ A-B*(V+v) := by
      by_cases h : B ≤ 0
      · have := OrderedRing.mul_nonneg (show 0 ≤ -B by grind) (show 0 ≤ V+v by grind)
        grind
      · have := OrderedRing.mul_nonneg (show 0 ≤ B by grind) (show 0 ≤ V-v by grind)
        grind
    have h₂ := OrderedRing.mul_nonneg (show 0 ≤ V-v by grind) h₁
    grind

/-- r = √(1−c), v = 1/√S, a = b−c. A is the upward-rounded linear
coefficient used by the compact checker. Both rational constants are checked. -/
def MixedBox (a y v r A : K) : Prop :=
  (0 ≤ y ∧ 20*(y*y) ≤ 69*((r*v)*(r*v)) ∧ 124*a*r ≤ 100*A) ∨
  (y ≤ 0 ∧ y*y ≤ 2*((r*v)*(r*v)) ∧ 943*(-a)*r ≤ 1000*A)

theorem linear_bound {a y v r A : K} (hv : 0 ≤ v) (hr : 0 ≤ r) (ha : 0 ≤ A)
    (box : MixedBox a y v r A) : 2*a*y ≤ 3*A*v := by
  have av := OrderedRing.mul_nonneg ha hv
  have rv := OrderedRing.mul_nonneg hr hv
  rcases box with ⟨hy,hY,hA⟩ | ⟨hy,hY,hA⟩
  · have h₁ : 200*y ≤ 372*(r*v) := by
      apply Classical.byContradiction
      intro hn
      have := OrderedRing.mul_pos (show 0 < 200*y-372*(r*v) by grind)
        (show 0 < 200*y+372*(r*v) by grind)
      have sq := OrderedRing.sq_nonneg (a:=r*v)
      grind
    by_cases h : 0 ≤ a
    · have h₂ := OrderedRing.mul_le_mul_of_nonneg_left h₁ h
      have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hA hv
      grind
    · have := OrderedRing.mul_nonneg (show 0 ≤ -a by grind) hy
      grind
  · have h₁ : 2000*(-y) ≤ 2829*(r*v) := by
      apply Classical.byContradiction
      intro hn
      have := OrderedRing.mul_pos (show 0 < 2000*(-y)-2829*(r*v) by grind)
        (show 0 < 2000*(-y)+2829*(r*v) by grind)
      have sq := OrderedRing.sq_nonneg (a:=r*v)
      grind
    by_cases h : 0 ≤ a
    · have := OrderedRing.mul_nonneg h (show 0 ≤ -y by grind)
      grind
    · have h₂ := OrderedRing.mul_le_mul_of_nonneg_left h₁ (show 0 ≤ -a by grind)
      have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hA hv
      grind

/-- P = s p, J = δ s. The analytic input is the scalar remainder in
the second gain h. Variables W,A,B,V encode outward enclosures in one leaf.
The threshold and prices are independent of the leaf and the row. -/
def Leaf (P J b v T x y f h : K) : Prop :=
  ∃ c g r W A B V, 0 ≤ r ∧ r*r = 1-c ∧ 0 ≤ A ∧ v ≤ V ∧
    3*h ≤ 2*(1-c)*y-3*g*((1-c)*(1-c))*(v*v) ∧
    f-P*x ≤ W ∧ B ≤ g*((1-c)*(1-c))+J*x ∧
    MixedBox (b-c) y v r A ∧ Quad A B V (T-W)

theorem compact_row {P J b v T x y f h : K} (hv : 0 ≤ v)
    (leaf : Leaf P J b v T x y f h) :
    3*(f+h) ≤ 3*T+(3*P+3*J*(v*v))*x+2*(1-b)*y := by
  obtain ⟨c,g,r,W,A,B,V,hr,_,ha,hu,rem',base,shift,box,quad⟩ := leaf
  have h₁ := linear_bound hv hr ha box
  have h₂ := quad_bound ha hv hu quad
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right shift (OrderedRing.mul_nonneg hv hv)
  grind

/-- Conditional certificate replay. No assumption on support size is needed.
The case v=0 includes the single rare column with y=h=0. -/
theorem compact_mean {rows : List (Atom K)} {P J b v T : K} {f h : K → K}
    (hv : 0 ≤ v) (balance : Balanced rows)
    (cover : ∀ r ∈ rows, Leaf P J b v T r.x r.y (f r.x) (h r.y)) :
    mean rows (fun x y => f x+h y) ≤ T := by
  have h₁ := cancel (R:=3) (T:=3*T) (P:=3*P+3*J*(v*v)) (Q:=2*(1-b))
    (f:=fun x y => f x+h y) balance (fun r hr => compact_row hv (cover r hr))
  grind

#print axioms small_row
#print axioms small_mean
#print axioms quad_bound
#print axioms linear_bound
#print axioms compact_row
#print axioms compact_mean
end OrderPricing
