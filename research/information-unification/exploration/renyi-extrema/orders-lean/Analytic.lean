import Pricing
open Lean.Grind
namespace OrderPricing
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- Scalar low-ratio inputs in unscaled units. D is the tangent gap
h(L)+λ(r−L)−h(r). The sharp comparison applies also when r=1. -/
def LowEstimate (φ h : K → K) (L slope r : K) : Prop :=
  let D := h L + slope*(r-L) - h r
  φ r ≤ 1 ∧ 0 ≤ D ∧ (φ L-φ r)*(φ L-φ r) ≤ D ∧
  (L ≤ r → 50*((φ L-φ r)*(φ L-φ r)) ≤ 33*D) ∧
  (φ r < φ L → L ≤ r)

/-- Scalar remainder and the cost comparison for the second displacement. -/
def Remainder (φ h : K → K) (t y : K) : Prop :=
  ∃ g, 3*h (1+y) ≤ 2*y*φ (1+y)-3*g*(φ (1+y)*φ (1+y)) ∧
    ((y < 0 ∧ 9*g = 5-3*t ∧ y*y ≤ 2*φ (1+y)) ∨
     (0 ≤ y ∧ 6*g = 2-t ∧ 20*(y*y) ≤ 69*φ (1+y)))

theorem scale_low {φ h : K → K} {s L slope x : K} (hs : 0 ≤ s)
    (raw : LowEstimate φ h L slope (1+x)) :
    Low s (s*φ L) L x (s*φ (1+x))
      (s*(h L+slope*(1-L))-(s*h (1+x)-(s*slope)*x)) := by
  obtain ⟨hc,hd,ha,hsharp,hmono⟩ := raw
  have sq := OrderedRing.mul_nonneg hs hs
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hc hs
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hd hs
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left ha sq
  refine ⟨by grind,by grind,by grind,?_⟩
  · intro order
    have low : φ (1+x) < φ L := by
      apply Classical.byContradiction
      intro hn
      have := OrderedRing.mul_le_mul_of_nonneg_left (show φ L ≤ φ (1+x) by grind) hs
      grind
    have h₄ := OrderedRing.mul_le_mul_of_nonneg_left (hsharp (hmono low)) sq
    exact ⟨hmono low,by grind⟩

theorem scale_second {φ h : K → K} {S t c y : K} (hS : 0 ≤ S)
    (cost : S*φ (1+y) = 1-c) (raw : Remainder φ h t y) :
    ∃ g, Second S t c y g ∧
      3*S*(S*h (1+y)) ≤ 2*S*y*(1-c)-3*g*((1-c)*(1-c)) := by
  obtain ⟨g,rem',cases'⟩ := raw
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left rem' (OrderedRing.mul_nonneg hS hS)
  refine ⟨g,?_,?_⟩
  · rcases cases' with ⟨hy,hg,hY⟩ | ⟨hy,hg,hY⟩
    · have := OrderedRing.mul_le_mul_of_nonneg_left hY hS
      exact Or.inl ⟨hy,hg,by grind⟩
    · have := OrderedRing.mul_le_mul_of_nonneg_left hY hS
      exact Or.inr ⟨hy,hg,by grind⟩
  · rw [← cost]
    grind

/-- All analytic inputs to the large-ratio implication. φ and h take actual
ratios. slope is the tangent slope at L, B the endpoint derivative in cost,
and X = H−1. The last field is (2) with the denominator cleared. -/
structure Estimates (φ h : K → K) (t s L slope B X β : K) : Prop where
  scale : 0 < s
  order : t ≤ 1
  shift : 0 ≤ β
  derivative : 0 ≤ B
  range : L ≤ 1
  contact : 0 ≤ φ L
  normal : φ 1 = 0 ∧ h 1 = 0
  anchor : s*φ (1+X) = 1
  price : 9*B*X*β = 2
  band : Band s β (s*φ L) L t
  low : ∀ r, 0 ≤ r → r ≤ 1 → LowEstimate φ h L slope r
  second : ∀ y, -1 ≤ y → 5*y ≤ 13 → Remainder φ h t y
  convex : ∀ x, 0 ≤ x → x ≤ X → φ (1+x)*X ≤ φ (1+X)*x
  chord : ∀ x, 0 ≤ x → x ≤ X →
    let c := s*φ (1+x)
    let F := s*(h L+slope*(1-L))
    (1-c)*((1-c)*F+c*B) ≤ F-s*(h (1+x)-slope*x)

/-- Extract the global lower bound on F from the sharp low gap at 1.
No independent assumption on F is needed. -/
theorem analytic_data {φ h : K → K} {t s L slope B X β : K}
    (est : Estimates φ h t s L slope B X β) :
    TailData s β (s*φ L) L t B X (s*(h L+slope*(1-L))) := by
  have hs := est.scale
  have hs' : 0 ≤ s := by grind
  obtain ⟨hc,hn⟩ := est.normal
  obtain ⟨_,hd,_,sharp,_⟩ := est.low 1 (by grind) (by grind)
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hd hs'
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (sharp est.range) (OrderedRing.mul_nonneg hs' hs')
  exact ⟨est.band,est.order,hs',est.shift,OrderedRing.mul_nonneg hs' est.contact,
    est.price,by grind,est.derivative,by grind⟩

/-- Two-column profile domain, including the range reductions from §2.
Each cost is evaluated at the ratio 1+x or 1+y. -/
def Feasible (φ : K → K) (s S X x y : K) : Prop :=
  -1 ≤ x ∧ x ≤ X ∧ -1 ≤ y ∧ 5*y ≤ 13 ∧
  0 ≤ φ (1+x) ∧ 0 ≤ φ (1+y) ∧ s*φ (1+x)+S*φ (1+y) = 1

theorem analytic_row {φ h : K → K} {t s S L slope B X β x y : K}
    (est : Estimates φ h t s L slope B X β) (hS : 0 ≤ S)
    (row : Feasible φ s S X x y) :
    TailRow s S (s*φ L) L t B X (s*(h L+slope*(1-L))) (s*slope) x y
      (s*h (1+x)) (S*h (1+y)) := by
  obtain ⟨hx,hX,hy,hY,hc,hd,eq⟩ := row
  have hs := est.scale
  have hs' : 0 ≤ s := by grind
  have h₁ := OrderedRing.mul_nonneg hS hd
  obtain ⟨g,sec,rem'⟩ := scale_second hS (show S*φ (1+y) = 1-s*φ (1+x) by grind)
    (est.second y hy hY)
  refine ⟨hx,s*φ (1+x),g,OrderedRing.mul_nonneg hs' hc,by grind,sec,rem',?_,?_⟩
  · intro hl
    exact scale_low hs' (est.low (1+x) (by grind) (by grind))
  · intro hr
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (est.convex x hr hX) hs'
    have h₃ := congrArg (fun z => z*x) est.anchor
    have ch := est.chord x hr hX
    exact ⟨by grind,by grind⟩

/-- Main result. From the explicit scalar hypotheses and feasible rows
derive the bound on the unpriced expected sum of the two gains. -/
theorem analytic_tail {φ h : K → K} {t s S L slope B X β : K} {rows : List (Atom K)}
    (est : Estimates φ h t s L slope B X β) (hS : 0 < S)
    (balance : Balanced rows) (support : ∀ r ∈ rows, Feasible φ s S X r.x r.y) :
    mean rows (fun x y => s*h (1+x)+S*h (1+y)) ≤ s*(h L+slope*(1-L)) :=
  tail_mean (f:=fun x => s*h (1+x)) (h:=fun y => S*h (1+y)) (P:=s*slope)
    (analytic_data est) hS balance (fun r hr => analytic_row est (by grind) (support r hr))

#print axioms scale_low
#print axioms scale_second
#print axioms analytic_data
#print axioms analytic_row
#print axioms analytic_tail
end OrderPricing
