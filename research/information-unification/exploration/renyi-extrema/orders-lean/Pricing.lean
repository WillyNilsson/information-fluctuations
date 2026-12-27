import Branches
open Lean.Grind
namespace OrderPricing
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

structure Atom (K : Type) where
  p : K
  x : K
  y : K

def mean (rows : List (Atom K)) (f : K → K → K) : K :=
  (rows.map (fun r => r.p * f r.x r.y)).sum

def Balanced (rows : List (Atom K)) : Prop :=
  (∀ r ∈ rows, 0 ≤ r.p) ∧ mean rows (fun _ _ => 1) = 1 ∧
  mean rows (fun x _ => x) = 0 ∧ mean rows (fun _ y => y) = 0

/-- Cancel common prices over arbitrary finite supports. The factor R
allows division-free proofs while the price coefficients remain fixed. -/
theorem cancel {rows : List (Atom K)} {R P Q T : K} {f : K → K → K}
    (h : Balanced rows)
    (bound : ∀ r ∈ rows, R*f r.x r.y ≤ T + P*r.x + Q*r.y) :
    R * mean rows f ≤ T := by
  have aux (l : List (Atom K)) (hp : ∀ r ∈ l, 0 ≤ r.p)
      (cost : ∀ r ∈ l, R*f r.x r.y ≤ T + P*r.x + Q*r.y) :
      R*mean l f ≤ T*mean l (fun _ _ => 1) + P*mean l (fun x _ => x)
          + Q*mean l (fun _ y => y) := by
    induction l with
    | nil => simp [mean]; grind
    | cons r rs ih =>
      have hr := OrderedRing.mul_le_mul_of_nonneg_left (cost r (by simp)) (hp r (by simp))
      have ht := ih (fun x hx => hp x (by simp [hx])) (fun x hx => cost x (by simp [hx]))
      simp only [mean,List.map_cons,List.sum_cons] at ht ⊢
      grind
  obtain ⟨hp,tot,zw,zz⟩ := h
  have hmean := aux rows hp bound
  rw [tot,zw,zz] at hmean
  grind

/-- The algebraic upper-branch inputs are convexity of the cost and
the concave secant estimate (2) with the denominator cleared. -/
def High (F B X x c d : K) : Prop :=
  c*X ≤ x ∧ (1-c)*((1-c)*F+c*B) ≤ d

theorem upper_branch {s S β m L t x y c d g B X F : K} (band : Band s β m L t)
    (ht : t ≤ 1) (hb : 0 ≤ β) (hS : 0 ≤ S) (hm : 0 ≤ m)
    (hf : 0 ≤ F) (hB : 0 ≤ B) (slope : 9*B*X*β = 2)
    (gap : 50*(m*m) ≤ 33*s*F) (hc : 0 ≤ c) (hu : c ≤ 1)
    (hx : 0 ≤ x) (second : Second S t c y g) (high : High F B X x c d) :
    2*S*((m-c)*y) ≤ 3*(S*d+(β*x+g*((1-c)*(1-c)))) := by
  obtain ⟨bound,chord⟩ := high
  have v : 0 ≤ 1-c := by grind
  have vv := OrderedRing.mul_nonneg v v
  have h₀ := OrderedRing.mul_nonneg vv hf
  have h₁ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg v hc) hB
  have h₂ := OrderedRing.mul_nonneg hb hx
  have hd : 0 ≤ d := by grind
  have hg : 1 ≤ 6*g := by unfold Second at second; grind
  have h₃ := OrderedRing.mul_nonneg (show 0 ≤ g by grind) vv
  rcases second with ⟨hy,_,hY⟩ | ⟨hy,_,hY⟩
  · by_cases order : m ≤ c
    · exact high_negative hS hb hB (by grind) hm hc hu hx hY order slope bound (by grind)
    · have h₄ := OrderedRing.mul_nonneg (show 0 ≤ m-c by grind) (show 0 ≤ -y by grind)
      exact no_mixed hS hd (by grind) (by grind)
  · by_cases order : c ≤ m
    · have h₄ : 100*m ≤ 24 := by unfold Band at band; grind
      have h₅ : 1000*s ≤ 354 := by unfold Band at band; grind
      exact high_positive hS hb hg hf h₄ h₅ hc hx hY order gap (by grind)
    · have h₄ := OrderedRing.mul_nonneg (show 0 ≤ c-m by grind) hy
      exact no_mixed hS hd (by grind) (by grind)

/-- Common constants at a fixed order t and fixed first scale s.
P is the unshifted price s·λ. The two gap estimates and the
second-column remainder are analytic hypotheses, not numerical oracles. -/
structure TailData (s β m L t B X F : K) : Prop where
  band : Band s β m L t
  order : t ≤ 1
  scale : 0 ≤ s
  shift : 0 ≤ β
  contact : 0 ≤ m
  slope : 9*B*X*β = 2
  positive : 0 ≤ F
  derivative : 0 ≤ B
  gap : 50*(m*m) ≤ 33*s*F

/-- The scalar hypotheses at a row. f and h are already multiplied
by the two scales s,S. In particular 3 S h ≤ 2 S y(1−c)−3g(1−c)^2
is exactly the remainder after using the second cost equation. -/
def TailRow (s S m L t B X F P x y f h : K) : Prop :=
  -1 ≤ x ∧ ∃ c g, 0 ≤ c ∧ c ≤ 1 ∧ Second S t c y g ∧
    3*S*h ≤ 2*S*y*(1-c)-3*g*((1-c)*(1-c)) ∧
    (x ≤ 0 → Low s m L x c (F-(f-P*x))) ∧
    (0 ≤ x → High F B X x c (F-(f-P*x)))

/-- The large-ratio row bound with both common prices displayed. -/
theorem tail_row {s S β m L t B X F P x y f h : K}
    (data : TailData s β m L t B X F) (hS : 0 ≤ S)
    (row : TailRow s S m L t B X F P x y f h) :
    3*S*(f+h) ≤ 3*S*F+(3*S*P+3*β)*x+2*S*(1-m)*y := by
  obtain ⟨hx,c,g,hc,hu,second,rem',low,high⟩ := row
  rcases (Std.le_total : x ≤ 0 ∨ 0 ≤ x) with hx' | hx'
  · have h₁ := low_branch data.band data.order data.shift hS data.scale hx second (low hx')
    grind
  · have h₁ := upper_branch data.band data.order data.shift hS data.contact
      data.positive data.derivative data.slope data.gap hc hu hx' second (high hx')
    grind

/-- Large-ratio theorem for all finite centered laws. The same constants
and prices apply to every row, while its cost c and coefficient γ may vary. -/
theorem tail_mean {rows : List (Atom K)} {s S β m L t B X F P : K} {f h : K → K}
    (data : TailData s β m L t B X F) (hS : 0 < S) (balance : Balanced rows)
    (support : ∀ r ∈ rows, TailRow s S m L t B X F P r.x r.y (f r.x) (h r.y)) :
    mean rows (fun x y => f x+h y) ≤ F := by
  have num := cancel (R:=3*S) (T:=3*S*F) (P:=3*S*P+3*β) (Q:=2*S*(1-m))
    (f:=fun x y => f x+h y) balance
    (fun r hr => tail_row data (by grind) (support r hr))
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos hS (show 0 < mean rows (fun x y => f x+h y)-F by grind)
  grind

#print axioms cancel
#print axioms upper_branch
#print axioms tail_row
#print axioms tail_mean
end OrderPricing
