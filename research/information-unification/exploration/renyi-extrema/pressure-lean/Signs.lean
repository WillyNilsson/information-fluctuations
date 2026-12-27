import Low
open Lean.Grind
namespace Pressure
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- At one high row write h=H−1, Z=log H, z=1−u, v=−log u.
Q and q are the values of Q and Q' at the shifted multiplier s. -/
structure Column (K : Type) where
  l : K
  s : K
  z : K
  v : K
  h : K
  Z : K
  L : K
  Q : K
  q : K

def Column.A (c : Column K) := c.h+2-c.z-c.s
def Column.J (c : Column K) := c.s*c.q-c.Q
def Column.F (c : Column K) := 2+c.l-c.A
def Column.gap (c : Column K) := c.A*c.z-W c.l c.s c.z

/-- All data required from the high entry and the paired cost identity.
The price identity is imposed separately through a finite average below. -/
structure Contact (τ : K → K) (c : Column K) : Prop where
  low : Low τ c.l c.s c.z c.v
  high : 0 < c.h
  logpos : 0 < c.Z
  shifted : 0 < c.s
  entry : c.s*c.Z = 2*c.h-c.l
  shape : c.h*(2+c.Z*τ c.Z) = c.Z*(c.h+2)
  length : c.s*c.L = c.s*(c.Z-1)+2*(1-c.z)
  lengthpos : 0 < c.L
  cost : c.Q*c.L = c.q*c.A
  slope : 0 < c.q

variable {τ : K → K} {c : Column K}

theorem gap_factor (x : Contact τ c) :
    (c.Z+c.v)*c.gap = c.h*c.z*(c.Z*τ c.Z-c.v*τ c.v) := by
  have hh := congrArg (fun t => t*c.z) x.shape
  have hl := congrArg (fun t => t*c.h) x.low.shape
  have e₁ := congrArg (fun t => t*c.v) x.entry
  have e₂ := congrArg (fun t => t*c.Z) x.low.root
  unfold Column.gap Column.A W
  grind

/-- The two common-function identities in pressure.tex, with q cleared. -/
theorem equations (x : Contact τ c) :
    c.s*(c.Z-1) = c.h+c.z-c.F ∧
    (c.s-c.F)*c.q = c.J*c.L ∧
    2*(c.s-c.F) = c.s*(c.Z-c.v) := by
  have e₁ := x.entry
  have e₂ := x.low.root
  have e₃ := x.length
  have eq : c.s-c.F = c.s*c.L-c.A := by unfold Column.F Column.A; grind
  refine ⟨?_,?_,?_⟩
  · unfold Column.F Column.A
    grind
  · rw [eq]
    have := x.cost
    unfold Column.J
    grind
  · unfold Column.F Column.A
    grind

theorem upper_sign (t : Shape τ) (x : Contact τ c) (gap : 0 ≤ c.gap) :
    c.v ≤ c.Z ∧ 0 ≤ c.J := by
  have h : c.v ≤ c.Z := by
    apply Classical.byContradiction
    intro hn
    have hg := product_lt t x.logpos (show c.Z < c.v by grind)
    have h₁ := OrderedRing.mul_pos (OrderedRing.mul_pos x.high x.low.deficit)
      (show 0 < c.v*τ c.v-c.Z*τ c.Z by grind)
    have h₂ := OrderedRing.mul_nonneg
      (show 0 ≤ c.Z+c.v by have := x.logpos; have := x.low.size; grind) gap
    have := gap_factor x
    grind
  have he := equations x
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ c.s by have := x.shifted; grind)
    (show 0 ≤ c.Z-c.v by grind)
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ c.s-c.F by grind)
    (show 0 ≤ c.q by have := x.slope; grind)
  exact ⟨h,cancel x.lengthpos (by grind)⟩

theorem lower_sign (t : Shape τ) (x : Contact τ c) (gap : c.gap ≤ 0) :
    c.Z ≤ c.v ∧ c.J ≤ 0 := by
  have h : c.Z ≤ c.v := by
    apply Classical.byContradiction
    intro hn
    have hg := product_lt t x.low.size (show c.v < c.Z by grind)
    have h₁ := OrderedRing.mul_pos (OrderedRing.mul_pos x.high x.low.deficit)
      (show 0 < c.Z*τ c.Z-c.v*τ c.v by grind)
    have h₂ := OrderedRing.mul_nonneg
      (show 0 ≤ c.Z+c.v by have := x.logpos; have := x.low.size; grind)
      (show 0 ≤ -c.gap by grind)
    have := gap_factor x
    grind
  have he := equations x
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ c.s by have := x.shifted; grind)
    (show 0 ≤ c.v-c.Z by grind)
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ c.F-c.s by grind)
    (show 0 ≤ c.q by have := x.slope; grind)
  exact ⟨h,cancel x.lengthpos (by grind)⟩

#print axioms gap_factor
#print axioms equations
#print axioms upper_sign
#print axioms lower_sign

variable {I : Type}

def avg (rows : List I) (p f : I → K) := (rows.map (fun i => p i*f i)).sum

private theorem compare {rows : List I} {p f g : I → K} {a b : K}
    (wt : ∀ i ∈ rows, 0 < p i)
    (le : ∀ i ∈ rows, a*f i ≤ b*g i) :
    a*avg rows p f ≤ b*avg rows p g := by
  induction rows with
  | nil => simp [avg]; grind
  | cons i rows ih =>
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (le i (by simp))
      (show 0 ≤ p i by have := wt i (by simp); grind)
    have h₂ := ih (fun j hj => wt j (by simp [hj])) (fun j hj => le j (by simp [hj]))
    simp only [avg,List.map_cons,List.sum_cons] at h₂ ⊢
    grind

private theorem positive {rows : List I} {p f : I → K}
    (wt : ∀ i ∈ rows, 0 < p i) (pos : ∀ i ∈ rows, 0 < f i) (ne : rows ≠ []) :
    0 < avg rows p f := by
  induction rows with
  | nil => contradiction
  | cons i rows ih =>
    have h := OrderedRing.mul_pos (wt i (by simp)) (pos i (by simp))
    by_cases rem : rows = []
    · subst rows; simp [avg]; grind
    have h₂ := ih (fun j hj => wt j (by simp [hj])) (fun j hj => pos j (by simp [hj])) rem
    simp only [avg,List.map_cons,List.sum_cons] at h₂ ⊢
    grind

/-- Finite price equation P=A P'. On each row, y is the deficit of
the low root at this column's price and r is the shifted multiplier. -/
structure Price (τ : K → K) (c : Column K) (rows : List I) (p r y w : I → K) : Prop where
  ne : rows ≠ []
  wt : ∀ i ∈ rows, 0 < p i
  roots : ∀ i ∈ rows, Low τ c.l (r i) (y i) (w i)
  mean : avg rows p (fun i => W c.l (r i) (y i)) = c.A*avg rows p y

variable {rows : List I} {p r y w : I → K}

theorem maximum (t : Shape τ) (x : Contact τ c) (law : Price τ c rows p r y w)
    (top : ∀ i ∈ rows, r i ≤ c.s) : c.v ≤ c.Z ∧ 0 ≤ c.J := by
  have cmp : W c.l c.s c.z*avg rows p y ≤
      c.z*avg rows p (fun i => W c.l (r i) (y i)) := by
    apply compare law.wt
    intro i hi
    have := low_price t (law.roots i hi) x.low (top i hi)
    grind
  rw [law.mean] at cmp
  have h := positive law.wt (f:=y) (fun i hi => (law.roots i hi).deficit) law.ne
  apply upper_sign t x
  apply cancel h
  unfold Column.gap
  grind

theorem minimum (t : Shape τ) (x : Contact τ c) (law : Price τ c rows p r y w)
    (bot : ∀ i ∈ rows, c.s ≤ r i) : c.Z ≤ c.v ∧ c.J ≤ 0 := by
  have cmp : c.z*avg rows p (fun i => W c.l (r i) (y i)) ≤
      W c.l c.s c.z*avg rows p y := by
    apply compare law.wt
    intro i hi
    have := low_price t x.low (law.roots i hi) (bot i hi)
    grind
  rw [law.mean] at cmp
  have h := positive law.wt (f:=y) (fun i hi => (law.roots i hi).deficit) law.ne
  apply lower_sign t x
  apply cancel h
  unfold Column.gap
  grind

#print axioms maximum
#print axioms minimum

end Pressure
