import Std
open Lean.Grind

namespace Partner

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- At offset y the ordinary multiplier is 2+y, the exceptional one 2-h. -/
def coord (h y p : K) := (y+h)*p-h

def pressure (W : K → K) (h y p : K) := p*W (2+y) + (1-p)*W (2-h)

/-- A single low attaining the maximum gives an affine support. -/
def Supports (W : K → K) (t : K) : Prop :=
  ∃ a b, W t = a*t+b ∧ ∀ z, a*z+b ≤ W z

theorem lowSupport {W φ : K → K} {u t m : K}
    (atLow : W t = (u-1)*(u-1)-t*φ u-m*(u-1))
    (trial : ∀ z, (u-1)*(u-1)-z*φ u-m*(u-1) ≤ W z) :
    Supports W t := by
  refine ⟨-φ u,(u-1)*(u-1)-m*(u-1),by grind,?_⟩
  intro z
  have := trial z
  grind

/-- Interpolation of the two pressure values, using a common affine
support at the interior multiplier. The excess ordinary weight is
placed at the exceptional multiplier. -/
theorem convexPressure {W : K → K} {h y l r p pl pr a b : K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (one : a+b = 1)
    (hl : 0 ≤ pl) (hr : 0 ≤ pr)
    (weight : a*pl+b*pr ≤ p)
    (mix : coord h y p = a*coord h l pl + b*coord h r pr)
    (support : Supports W (2+y)) :
    pressure W h y p ≤ a*pressure W h l pl + b*pressure W h r pr := by
  obtain ⟨c,d,touch,below⟩ := support
  have al := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hl)
    (show 0 ≤ W (2+l)-(c*(2+l)+d) by have := below (2+l); grind)
  have br := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hb hr)
    (show 0 ≤ W (2+r)-(c*(2+r)+d) by have := below (2+r); grind)
  have ex := OrderedRing.mul_nonneg (show 0 ≤ p-(a*pl+b*pr) by grind)
    (show 0 ≤ W (2-h)-(c*(2-h)+d) by have := below (2-h); grind)
  have blend := congrArg (fun v => c*(v+h)) mix
  have unit := congrArg (fun v => c*h*v) one
  have un := congrArg (fun v => W (2-h)*v) one
  unfold coord at blend
  unfold pressure
  rw [touch]
  grind

/-- The properties of the ordinary fraction on one interval of knots. -/
structure Piece (ψ : K → K) (h l r : K) : Prop where
  dom : 0 ≤ l+h
  pos : ∀ x, l ≤ x → x ≤ r → 0 < ψ x
  mono : ∀ x y, l ≤ x → x ≤ y → y ≤ r → ψ x ≤ ψ y
  concave : ∀ a b, 0 ≤ a → 0 ≤ b → a+b=1 → a*ψ l+b*ψ r ≤ ψ (a*l+b*r)
  convex : ∀ a b, 0 ≤ a → 0 ≤ b → a+b=1 →
    coord h (a*l+b*r) (ψ (a*l+b*r)) ≤ a*coord h l (ψ l)+b*coord h r (ψ r)

variable {ψ W : K → K} {h l y r a b : K}

theorem Piece.strict (s : Piece ψ h l r)
    {x : K} (left : l ≤ x) (lt : x < y) (right : y ≤ r) :
    coord h x (ψ x) < coord h y (ψ y) := by
  have dom := s.dom
  have pos := s.pos x left (by grind)
  have mono := s.mono x y left (by grind) right
  have := OrderedRing.mul_pos (show 0 < y-x by grind) pos
  have := OrderedRing.mul_nonneg (show 0 ≤ y+h by grind)
    (show 0 ≤ ψ y-ψ x by grind)
  unfold coord
  grind

/-- Barycentric coordinates in the transformed variable. -/
theorem between {u v w : K} (x : u ≤ v) (y : v ≤ w) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ v=a*u+b*w := by
  by_cases eq : w=u
  · exact ⟨0,1,by grind,by grind,by grind,by grind⟩
  let a := (w-v)/(w-u)
  have pos : 0 < w-u := by grind
  have unit : a*(w-u) = w-v := Field.div_mul_cancel (by grind)
  have ha : 0 ≤ a := by
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos (show 0 < -a by grind) pos
    grind
  have hb : 0 ≤ 1-a := by
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos (show 0 < a-1 by grind) pos
    grind
  exact ⟨a,1-a,ha,hb,by grind,by grind⟩

theorem Piece.interior (s : Piece ψ h l r)
    (left : l ≤ y) (right : y ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (one : a+b=1)
    (mix : coord h y (ψ y) = a*coord h l (ψ l)+b*coord h r (ψ r)) :
    a*l+b*r ≤ y ∧ a*ψ l+b*ψ r ≤ ψ y := by
  have ll : l ≤ a*l+b*r := by
    have := OrderedRing.mul_nonneg hb (show 0 ≤ r-l by grind)
    have := congrArg (fun v => v*l) one
    grind
  have rr : a*l+b*r ≤ r := by
    have := OrderedRing.mul_nonneg ha (show 0 ≤ r-l by grind)
    have := congrArg (fun v => v*r) one
    grind
  have cmp : a*l+b*r ≤ y := by
    apply Classical.byContradiction
    intro bad
    have := s.strict left (show y < a*l+b*r by grind) rr
    have := s.convex a b ha hb one
    grind
  have := s.concave a b ha hb one
  have := s.mono _ _ ll cmp right
  exact ⟨cmp,by grind⟩

/-- The residual after collecting all terms on a partner piece.
The slope p is that of the potential in y. The coefficient e absorbs
the affine interpolation of beta in the transformed coordinate. -/
def residual (W ψ : K → K) (h c p e g y : K) :=
  c + p*y + e*coord h y (ψ y) - g*pressure W h y (ψ y)

theorem blendPositive {s t : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (one : a+b=1) (hs : 0 < s) (ht : 0 < t) : 0 < a*s+b*t := by
  by_cases z : a=0
  · have := OrderedRing.mul_pos (show 0 < b by grind) ht
    grind
  have := OrderedRing.mul_pos (show 0 < a by grind) hs
  have := OrderedRing.mul_nonneg hb (Std.le_of_lt ht)
  grind

theorem scalar {c p e g X L R j jl jr : K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (one : a+b=1)
    (hp : 0 ≤ p) (hg : 0 ≤ g)
    (mix : X = a*L+b*R) (cmp : a*l+b*r ≤ y)
    (press : j ≤ a*jl+b*jr)
    (lhs : 0 < c+p*l+e*L-g*jl) (rhs : 0 < c+p*r+e*R-g*jr) :
    0 < c+p*y+e*X-g*j := by
  have := blendPositive ha hb one lhs rhs
  have := OrderedRing.mul_nonneg hp (show 0 ≤ y-(a*l+b*r) by grind)
  have := OrderedRing.mul_nonneg hg (show 0 ≤ a*jl+b*jr-j by grind)
  have := congrArg (fun v => v*c) one
  have := congrArg (fun v => v*e) mix
  grind

/-- Strict positivity at both knots proves positivity throughout a
partner piece, with the supporting low required at the point tested. -/
theorem Piece.positive {c p e g : K} (s : Piece ψ h l r)
    (left : l ≤ y) (right : y ≤ r)
    (hp : 0 ≤ p) (hg : 0 ≤ g)
    (support : Supports W (2+y))
    (lhs : 0 < residual W ψ h c p e g l)
    (rhs : 0 < residual W ψ h c p e g r) :
    0 < residual W ψ h c p e g y := by
  have ll : coord h l (ψ l) ≤ coord h y (ψ y) := by
    by_cases same : l=y
    · grind
    exact Std.le_of_lt (s.strict (by grind) (by grind) right)
  have rr : coord h y (ψ y) ≤ coord h r (ψ r) := by
    by_cases same : y=r
    · grind
    exact Std.le_of_lt (s.strict left (by grind) (by grind))
  obtain ⟨a,b,ha,hb,one,mix⟩ := between ll rr
  have lr : l ≤ r := by grind
  obtain ⟨cmp,weight⟩ := s.interior left right ha hb one mix
  have pl := Std.le_of_lt (s.pos l (by grind) lr)
  have pr := Std.le_of_lt (s.pos r lr (by grind))
  have J := convexPressure ha hb one pl pr weight mix support
  exact scalar ha hb one hp hg mix cmp J lhs rhs

/-- Positive covariance for a two-point law. -/
theorem coMove {pl pr : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (one : a+b=1)
    (lr : l ≤ r) (inc : pl ≤ pr) :
    (a*l+b*r)*(a*pl+b*pr) ≤ a*l*pl+b*r*pr := by
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hb)
    (OrderedRing.mul_nonneg (show 0 ≤ r-l by grind) (show 0 ≤ pr-pl by grind))
  have := congrArg (fun v => v*(a*l*pl+b*r*pr)) one
  grind

/-- Linear interpolation between any two nondecreasing positive
values of the ordinary fraction. -/
theorem affinePiece {c d : K} (dom : 0 ≤ l+h) (lr : l ≤ r)
    (pos : 0 < c+d*l) (hd : 0 ≤ d) :
    Piece (fun x => c+d*x) h l r := by
  refine ⟨dom,?_,?_,?_,?_⟩
  · intro x lo _
    have := OrderedRing.mul_nonneg hd (show 0 ≤ x-l by grind)
    grind
  · intro x y _ xy _
    have := OrderedRing.mul_nonneg hd (show 0 ≤ y-x by grind)
    grind
  · intro a b _ _ one
    have := congrArg (fun v => v*c) one
    grind
  · intro a b ha hb one
    have := coMove ha hb one lr lr
    have := OrderedRing.mul_nonneg hd
      (show 0 ≤ a*l*l+b*r*r-(a*l+b*r)*(a*l+b*r) by grind)
    have := congrArg (fun v => v*(c*h-h)) one
    unfold coord
    grind

def fraction (k u x : K) := (x+k)/(x+k+u)

theorem identity {k u x : K} (xu : 0 < x+k) (up : 0 ≤ u) :
    fraction k u x*(x+k+u) = x+k := by
  exact Field.div_mul_cancel (by grind)

theorem fracPositive {k u x : K} (xu : 0 < x+k) (up : 0 ≤ u) :
    0 < fraction k u x := by
  apply Classical.byContradiction
  intro bad
  have := identity xu up
  have := OrderedRing.mul_nonneg (show 0 ≤ -fraction k u x by grind)
    (show 0 ≤ x+k+u by grind)
  grind

theorem fracMono {k u x z : K} (xu : 0 < x+k) (up : 0 ≤ u) (xz : x ≤ z) :
    fraction k u x ≤ fraction k u z := by
  have ix := identity xu up
  have iz := identity (x:=z) (k:=k) (by grind) up
  have top : fraction k u x ≤ 1 := by
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos (show 0 < fraction k u x-1 by grind)
      (show 0 < x+k+u by grind)
    grind
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos (show 0 < fraction k u x-fraction k u z by grind)
    (show 0 < z+k+u by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-fraction k u x by grind)
    (show 0 ≤ z-x by grind)
  grind

theorem fracConcave {k u : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (one : a+b=1)
    (lk : 0 < l+k) (up : 0 ≤ u) (lr : l ≤ r) :
    a*fraction k u l+b*fraction k u r ≤ fraction k u (a*l+b*r) := by
  let x := a*l+b*r
  have xk : 0 < x+k := by
    have := OrderedRing.mul_nonneg hb (show 0 ≤ r-l by grind)
    have := congrArg (fun v => v*l) one
    unfold x
    grind
  have cl := congrArg (fun v => a*v) (identity lk up)
  have cr := congrArg (fun v => b*v) (identity (x:=r) (k:=k) (by grind) up)
  have unity := congrArg (fun v => v*k) one
  have cx := identity xk up
  have cov := coMove ha hb one lr (fracMono lk up lr)
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos
    (show 0 < a*fraction k u l + b*fraction k u r - fraction k u x by grind)
    (show 0 < x+k+u by grind)
  unfold x at *
  grind

/-- All rational fractions used by the two-type comparisons satisfy
the shape requirements, including the constant case u=0. -/
theorem rationalPiece {k u : K}
    (dom : 0 ≤ l+h) (lr : l ≤ r) (lk : 0 < l+k)
    (up : 0 ≤ u) (shift : h ≤ k+u) :
    Piece (fraction k u) h l r := by
  refine ⟨dom,?_,?_,?_,?_⟩
  · intro x lo _
    exact fracPositive (by grind) up
  · intro x y lo xy _
    exact fracMono (by grind) up xy
  · intro a b ha hb one
    exact fracConcave ha hb one lk up lr
  · intro a b ha hb one
    have atPoint (x : K) (xk : 0 < x+k) :
        coord h x (fraction k u x) = x+k-h-(k+u-h)*fraction k u x := by
      have := identity xk up
      unfold coord
      grind
    have xk : 0 < a*l+b*r+k := by
      have := OrderedRing.mul_nonneg hb (show 0 ≤ r-l by grind)
      have := congrArg (fun v => v*l) one
      grind
    rw [atPoint _ xk, atPoint _ lk, atPoint r (by grind)]
    have := fracConcave ha hb one lk up lr
    have := OrderedRing.mul_nonneg (show 0 ≤ k+u-h by grind)
      (show 0 ≤ fraction k u (a*l+b*r)-a*fraction k u l-b*fraction k u r by grind)
    have := congrArg (fun v => v*(k-h)) one
    grind

/-- The partner-dependent terms in the pointwise test. The potential
is u+v*y and the second coefficient is b0+b1*Y. At a fixed first row
c denotes 2*f-b*-P_t, R denotes Y_t-b, and g denotes f^2/(c_old*D). -/
def check (W ψ : K → K) (h c g R A b u v b0 b1 y : K) :=
  c - g*pressure W h y (ψ y) + (u+v*y) -
    (b0+b1*coord h y (ψ y))*R + A*(b-coord h y (ψ y))

theorem Piece.certificate {c g R A B u v b0 b1 : K} (s : Piece ψ h l r)
    (left : l ≤ y) (right : y ≤ r) (slope : 0 ≤ v) (penalty : 0 ≤ g)
    (support : Supports W (2+y))
    (lhs : 0 < check W ψ h c g R A B u v b0 b1 l)
    (rhs : 0 < check W ψ h c g R A B u v b0 b1 r) :
    0 < check W ψ h c g R A B u v b0 b1 y := by
  have asResidual (x : K) :
      check W ψ h c g R A B u v b0 b1 x =
        residual W ψ h (c+u-b0*R+A*B) v (-(b1*R+A)) g x := by
    unfold check residual
    grind
  rw [asResidual] at lhs rhs ⊢
  exact s.positive left right slope penalty support lhs rhs

#print axioms Piece.strict
#print axioms between
#print axioms Piece.interior
#print axioms blendPositive
#print axioms scalar
#print axioms Piece.positive
#print axioms coMove
#print axioms affinePiece
#print axioms identity
#print axioms fracPositive
#print axioms fracMono
#print axioms fracConcave
#print axioms rationalPiece
#print axioms Piece.certificate
#print axioms lowSupport
#print axioms convexPressure

end Partner

