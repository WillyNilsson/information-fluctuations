import PartnerGrid
import PartnerCount

open Lean.Grind
namespace Partner

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

/-- G(t) denotes g(1+t). These three analytic facts concern scalar
entropy only. The finite-dimensional part below is algebraic. -/
structure GapShape (G : K → K) : Prop where
  low : ∀ z, 0 ≤ z → z ≤ 1 → G (-z) ≤ 0
  base : ∀ r z, 0 < r → 0 ≤ z → z ≤ 1 → G r + G (-z) < (r-z)*(r-z)
  scale : ∀ t b, -1 ≤ t → 0 < b → b ≤ 1 → b*b*b*G t ≤ G (b*t)

variable {G : K → K}

theorem GapShape.first (shape : GapShape G) {b r z : K}
    (pb : 0 < b) (small : b ≤ 1) (pr : 0 < r) (nz : 0 ≤ z) (uz : z ≤ 1) :
    G r+b*b*b*G (-z) < (r-b*z)*(r-b*z) := by
  have nb := Std.le_of_lt pb
  have := OrderedRing.mul_nonneg nb (show 0 ≤ 1-z by grind)
  have := shape.base r (b*z) pr (OrderedRing.mul_nonneg nb nz) (by grind)
  have d := shape.scale (-z) b (by grind) pb small
  rw [show b*(-z) = -(b*z) by grind] at d
  grind

theorem GapShape.second (shape : GapShape G) {b R Z : K}
    (pb : 0 < b) (small : b ≤ 1) (pr : 0 < R) (nz : 0 ≤ Z) (uz : Z ≤ 1) :
    G (-Z)+b*b*b*G R < (b*R-Z)*(b*R-Z) := by
  have := shape.base (b*R) Z (OrderedRing.mul_pos pb pr) nz uz
  have := shape.scale R b (by grind) pb small
  grind

theorem GapShape.large (shape : GapShape G) {b R Z : K}
    (big : 1 ≤ b) (pr : 0 < R) (nz : 0 ≤ Z) (uz : Z ≤ 1) :
    G (-Z)+b*b*b*G R < b*((b*R-Z)*(b*R-Z)) := by
  let c := 1/b
  have cancel : c*b = 1 := Field.div_mul_cancel (by grind)
  have pc : 0 < c := by
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_nonneg (show 0 ≤ -c by grind) (show 0 ≤ b by grind)
    grind
  have uc : c ≤ 1 := by
    have := OrderedRing.mul_nonneg (Std.le_of_lt pc) (show 0 ≤ b-1 by grind)
    grind
  have scaled := shape.first pc uc pr nz uz
  have pb : 0 < b := by grind
  have := OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos pb pb) pb)
    (show 0 < (R-c*Z)*(R-c*Z) - (G R+c*c*c*G (-Z)) by grind)
  have eq1 : b*b*b*(c*c*c*G (-Z)) = G (-Z) := by
    have := congrArg (fun z => z*z*z*G (-Z)) cancel
    grind
  have eq2 : b*b*b*((R-c*Z)*(R-c*Z)) = b*((b*R-Z)*(b*R-Z)) := by
    have := congrArg (fun z => b*((b*R-z*Z)*(b*R-z*Z))) cancel
    grind
  grind

/-- Two scalar entropy inequalities sufficient for the base case. -/
theorem youngBase {r z a b E : K}
    (trial : (1+r)*z-E+1 ≤ a)
    (low : E-1-z ≤ b)
    (strict : (1+r)*z-E+1 < a ∨ E-1-z < b) :
    (r*r-2*a)+(z*z-2*b) < (r-z)*(r-z) := by
  grind


/-- The gap has a decreasing cubic quotient A. The entropy function
is on signed displacements, so f t means φ(1+t). E z is exp z. -/
theorem entropicShape (f E A : K → K)
    (series : ∀ z, 0 ≤ z → z ≤ 1 → z*z ≤ 2*f (-z))
    (trial : ∀ r z, 0 < r → 0 ≤ z → z ≤ 1 → (1+r)*z-E z+1 ≤ f r)
    (dual : ∀ z, 0 ≤ z → z ≤ 1 → E z-1-z ≤ f (-z))
    (strict : ∀ r z, 0 < r → 0 ≤ z → z ≤ 1 →
      (1+r)*z-E z+1 < f r ∨ E z-1-z < f (-z))
    (gap : ∀ t, -1 ≤ t → t*t-2*f t = t*t*t*A t)
    (anti : ∀ t u, -1 ≤ t → t ≤ u → A u ≤ A t) :
    GapShape (fun t => t*t-2*f t) := by
  constructor
  · intro z nz uz
    have := series z nz uz
    grind
  · intro r z pr nz uz
    have := youngBase (trial r z pr nz uz) (dual z nz uz) (strict r z pr nz uz)
    grind
  · intro t b lower pb ub
    have pos := OrderedRing.mul_pos (OrderedRing.mul_pos pb pb) pb
    have sq := square t
    by_cases nonneg : 0 ≤ t
    · have nb := OrderedRing.mul_nonneg (Std.le_of_lt pb) nonneg
      have := OrderedRing.mul_nonneg (show 0 ≤ 1-b by grind) nonneg
      have ord := anti (b*t) t (by grind) (by grind)
      have := OrderedRing.mul_nonneg
        (OrderedRing.mul_nonneg (Std.le_of_lt pos) (OrderedRing.mul_nonneg sq nonneg))
        (show 0 ≤ A (b*t)-A t by grind)
      rw [gap t lower,gap (b*t) (by grind)]
      grind
    have nt : 0 ≤ -t := by grind
    have := OrderedRing.mul_nonneg (show 0 ≤ 1-b by grind) nt
    have ord := anti t (b*t) lower (by grind)
    have := OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (Std.le_of_lt pos) (OrderedRing.mul_nonneg sq nt))
      (show 0 ≤ A t-A (b*t) by grind)
    rw [gap t lower,gap (b*t) (by grind)]
    grind


def lowCost (G : K → K) (x z : K) := x*(z*z)-(2+x)*G (-z)

theorem GapShape.oneCost (shape : GapShape G) {x z : K}
    (px : 0 < x) (nz : 0 ≤ z) (uz : z ≤ 1) (L r : K) :
    0 ≤ L*L*lowCost G x z-2*L*r*z+r*r*(1/x) := by
  have inv : 1/x*x = 1 := Field.div_mul_cancel (by grind)
  have := congrArg (fun t => r*r*t) inv
  have := square (x*L*z-r)
  have := OrderedRing.mul_nonneg (square L)
    (OrderedRing.mul_nonneg (show 0 ≤ x*(2+x) by
      exact OrderedRing.mul_nonneg (by grind) (by grind))
      (show 0 ≤ -G (-z) by have := shape.low z nz uz; grind))
  unfold lowCost
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos px
    (show 0 < -(L*L*(x*(z*z)-(2+x)*G (-z))-2*L*r*z+r*r*(1/x)) by grind)
  grind

/-- Weighted Cauchy with the entropy deficit retained on each low. -/
theorem GapShape.lowSum (shape : GapShape G) {xs : List I} (w X z : I → K) (L r : K)
    (nn : ∀ i ∈ xs, 0 ≤ w i) (xp : ∀ i ∈ xs, 0 < X i)
    (low : ∀ i ∈ xs, 0 ≤ z i ∧ z i ≤ 1)
    (pos : 0 < L) (recip : avg xs w (fun i => 1/X i) = L)
    (balance : avg xs w z = r) :
    r*r ≤ L*avg xs w (fun i => lowCost G (X i) (z i)) := by
  have test (i : I) (hi : i ∈ xs) :=
    shape.oneCost (xp i hi) (low i hi).1 (low i hi).2 L r
  have cost := avgNonneg nn test
  have eq (ys : List I) :
      avg ys w (fun i => L*L*lowCost G (X i) (z i)-2*L*r*z i+r*r*(1/X i)) =
      L*L*avg ys w (fun i => lowCost G (X i) (z i))-
      2*L*r*avg ys w z+r*r*avg ys w (fun i => 1/X i) := by
    induction ys with
    | nil => simp [avg]; grind
    | cons i ys ih => simp only [head]; rw [ih]; grind
  rw [eq,recip,balance] at cost
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos pos
    (show 0 < r*r-L*avg xs w (fun i => lowCost G (X i) (z i)) by grind)
  grind

/-- The signed displacements t,u are on the two special rows. A
contact specifies the remaining lows, balance and equality after
multiplication by two and division by the mass of the ordinary row. -/
structure LowContact (xs : List I) (G : K → K) (w X z : I → K) (x h q t u : K) : Prop where
  low : ∀ i ∈ xs, 0 ≤ z i ∧ z i ≤ 1
  balance : avg xs w z = t+q*u
  price : (2+x)*G t+q*(2-h)*G u =
    x*(t*t)-q*h*(u*u)+avg xs w (fun i => lowCost G (X i) (z i))

theorem completion {x L h q b : K} (link : b*(1+x*L) = q) (t u : K) :
    L*(x*(t*t)-q*h*(u*u))+(t+q*u)*(t+q*u) =
      (1+x*L)*((t+b*u)*(t+b*u))+L*q*(b*x-h)*(u*u) := by
  have := congrArg (fun z => z*(2*t*u+b*u*u)) link
  have := congrArg (fun z => z*q*u*u) link
  grind

/-- The Hessian e=bx-h is nonnegative, so with L at most 1/2
the right hand side dominates (2+x) times the remaining square. -/
theorem GapShape.contact (shape : GapShape G) {xs : List I}
    {w X z : I → K} {x h q b t u L : K}
    (nn : ∀ i ∈ xs, 0 ≤ w i) (xp : ∀ i ∈ xs, 0 < X i)
    (pos : 0 < L) (recip : avg xs w (fun i => 1/X i) = L)
    (pq : 0 < q) (link : b*(1+x*L) = q) (hess : h ≤ b*x)
    (small : 2*L ≤ 1) (sample : LowContact xs G w X z x h q t u) :
    (2+x)*((t+b*u)*(t+b*u)) ≤ (2+x)*G t+q*(2-h)*G u := by
  have sum := shape.lowSum w X z L (t+q*u) nn xp sample.low pos recip sample.balance
  have := congrArg (fun z => L*z) sample.price
  have := completion (h := h) link t u
  have := OrderedRing.mul_nonneg (Std.le_of_lt (OrderedRing.mul_pos pos pq))
    (OrderedRing.mul_nonneg (show 0 ≤ b*x-h by grind) (square u))
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-2*L by grind) (square (t+b*u))
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos pos (show
    0 < (2+x)*((t+b*u)*(t+b*u))-((2+x)*G t+q*(2-h)*G u) by grind)
  grind


theorem GapShape.firstContradiction (shape : GapShape G)
    {r z b s Q : K} (pb : 0 < b) (small : b ≤ 1) (ps : 0 < s)
    (pr : 0 < r) (nz : 0 ≤ z) (uz : z ≤ 1) (cost : s*(b*b*b) ≤ Q)
    (bound : s*((r+b*(-z))*(r+b*(-z))) ≤ s*G r+Q*G (-z)) : False := by
  have en := shape.first pb small pr nz uz
  have := OrderedRing.mul_pos ps (show 0 < (r-b*z)*(r-b*z)-(G r+b*b*b*G (-z)) by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ Q-s*(b*b*b) by grind)
    (show 0 ≤ -G (-z) by have := shape.low z nz uz; grind)
  grind

/-- Only the factor f changes between the small and large b cases. -/
theorem GapShape.secondContradiction (shape : GapShape G)
    {R Z b s Q f : K} (pb : 0 < b) (pq : 0 < Q)
    (nz : 0 ≤ Z) (uz : Z ≤ 1) (cost : Q ≤ s*(b*b*b))
    (above : Q*f ≤ s*(b*b*b))
    (estimate : G (-Z)+b*b*b*G R < f*((b*R-Z)*(b*R-Z)))
    (bound : s*((-Z+b*R)*(-Z+b*R)) ≤ s*G (-Z)+Q*G R) : False := by
  have := OrderedRing.mul_pos pq (show
    0 < f*((b*R-Z)*(b*R-Z))-(G (-Z)+b*b*b*G R) by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ s*(b*b*b)-Q by grind)
    (show 0 ≤ -G (-Z) by have := shape.low Z nz uz; grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ s*(b*b*b)-Q*f by grind)
    (square (b*R-Z))
  have := OrderedRing.mul_nonneg
    (Std.le_of_lt (OrderedRing.mul_pos (OrderedRing.mul_pos pb pb) pb))
    (show 0 ≤ s*G (-Z)+Q*G R-s*((-Z+b*R)*(-Z+b*R)) by grind)
  grind

theorem GapShape.impossible (shape : GapShape G)
    {r z R Z b s Q : K} (pb : 0 < b) (ps : 0 < s) (pq : 0 < Q)
    (pr : 0 < r) (nz : 0 ≤ z) (uz : z ≤ 1)
    (pR : 0 < R) (nZ : 0 ≤ Z) (uZ : Z ≤ 1)
    (limit : Q ≤ b*s)
    (first : s*((r+b*(-z))*(r+b*(-z))) ≤ s*G r+Q*G (-z))
    (second : s*((-Z+b*R)*(-Z+b*R)) ≤ s*G (-Z)+Q*G R) : False := by
  by_cases small : b ≤ 1
  · by_cases cost : s*(b*b*b) ≤ Q
    · exact shape.firstContradiction pb small ps pr nz uz cost first
    have est := shape.second pb small pR nZ uZ
    exact shape.secondContradiction (f := 1) pb pq nZ uZ (by grind)
      (by grind) (by grind) second
  have big : 1 ≤ b := by grind
  have one := OrderedRing.mul_nonneg (Std.le_of_lt pb)
    (show 0 ≤ b*s-Q by grind)
  have two := OrderedRing.mul_nonneg (Std.le_of_lt (OrderedRing.mul_pos pb pb))
    (OrderedRing.mul_nonneg (Std.le_of_lt ps) (show 0 ≤ b-1 by grind))
  have three := OrderedRing.mul_nonneg (Std.le_of_lt pq) (show 0 ≤ b-1 by grind)
  exact shape.secondContradiction pb pq nZ uZ (by grind)
    (by grind) (shape.large big pR nZ uZ) second


/-- Nonnegative second variation. Weights have been divided by the
mass of the ordinary distinguished row. -/
def Hessian (xs : List I) (w X : I → K) (x h q : K) :=
  ∀ (t u : K) (z : I → K), t+q*u+avg xs w z = 0 →
    0 ≤ x*(t*t)-q*h*(u*u)+avg xs w (fun i => X i*(z i*z i))

theorem Hessian.test {xs : List I} {w X : I → K} {x h q L : K}
    (form : Hessian xs w X x h q) (px : 0 < x) (pq : 0 < q)
    (pl : 0 < L) (recip : avg xs w (fun i => 1/X i) = L)
    (xp : ∀ i ∈ xs, 0 < X i) :
    h*(1+x*L) ≤ q*x := by
  let z := fun i => x*q*(1/X i)
  have link (ys : List I) :
      avg ys w z = x*q*avg ys w (fun i => 1/X i) := by
    induction ys with
    | nil => simp [avg]; grind
    | cons i ys ih => rw [head,head,ih]; unfold z; grind
  have sq (ys : List I) (pos : ∀ i ∈ ys, 0 < X i) :
      avg ys w (fun i => X i*(z i*z i)) = x*q*avg ys w z := by
    induction ys with
    | nil => simp [avg]; grind
    | cons i ys ih =>
      have := pos i (by simp)
      have := ih (fun j hj => pos j (by simp [hj]))
      have cancel : 1/X i*X i = 1 := Field.div_mul_cancel (by grind)
      have := congrArg (fun t => w i*x*q*z i*t) cancel
      rw [head,head]
      unfold z at *
      grind
  have sum := link xs
  rw [recip] at sum
  have test := form q (-(1+x*L)) z (by grind)
  rw [sq xs xp,sum] at test
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos px pl
  have := OrderedRing.mul_pos (OrderedRing.mul_pos pq (show 0 < 1+x*L by grind))
    (show 0 < h*(1+x*L)-q*x by grind)
  grind

/-- Two positive-price contacts force reciprocal mass greater than a half.
This part uses no dimension, price or multiplier caps beyond 0<h<2. -/
theorem GapShape.reciprocal (shape : GapShape G)
    {xs : List I} {w X z₁ z₂ : I → K} {x h q r z R Z L : K}
    (nn : ∀ i ∈ xs, 0 ≤ w i) (xp : ∀ i ∈ xs, 0 < X i)
    (pos : 0 < L) (recip : avg xs w (fun i => 1/X i) = L)
    (px : 0 < x) (pq : 0 < q) (ph : 0 < h) (uh : h < 2)
    (pr : 0 < r) (nz : 0 ≤ z) (uz : z ≤ 1)
    (pR : 0 < R) (nZ : 0 ≤ Z) (uZ : Z ≤ 1)
    (form : Hessian xs w X x h q)
    (a : LowContact xs G w X z₁ x h q r (-z))
    (e : LowContact xs G w X z₂ x h q (-Z) R) :
    1 < 2*L := by
  apply Classical.byContradiction
  intro bad
  have small : 2*L ≤ 1 := by grind
  let b := q/(1+x*L)
  have := OrderedRing.mul_pos px pos
  have den : 0 < 1+x*L := by grind
  have link : b*(1+x*L) = q := Field.div_mul_cancel (by grind)
  have pb : 0 < b := by
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_nonneg (show 0 ≤ -b by grind) (Std.le_of_lt den)
    grind
  have hess : h ≤ b*x := by
    have := form.test px pq pos recip xp
    have := congrArg (fun y => y*x) link
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos den (show 0 < h-b*x by grind)
    grind
  have limit : q*(2-h) ≤ b*(2+x) := by
    have := OrderedRing.mul_pos pq ph
    have := OrderedRing.mul_nonneg (Std.le_of_lt (OrderedRing.mul_pos pb px))
      (show 0 ≤ 1-2*L by grind)
    grind
  have first := shape.contact nn xp pos recip pq link hess small a
  have second := shape.contact nn xp pos recip pq link hess small e
  exact shape.impossible pb (by grind) (OrderedRing.mul_pos pq (by grind))
    pr nz uz pR nZ uZ limit first second

#print axioms GapShape.first
#print axioms GapShape.second
#print axioms GapShape.large
#print axioms youngBase
#print axioms entropicShape
#print axioms GapShape.oneCost
#print axioms GapShape.lowSum
#print axioms completion
#print axioms GapShape.contact
#print axioms GapShape.firstContradiction
#print axioms GapShape.secondContradiction
#print axioms GapShape.impossible
#print axioms Hessian.test
#print axioms GapShape.reciprocal

end Partner

