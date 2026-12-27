import Partner

open Lean.Grind
namespace Partner

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

theorem square (x : K) : 0 ≤ x*x := by
  by_cases p : 0 ≤ x
  · exact OrderedRing.mul_nonneg p p
  have n : 0 ≤ -x := by grind
  have := OrderedRing.mul_nonneg n n
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- The gap between a chord of products and the product of the chords. -/
theorem productIdentity {a b : K} (unit : a+b=1) (l r p q : K) :
    a*l*p+b*r*q - (a*l+b*r)*(a*p+b*q) = a*b*((r-l)*(q-p)) := by
  have := congrArg (fun z => z*(a*l*p+b*r*q)) unit
  grind

/-- Lower denominator for the first row. The amount C is subtracted
from the two endpoint values of the affine tangent. -/
theorem chargedChord {a b p q v l r t C : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (unit : a+b=1) (pp : 0 ≤ p) (inc : p ≤ q) (rise : l ≤ r)
    (psi : a*p+b*q ≤ v) (tangent : a*l+b*r ≤ t) (tn : 0 ≤ t)
    (nn : 0 ≤ C) (charge : (r-l)*(q-p) ≤ 4*C*p) :
    a*(l-C)*p + b*(r-C)*q ≤ t*v := by
  have ab : 0 ≤ 1-4*a*b := by
    have := square (a-b)
    have := congrArg (fun z => z*z) unit
    grind
  have left := OrderedRing.mul_nonneg
    (show 0 ≤ t-(a*l+b*r) by grind)
    (show 0 ≤ a*p+b*q by
      have := OrderedRing.mul_nonneg ha pp
      have := OrderedRing.mul_nonneg hb (show 0 ≤ q by grind)
      grind)
  have right := OrderedRing.mul_nonneg tn (show 0 ≤ v-(a*p+b*q) by grind)
  have pc : 0 ≤ a*p+b*q-p := by
    have := OrderedRing.mul_nonneg hb (show 0 ≤ q-p by grind)
    have := congrArg (fun z => z*p) unit
    grind
  have loss := OrderedRing.mul_nonneg nn pc
  have correction := OrderedRing.mul_nonneg ab
    (OrderedRing.mul_nonneg (show 0 ≤ r-l by grind) (show 0 ≤ q-p by grind))
  have := productIdentity unit l r p q
  grind

/-- A supporting plane for the square divided by a positive variable. -/
theorem tangent {d : K} (pd : 0 < d) (f t : K) :
    2*t*f-t*t*d ≤ f*f/d := by
  have cancel : f*f/d*d = f*f := Field.div_mul_cancel (by grind)
  apply Classical.byContradiction
  intro bad
  have := square (f-t*d)
  have := OrderedRing.mul_pos pd (show 0 < 2*t*f-t*t*d-f*f/d by grind)
  grind

theorem squareTouch {d : K} (pd : 0 < d) (f : K) :
    f*f/d = 2*(f/d)*f-(f/d)*(f/d)*d := by
  have q : f/d*d = f := Field.div_mul_cancel (by grind)
  have g : f*f/d*d = f*f := Field.div_mul_cancel (by grind)
  have inv : (1:K)/d*d=1 := Field.div_mul_cancel (by grind)
  have := congrArg (fun z => z*(f*f/d)) inv
  have := congrArg (fun z => z*((f/d)*f)) inv
  have := congrArg (fun z => z*(1/d)) g
  have := congrArg (fun z => z*(f*(1/d))) q
  have := congrArg (fun z => z*(f/d)) q
  grind

theorem squareChord {a b f fl fr d dl dr : K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (pl : 0 < dl) (pr : 0 < dr) (pd : 0 < d)
    (mix : f=a*fl+b*fr) (den : a*dl+b*dr ≤ d) :
    f*f/d ≤ a*(fl*fl/dl)+b*(fr*fr/dr) := by
  let t := f/d
  have tl := tangent pl fl t
  have tr := tangent pr fr t
  have := OrderedRing.mul_nonneg ha (show 0 ≤ fl*fl/dl-(2*t*fl-t*t*dl) by grind)
  have := OrderedRing.mul_nonneg hb (show 0 ≤ fr*fr/dr-(2*t*fr-t*t*dr) by grind)
  have := OrderedRing.mul_nonneg (square t) (show 0 ≤ d-(a*dl+b*dr) by grind)
  have := congrArg (fun z => t*z) mix
  have touch : f*f/d = 2*t*f-t*t*d := squareTouch pd f
  grind

/-- Scalar positive test for a chord lower bound after a nonnegative
penalty. It handles the shift step with J convex. -/
theorem penaltyChord {a b k z zl zr w wl wr : K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a+b=1) (nn : 0 ≤ k)
    (base : a*zl+b*zr ≤ z) (cost : w ≤ a*wl+b*wr)
    (lhs : 0 < zl-k*wl) (rhs : 0 < zr-k*wr) :
    0 < z-k*w := by
  have := blendPositive ha hb unit lhs rhs
  have := OrderedRing.mul_nonneg nn (show 0 ≤ a*wl+b*wr-w by grind)
  grind

/-- At fixed partner, price and h, both f and the coefficient A
are interpolated in the first-row offset. Here g=J/c. -/
theorem rowChord {a b g k q β f fl fr P Pl Pr A Al Ar Y Yl Yr d dl dr : K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a+b=1)
    (pl : 0 < dl) (pr : 0 < dr) (den : a*dl+b*dr ≤ d)
    (fee : 0 ≤ g) (nonneg : 0 ≤ β)
    (fMix : f=a*fl+b*fr) (aMix : A=a*Al+b*Ar)
    (pot : P ≤ a*Pl+b*Pr) (convex : Y ≤ a*Yl+b*Yr)
    (lhs : 0 < k+2*fl-Pl+q*Al-β*Yl-g*(fl*fl/dl))
    (rhs : 0 < k+2*fr-Pr+q*Ar-β*Yr-g*(fr*fr/dr)) :
    0 < k+2*f-P+q*A-β*Y-g*(f*f/d) := by
  have pd : 0 < d := by have := blendPositive ha hb unit pl pr; grind
  have cost := squareChord ha hb pl pr pd fMix den
  refine penaltyChord ha hb unit fee ?_ cost lhs rhs
  have := congrArg (fun z => z*k) unit
  have := congrArg (fun z => z*q) aMix
  have := OrderedRing.mul_nonneg nonneg (show 0 ≤ a*Yl+b*Yr-Y by grind)
  grind

theorem clearDen {d z v : K} (positive : 0 < d) :
    0 < z-v/d ↔ v < d*z := by
  have eq : v/d*d = v := Field.div_mul_cancel (by grind)
  constructor
  · intro test
    have := OrderedRing.mul_pos positive test
    grind
  · intro test
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_nonneg (Std.le_of_lt positive) (show 0 ≤ v/d-z by grind)
    grind

/-- Interpolate the coefficient A using the lower endpoint denominators
as extra weights. Its sign and upper bound are retained. -/
theorem mixShift {a b dl dr Al Ar M : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (unit : a+b=1) (pl : 0 < dl) (pr : 0 < dr)
    (l0 : 0 ≤ Al) (l1 : Al ≤ M) (r0 : 0 ≤ Ar) (r1 : Ar ≤ M) :
    ∃ A, 0 ≤ A ∧ A ≤ M ∧ (a*dl+b*dr)*A = a*dl*Al+b*dr*Ar := by
  let d := a*dl+b*dr
  let A := (a*dl*Al+b*dr*Ar)/d
  have pd : 0 < d := blendPositive ha hb unit pl pr
  have eq : A*d=a*dl*Al+b*dr*Ar := Field.div_mul_cancel (by grind)
  have pl' := OrderedRing.mul_nonneg ha (Std.le_of_lt pl)
  have pr' := OrderedRing.mul_nonneg hb (Std.le_of_lt pr)
  refine ⟨A,?_,?_,by grind⟩
  · apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos pd (show 0 < -A by grind)
    have := OrderedRing.mul_nonneg pl' l0
    have := OrderedRing.mul_nonneg pr' r0
    grind
  · apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos pd (show 0 < A-M by grind)
    have := OrderedRing.mul_nonneg pl' (show 0 ≤ M-Al by grind)
    have := OrderedRing.mul_nonneg pr' (show 0 ≤ M-Ar by grind)
    unfold d at *
    grind

/-- At fixed first-row endpoint, the common f makes k=f^2/c
independent of price. J is convex in price. The result uses the
interpolated lower denominator, available to the first-row step. -/
theorem priceChord {a b dl dr Al Ar A k z q J Jl Jr : K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a+b=1)
    (pl : 0 < dl) (pr : 0 < dr)
    (mix : (a*dl+b*dr)*A=a*dl*Al+b*dr*Ar)
    (cost : 0 ≤ k) (convex : J ≤ a*Jl+b*Jr)
    (lhs : 0 < z+q*Al-k*Jl/dl) (rhs : 0 < z+q*Ar-k*Jr/dr) :
    0 < z+q*A-k*J/(a*dl+b*dr) := by
  rw [clearDen pl] at lhs
  rw [clearDen pr] at rhs
  rw [clearDen (blendPositive ha hb unit pl pr)]
  have l : 0 < dl*(z+q*Al)-k*Jl := by grind
  have r : 0 < dr*(z+q*Ar)-k*Jr := by grind
  have := blendPositive ha hb unit l r
  have := OrderedRing.mul_nonneg cost (show 0 ≤ a*Jl+b*Jr-J by grind)
  have := congrArg (fun w => w*q) mix
  grind

/-- Chord inequality from a supporting low at an interior price or
multiplier. No differentiability of the maximizing low is required. -/
theorem supportChord {W : K → K} {a b x l r : K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a+b=1)
    (mix : x=a*l+b*r) (atPoint : Supports W x) :
    W x ≤ a*W l+b*W r := by
  obtain ⟨c,d,touch,low⟩ := atPoint
  have := OrderedRing.mul_nonneg ha (show 0 ≤ W l-(c*l+d) by have := low l; grind)
  have := OrderedRing.mul_nonneg hb (show 0 ≤ W r-(c*r+d) by have := low r; grind)
  have := congrArg (fun z => z*c) mix
  have := congrArg (fun z => z*d) unit
  grind

/-- At fixed multiplier the same trial also supports W in price. -/
theorem lowPriceSupport {W φ : K → K} {u t m : K}
    (atLow : W m = (u-1)*(u-1)-t*φ u-m*(u-1))
    (trial : ∀ z, (u-1)*(u-1)-t*φ u-z*(u-1) ≤ W z) :
    Supports W m := by
  refine ⟨1-u,(u-1)*(u-1)-t*φ u,by grind,?_⟩
  intro z
  have := trial z
  grind

theorem affineCoord {a b h l r : K}
    (unit : a+b=1) (mix : h=a*l+b*r) (x p : K) :
    coord h x p = a*coord l x p + b*coord r x p := by
  have := congrArg (fun z => z*x*p) unit
  have := congrArg (fun z => z*p) mix
  unfold coord
  grind

/-- At fixed partner knot all coefficients are independent of h. -/
theorem shiftChord {a b h l r x y p q k β A g W Z Zl Zr : K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (unit : a+b=1)
    (mix : h=a*l+b*r) (partner : q ≤ 1) (cost : 0 ≤ g)
    (convex : Z ≤ a*Zl+b*Zr)
    (lhs : 0 < k-β*coord l x p-A*coord l y q-g*(q*W+(1-q)*Zl))
    (rhs : 0 < k-β*coord r x p-A*coord r y q-g*(q*W+(1-q)*Zr)) :
    0 < k-β*coord h x p-A*coord h y q-g*(q*W+(1-q)*Z) := by
  refine penaltyChord ha hb unit cost ?_ ?_ lhs rhs
  · have := congrArg (fun z => z*β) (affineCoord unit mix x p)
    have := congrArg (fun z => z*A) (affineCoord unit mix y q)
    have := congrArg (fun z => z*k) unit
    grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ 1-q by grind)
      (show 0 ≤ a*Zl+b*Zr-Z by grind)
    have := congrArg (fun z => z*q*W) unit
    grind

theorem samePenalty {c d : K} (pc : 0 < c) (pd : 0 < d) (f J : K) :
    f*f/(c*d)*J = (f*f/c)*J/d ∧ f*f/(c*d)*J = (J/c)*(f*f/d) := by
  have prod := OrderedRing.mul_pos pc pd
  have ncd : c*d ≠ 0 := by grind
  have nc : c ≠ 0 := by grind
  have nd : d ≠ 0 := by grind
  have eq : f*f/(c*d)*(c*d) = f*f := Field.div_mul_cancel ncd
  have left := congrArg (fun z => z*J) eq
  have scale : f*f/c*c=f*f := Field.div_mul_cancel nc
  have price : (f*f/c)*J/d*d=(f*f/c)*J := Field.div_mul_cancel nd
  have scale2 : J/c*c=J := Field.div_mul_cancel nc
  have row : f*f/d*d=f*f := Field.div_mul_cancel nd
  have priceScaled := congrArg (fun z => z*c) price
  have priceRight := congrArg (fun z => z*J) scale
  have rowRight := congrArg (fun z => z*J) row
  have rowScaled := congrArg (fun z => z*(f*f/d)*d) scale2
  have cancel (u v : K) (e : u*(c*d)=v*(c*d)) : u=v := by
    have := congrArg (fun z => z*(1/(c*d))) e
    have unit : (1:K)/(c*d)*(c*d)=1 := Field.div_mul_cancel ncd
    have := congrArg (fun z => z*u) unit
    have := congrArg (fun z => z*v) unit
    grind
  exact ⟨cancel _ _ (by grind), cancel _ _ (by grind)⟩

/-- A nondecreasing knot pair gives a nonnegative affine slope. -/
theorem affineKnots {l r u v : K} (lt : l < r) (inc : u ≤ v) :
    ∃ c d, 0 ≤ d ∧ u=c+d*l ∧ v=c+d*r := by
  let d := (v-u)/(r-l)
  have link : d*(r-l)=v-u := Field.div_mul_cancel (by grind)
  have pos : 0 ≤ d := by
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos (show 0 < -d by grind) (show 0 < r-l by grind)
    grind
  exact ⟨u-d*l,d,pos,by grind,by grind⟩

theorem pricePressure {a b q W Wl Wr Z Zl Zr : K} (p : 0 ≤ q) (cap : q ≤ 1)
    (ordinary : W ≤ a*Wl+b*Wr) (special : Z ≤ a*Zl+b*Zr) :
    q*W+(1-q)*Z ≤ a*(q*Wl+(1-q)*Zl)+b*(q*Wr+(1-q)*Zr) := by
  have := OrderedRing.mul_nonneg p (show 0 ≤ a*Wl+b*Wr-W by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-q by grind)
    (show 0 ≤ a*Zl+b*Zr-Z by grind)
  grind

/-- Partner ray after the final knot. -/
theorem partnerRay {x m J Jm Y Ym k g A θ : K}
    (ray : m ≤ x) (pressure : J ≤ Jm) (ordinate : Y-Ym ≤ x-m)
    (cost : 0 ≤ g) (nonneg : 0 ≤ A) (slope : A ≤ θ)
    (start : 0 < k-g*Jm-A*Ym) :
    0 < k+θ*(x-m)-g*J-A*Y := by
  have := OrderedRing.mul_nonneg cost (show 0 ≤ Jm-J by grind)
  have := OrderedRing.mul_nonneg nonneg (show 0 ≤ x-m-(Y-Ym) by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ θ-A by grind) (show 0 ≤ x-m by grind)
  grind

/-- First-row ray with f=ρ*x and A=0. -/
theorem firstRay {x m ρ θ τ b β Y k F : K} (ray : m ≤ x)
    (xm : 0 ≤ x) (top : Y ≤ x) (beta : 0 ≤ β) (cap : β ≤ τ)
    (base : 0 ≤ b) (gain : ρ*x ≤ F)
    (start : k < (ρ-τ)*m) (slope : θ+τ ≤ ρ) :
    0 < F-k-θ*(x-m)-β*(Y-b) := by
  have := OrderedRing.mul_nonneg beta (show 0 ≤ x-(Y-b) by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ τ-β by grind) xm
  have := OrderedRing.mul_nonneg (show 0 ≤ ρ-θ-τ by grind) (show 0 ≤ x-m by grind)
  grind

/-- The gain hypothesis used on the first-row ray. -/
theorem rayGain {f c d J : K} (pos : 0 ≤ f) (pc : 0 < c) (pd : 0 < d)
    (bound : f*J ≤ c*d) : f ≤ 2*f-f*f/(c*d)*J := by
  have prod := OrderedRing.mul_pos pc pd
  have eq : f*f/(c*d)*(c*d) = f*f := Field.div_mul_cancel (by grind)
  have := congrArg (fun z => z*J) eq
  have := OrderedRing.mul_nonneg pos (show 0 ≤ c*d-f*J by grind)
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos prod (show 0 < f*f/(c*d)*J-f by grind)
  grind

/-- Secant for the ratio used by the rational type. -/
theorem fractionGap {l r u k : K} (lk : 0 < l+k) (lr : l ≤ r) (up : 0 ≤ u) :
    (fraction k u r-fraction k u l)*((r+k+u)*(l+k+u))=u*(r-l) := by
  have := congrArg (fun z => z*(r+k+u)) (identity lk up)
  have := congrArg (fun z => z*(l+k+u)) (identity (x:=r) (k:=k) (by grind) up)
  grind

theorem cancelFactor {x y z : K} (nonzero : 0 < z) (eq : x*z=y*z) : x=y := by
  have unit : (1:K)/z*z=1 := Field.div_mul_cancel (by grind)
  have := congrArg (fun a => a*x) unit
  have := congrArg (fun a => a*y) unit
  have := congrArg (fun a => a*(1/z)) eq
  grind

/-- Exact rational form of the charge used by the separated checker. -/
theorem rationalCharge {l r u k : K} (lk : 0 < l+k) (lr : l ≤ r)
    (up : 0 ≤ u) (s : K) :
    4*(s*u*(r-l)*(r-l)/(4*(r+k+u)*(l+k)))*fraction k u l =
      s*(r-l)*(fraction k u r-fraction k u l) := by
  let C := s*u*(r-l)*(r-l)/(4*(r+k+u)*(l+k))
  have p := OrderedRing.mul_pos (show 0 < r+k+u by grind)
    (show 0 < l+k+u by grind)
  have den := OrderedRing.mul_pos (OrderedRing.mul_pos (show (0:K) < 4 by grind)
    (show 0 < r+k+u by grind)) lk
  have eq : C*(4*(r+k+u)*(l+k))=s*u*(r-l)*(r-l) := Field.div_mul_cancel (by grind)
  have := congrArg (fun a => 4*C*(r+k+u)*a) (identity lk up)
  have := congrArg (fun a => s*(r-l)*a) (fractionGap lk lr up)
  apply cancelFactor p
  unfold C at *
  grind

#print axioms square
#print axioms productIdentity
#print axioms chargedChord
#print axioms tangent
#print axioms squareTouch
#print axioms squareChord
#print axioms penaltyChord
#print axioms rowChord
#print axioms clearDen
#print axioms mixShift
#print axioms priceChord
#print axioms supportChord
#print axioms lowPriceSupport
#print axioms affineCoord
#print axioms shiftChord
#print axioms samePenalty
#print axioms affineKnots
#print axioms pricePressure
#print axioms partnerRay
#print axioms firstRay
#print axioms rayGain
#print axioms fractionGap
#print axioms cancelFactor
#print axioms rationalCharge

end Partner

