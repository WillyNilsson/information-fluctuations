import PairCount

open Lean.Grind
namespace Partner

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}
variable {xs : List I} {p π : I → K}

/-- Payment when two rows are removed. A surplus D covers a clipped
shift. Without clipping take D=0. The reciprocal mass L is scaled by pa. -/
theorem payment (y X : I → K) (pa p0 R x h q L δ D : K)
    (norm : avg xs p (fun _ => 1) + pa + p0 = 1) (ratio : pa*q = p0)
    (recip : avg xs p (fun i => 1/y i) = pa*L)
    (cd : pa*(δ*L) = pa*(R*(1+q)+x-q*h) + D)
    (formula : ∀ i ∈ xs, X i = y i+R+δ/y i) :
    avg xs p X = avg xs p y+pa*x-p0*h+R+D := by
  have eq (ys : List I) (test : ∀ i ∈ ys, X i = y i+R+δ/y i) :
      avg ys p X = avg ys p y + R*avg ys p (fun _ => 1) +
        δ*avg ys p (fun i => 1/y i) := by
    induction ys with
    | nil => simp [avg]; grind
    | cons i ys ih =>
      have := test i (by simp)
      have := ih (fun j hj => test j (by simp [hj]))
      have di : δ/y i = δ*(1/y i) := by
        rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
        grind
      have := congrArg (fun z => p i*z) (test i (by simp))
      simp only [head]
      grind
  have res := eq xs formula
  rw [recip] at res
  have := congrArg (fun z => z*R) norm
  have := congrArg (fun z => z*(R-h)) ratio
  grind

/-- Scalar positive-part identity. n is R*(1+q)+x-q*h and r is how
much the two omitted offsets lie below the constant after averaging. -/
theorem clippedPayment {pa p0 q R x h r n s u : K}
    (ratio : pa*q = p0) (plus : 0 < 1+q)
    (atR : (1+q)*r = q*h-x) (arg : n = R*(1+q)+x-q*h)
    (clipN : (0 ≤ n ∧ s=n) ∨ (n ≤ 0 ∧ s=0))
    (clipU : (R ≤ r ∧ u=r-R) ∨ (r ≤ R ∧ u=0)) :
    pa*s = pa*(R*(1+q)+x-q*h)+(p0+pa)*u := by
  have link : (1+q)*(r-R) = -n := by grind
  have eq : s = n+(1+q)*u := by
    rcases clipN with ⟨pn,en⟩ | ⟨pn,en⟩ <;>
      rcases clipU with ⟨pr,er⟩ | ⟨pr,er⟩
    · have := OrderedRing.mul_nonneg (Std.le_of_lt plus) (show 0 ≤ r-R by grind)
      have := congrArg (fun z => (1+q)*z) er
      grind
    · grind
    · have := congrArg (fun z => (1+q)*z) er
      grind
    · have := OrderedRing.mul_nonneg (Std.le_of_lt plus) (show 0 ≤ R-r by grind)
      grind
  have := congrArg (fun z => z*pa) eq
  have := congrArg (fun z => z*pa) arg
  have := congrArg (fun z => z*u) ratio
  grind

/-- Replacing retained offsets y by X costs at most their extra
weight times t, since all retained secants T i are at most t. -/
theorem secantShift (y X T : I → K) (v t C : K)
    (nn : ∀ i ∈ xs, 0 ≤ p i) (weight : ∀ i ∈ xs, v*π i = p i*X i)
    (rise : ∀ i ∈ xs, y i ≤ X i) (secants : ∀ i ∈ xs, T i ≤ t) :
    avg xs p (fun i => C-y i*T i) ≤
      C*avg xs p (fun _ => 1) - v*avg xs π T + t*(avg xs p X-avg xs p y) := by
  induction xs with
  | nil => simp [avg]; grind
  | cons i xs ih =>
    have w := weight i (by simp)
    have e := rise i (by simp)
    have s := secants i (by simp)
    have := congrArg (fun z => z*T i) w
    have := OrderedRing.mul_nonneg (nn i (by simp))
      (OrderedRing.mul_nonneg (show 0 ≤ X i-y i by grind) (show 0 ≤ t-T i by grind))
    have := ih (fun j hj => nn j (by simp [hj])) (fun j hj => weight j (by simp [hj]))
      (fun j hj => rise j (by simp [hj])) (fun j hj => secants j (by simp [hj]))
    simp only [head]
    grind


/-- The probability deficit 1-P estimates the missing mass. Its
positive part is also admissible as U, since it is pointwise larger. -/
theorem Law.deficit (law : Law xs π) (p X U : I → K) (m B v : K)
    (large : B ≤ v)
    (mass : avg xs p (fun _ => 1) + m = 1)
    (pos : ∀ i ∈ xs, 0 < X i) (upper : ∀ i ∈ xs, v*π i ≤ p i*X i)
    (corr : ∀ i ∈ xs, 1-B/X i ≤ U i) :
    m ≤ avg xs π U := by
  have step (i : I) (hi : i ∈ xs) : π i*(1-U i) ≤ p i := by
    have xi := pos i hi
    have up := upper i hi
    have ui := corr i hi
    have ni := law.nn i hi
    have cancel : B/X i*X i = B := Field.div_mul_cancel (by grind)
    have := OrderedRing.mul_nonneg (Std.le_of_lt xi) (show 0 ≤ B/X i-(1-U i) by grind)
    have := OrderedRing.mul_nonneg ni (show 0 ≤ v-X i*(1-U i) by grind)
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos xi (show 0 < π i*(1-U i)-p i by grind)
    grind
  have all (ys : List I) (test : ∀ i ∈ ys, π i*(1-U i) ≤ p i) :
      avg ys π (fun _ => 1) - avg ys π U ≤ avg ys p (fun _ => 1) := by
    induction ys with
    | nil => simp [avg]; grind
    | cons i ys ih =>
      have := test i (by simp)
      have := ih (fun j hj => test j (by simp [hj]))
      rw [head,head,head]
      grind
  have := all xs step
  have := law.norm
  grind

/-- Apply the signed contact identity and a scalar pressure allowance.
The term D is the extra payment when the shift has been clipped. -/
theorem Law.removed (law : Law xs π) (p y X T U : I → K)
    (B v R D pa p0 h x C t tm d s Ω : K)
    (large : B ≤ v) (nn : ∀ i ∈ xs, 0 ≤ p i)
    (norm : avg xs p (fun _ => 1) + pa + p0 = 1)
    (weight : ∀ i ∈ xs, v*π i = p i*X i)
    (paid : avg xs p X = avg xs p y+pa*x-p0*h+R+D)
    (rise : ∀ i ∈ xs, y i ≤ X i)
    (sec : ∀ i ∈ xs, 0 ≤ T i ∧ T i ≤ t)
    (contact : d = p0*(C+h*tm)+pa*(C-x*t)+avg xs p (fun i => C-y i*T i))
    (allowance : C+(R+D)*t+p0*h*(tm-t) ≤ s+Ω*(pa+p0))
    (no : 0 ≤ Ω) (missing : pa+p0 ≤ avg xs π U) :
    d ≤ s-B*avg xs π T+Ω*avg xs π U := by
  have bound := secantShift y X T v t C nn weight rise (fun i hi => (sec i hi).2)
  rw [paid] at bound
  have := OrderedRing.mul_nonneg (show 0 ≤ v-B by grind)
    (avgNonneg law.nn (fun i hi => (sec i hi).1))
  have := OrderedRing.mul_nonneg no (show 0 ≤ avg xs π U-(pa+p0) by grind)
  have := congrArg (fun z => z*C) norm
  grind

/-- Absorb the price-independent allowance into an adjusted secant. -/
def adjusted (T U : I → K) (Ω B : K) (i : I) := T i-(Ω/B)*U i

theorem adjustedValue (T U : I → K) (Ω B : K) (i : I) (pb : 0 < B) :
    B*adjusted T U Ω B i = B*T i-Ω*U i := by
  have cancel : Ω/B*B = Ω := Field.div_mul_cancel (by grind)
  have := congrArg (fun z => z*U i) cancel
  unfold adjusted
  grind

theorem adjustedMean (T U : I → K) (Ω B : K) (xs : List I)
    (π : I → K) (pb : 0 < B) :
    B*avg xs π (adjusted T U Ω B) = B*avg xs π T-Ω*avg xs π U := by
  induction xs with
  | nil => simp [avg]; grind
  | cons i xs ih =>
    have := congrArg (fun z => z*π i) (adjustedValue T U Ω B i pb)
    rw [head,head,head]
    grind


/-- Pressure allowance with no clipping. Here t is D_x, tm is
D_{-h}, l is a lower bound on D_x and u an upper bound on D_{-h}. -/
theorem signedAllowance {R A t tm l u d e C m : K}
    (nr : 0 ≤ R) (ar : R ≤ A) (nm : 0 ≤ m) (ma : m ≤ A)
    (low : l ≤ t) (high : t ≤ d) (upper : tm ≤ u) (ne : 0 ≤ e)
    (scalar : (A-R)*(d-l)-A*(d-u) ≤ e) :
    C+R*t+m*(tm-t) ≤ C+R*d+e := by
  by_cases dec : tm ≤ t
  · have := OrderedRing.mul_nonneg nm (show 0 ≤ t-tm by grind)
    have := OrderedRing.mul_nonneg nr (show 0 ≤ d-t by grind)
    grind
  have := OrderedRing.mul_nonneg (show 0 ≤ A-m by grind) (show 0 ≤ tm-t by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ A-R by grind) (show 0 ≤ t-l by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ A by grind) (show 0 ≤ u-tm by grind)
  grind

/-- Pressure allowance with a clipped correction. L denotes R_*, m
is the omitted mass, a is p0*h/m, and r is the clipping surplus
per unit of omitted mass. -/
theorem clippedAllowance {R L A t tm l u d Ω C m a r : K}
    (nr : 0 ≤ R) (al : L ≤ A) (nm : 0 ≤ m) (ma : m ≤ 1)
    (na : 0 ≤ a) (aa : a ≤ A) (rl : r ≤ L-R) (nt : 0 ≤ t)
    (low : l ≤ t) (high : t ≤ d) (upper : tm ≤ u)
    (small : (L-R)*t ≤ Ω)
    (scalar : (A-L)*(d-l)-A*(d-u)+(L-R)*d ≤ Ω) :
    C+(R+m*r)*t+(m*a)*(tm-t) ≤ C+R*d+Ω*m := by
  have surplus := OrderedRing.mul_nonneg (show 0 ≤ L-R-r by grind) nt
  have delta := OrderedRing.mul_nonneg nr (show 0 ≤ d-t by grind)
  have bound : a*(tm-t)+r*t ≤ Ω+R*(d-t) := by
    by_cases dec : tm ≤ t
    · have := OrderedRing.mul_nonneg na (show 0 ≤ t-tm by grind)
      grind
    have := OrderedRing.mul_nonneg (show 0 ≤ A-a by grind) (show 0 ≤ tm-t by grind)
    have := OrderedRing.mul_nonneg (show 0 ≤ A-L by grind) (show 0 ≤ t-l by grind)
    have := OrderedRing.mul_nonneg (show 0 ≤ A by grind) (show 0 ≤ u-tm by grind)
    grind
  have := OrderedRing.mul_nonneg nm
    (show 0 ≤ Ω+R*(d-t)-(a*(tm-t)+r*t) by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-m by grind) delta
  grind


theorem offsetBounds {y X W δ L R : K} (pos : 0 < y)
    (nr : 0 ≤ R) (nδ : 0 ≤ δ) (limit : δ ≤ L)
    (formula : X = y+R+δ/y) (cap : W = y+R+L/y) :
    y ≤ X ∧ X ≤ W := by
  have eq : δ/y*y = δ := Field.div_mul_cancel (by grind)
  have eql : L/y*y = L := Field.div_mul_cancel (by grind)
  have z : 0 ≤ δ/y := by
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos pos (show 0 < -(δ/y) by grind)
    grind
  have up : δ/y ≤ L/y := by
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos pos (show 0 < δ/y-L/y by grind)
    grind
  grind

/-- Two-row compression, with or without a clipped shift. The input
contact identity is for the *unmodified* secants T. All pointwise
pair tests use majorants evaluated at W, the upper shifted offset. -/
theorem compressed (xs : List I) (p y X W a d C t tm s Ω g z U : I → K)
    (H T : I → I → K) (pa p0 R x h q L δ δcap D B c V : K)
    (norm : avg xs p (fun _ => 1) + pa + p0 = 1) (ratio : pa*q = p0)
    (nn : ∀ i ∈ xs, 0 ≤ p i) (mass : 0 ≤ pa+p0)
    (offset : ∀ i ∈ xs, 0 < y i)
    (value : V = 2+avg xs p y+pa*x-p0*h)
    (recip : avg xs p (fun i => 1/y i) = pa*L)
    (cd : pa*(δ*L) = pa*(R*(1+q)+x-q*h) + D)
    (nr : 0 ≤ R) (nδ : 0 ≤ δ) (limit : δ ≤ δcap) (nd : 0 ≤ D)
    (formula : ∀ i ∈ xs, X i = y i+R+δ/y i)
    (cap : ∀ i ∈ xs, W i = y i+R+δcap/y i)
    (pc : 0 < c) (pb : 0 < B) (count : total xs c = B)
    (sec : ∀ i ∈ xs, ∀ j ∈ xs, 0 ≤ T i j ∧ T i j ≤ t i)
    (contact : ∀ i ∈ xs, p i*d i = p0*(C i+h*tm i)+pa*(C i-x*t i)+
      avg xs p (fun j => C i-y j*T i j))
    (allow : ∀ i ∈ xs, C i+(R+D)*t i+p0*h*(tm i-t i) ≤ s i+Ω i*(pa+p0))
    (corr : ∀ i ∈ xs, 1-B/W i ≤ U i)
    (no : ∀ i ∈ xs, 0 ≤ Ω i)
    (gn : ∀ i ∈ xs, 0 ≤ g i) (den : ∀ i ∈ xs, 0 < d i)
    (bracket : ∀ i ∈ xs, ∀ j ∈ xs, s i-B*T i j+Ω i*U j ≤ H i j)
    (point : ∀ i ∈ xs, ∀ j ∈ xs,
      directed (a i) (W i) c (d i) (H i j) + directed (a j) (W j) c (d j) (H j i) <
      2+g i*(B/W j-1)+g j*(B/W i-1)-2*z i*z j) :
    V < 2+B-R := by
  apply Classical.byContradiction
  intro bad
  let v := avg xs p X
  have paid := payment y X pa p0 R x h q L δ D norm ratio recip cd formula
  have large : B ≤ v := by unfold v; grind
  have pv : 0 < v := by grind
  have bounds (i : I) (hi : i ∈ xs) :=
    offsetBounds (offset i hi) nr nδ limit (formula i hi) (cap i hi)
  have xn (i : I) (hi : i ∈ xs) : 0 ≤ X i := by
    have := offset i hi
    have := bounds i hi
    grind
  have wn (i : I) (hi : i ∈ xs) : 0 < W i := by
    have := offset i hi
    have := bounds i hi
    grind
  let π := fun i => p i*X i/v
  obtain ⟨law,weight⟩ := shiftedLaw (π := π) p X v pv nn xn rfl (fun _ _ => rfl)
  have upper (i : I) (hi : i ∈ xs) : v*π i ≤ p i*W i := by
    rw [weight i hi]
    have := (bounds i hi).2
    have := OrderedRing.mul_nonneg (nn i hi) (show 0 ≤ W i-X i by grind)
    grind
  have totalMass : avg xs p (fun _ => 1)+(pa+p0) = 1 := by grind
  have miss := law.deficit p W U (pa+p0) B v large totalMass wn upper corr
  let T' := fun i => adjusted (T i) U (Ω i) B
  have major (i : I) (hi : i ∈ xs) (j : I) (hj : j ∈ xs) :
      s i-B*T' i j ≤ H i j := by
    unfold T'
    rw [adjustedValue (T i) U (Ω i) B j pb]
    have := bracket i hi j hj
    grind
  have row (le : B ≤ v) (i : I) (hi : i ∈ xs) :
      p i*d i ≤ s i-B*avg xs π (T' i) := by
    have comp := law.removed p y X (T i) U B v R D pa p0 h x (C i) (t i) (tm i)
      (p i*d i) (s i) (Ω i) le nn norm weight paid
      (fun j hj => (bounds j hj).1) (sec i hi) (contact i hi)
      (allow i hi) (no i hi) miss
    unfold T'
    rw [adjustedMean (T i) U (Ω i) B xs π pb]
    grind
  have strict := law.retained p W a d s g z H T' v c B pv pc (Std.le_of_lt pb)
    count (by grind) wn upper gn den major row point
  grind

#print axioms payment
#print axioms clippedPayment
#print axioms secantShift
#print axioms Law.deficit
#print axioms Law.removed
#print axioms adjustedValue
#print axioms adjustedMean
#print axioms signedAllowance
#print axioms clippedAllowance
#print axioms offsetBounds
#print axioms compressed

end Partner

