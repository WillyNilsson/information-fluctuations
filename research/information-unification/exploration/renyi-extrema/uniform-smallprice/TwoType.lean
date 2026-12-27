import Partner
import PartnerCount

open Lean.Grind
namespace Partner

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

/-- Ordinary indices, each with a lower and an upper type. -/
def copies (xs : List I) := xs.flatMap (fun i => [(i,false),(i,true)])

theorem inCopies {z : I × Bool} {xs : List I} :
    z ∈ copies xs ↔ z.1 ∈ xs := by
  rcases z with ⟨i,t⟩
  cases t <;> simp [copies]

def share (q : Bool → K) (r : I → Bool → K) (i : I) :=
  q false*r i false+q true*r i true

def split (p : I → K) (q : Bool → K) (r : I → Bool → K) (z : I × Bool) :=
  q z.2*p z.1*(1+r z.1 z.2)

def lift (r : I → Bool → K) (f : I → K) (v : K) (z : I × Bool) :=
  (f z.1+r z.1 z.2*v)/(1+r z.1 z.2)

def charge (p : I → K) (r : I → Bool → K) (c : K) (z : I × Bool) :=
  c/(p z.1*(1+r z.1 z.2))

def scaled (r : I → Bool → K) (D : I → K) (z : I × Bool) :=
  D z.1/(1+r z.1 z.2)

def total (xs : List I) (c : K) := (xs.map (fun _ => c)).sum

variable {xs : List I} {p : I → K} {q : Bool → K} {r : I → Bool → K}

structure Mixture (xs : List I) (p : I → K) (q : Bool → K)
    (r : I → Bool → K) (p0 : K) : Prop where
  rows : ∀ i ∈ xs, 0 < p i
  norm : avg xs p (fun _ => 1) + p0 = 1
  ratios : ∀ i ∈ xs, ∀ t, 0 ≤ r i t
  weights : ∀ t, 0 ≤ q t
  one : q false+q true = 1
  balance : avg xs p (share q r) = p0

theorem splitLift {i : I} {t : Bool} (nr : 0 ≤ r i t)
    (p : I → K) (q : Bool → K) (f : I → K) (v : K) :
    split p q r (i,t)*lift r f v (i,t) =
      q t*p i*(f i+r i t*v) := by
  have cancel : (f i+r i t*v)/(1+r i t)*(1+r i t)=f i+r i t*v :=
    Field.div_mul_cancel (by grind)
  have := congrArg (fun z => q t*p i*z) cancel
  simp only [split,lift]
  grind

/-- All partner expectations are preserved including the exceptional part. -/
theorem liftMean (one : q false+q true=1) (nr : ∀ i ∈ xs, ∀ t, 0 ≤ r i t)
    (p f : I → K) (v : K) :
    avg (copies xs) (split p q r) (lift r f v) =
      avg xs p f + avg xs p (share q r)*v := by
  induction xs with
  | nil => simp [avg,copies]; grind
  | cons i xs ih =>
    have cut : copies (i::xs) = (i,false)::(i,true)::copies xs := rfl
    rw [cut,head,head,head i xs p f,head i xs p (share q r)]
    rw [ih (fun j m => nr j (by simp [m]))]
    rw [splitLift (nr i (by simp) false), splitLift (nr i (by simp) true)]
    have := congrArg (fun x => x*p i*f i) one
    unfold share
    grind

variable {p0 : K}

theorem Mixture.law (s : Mixture xs p q r p0) :
    Law (copies xs) (split p q r) := by
  refine ⟨?_,?_⟩
  · intro z hz
    have mem := inCopies.mp hz
    have := s.ratios z.1 mem z.2
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (s.weights z.2)
      (Std.le_of_lt (s.rows z.1 mem))) (by grind)
  have av := liftMean s.one s.ratios p (fun _ => 1) 1
  have id (ys : List (I × Bool)) (mem : ∀ z ∈ ys, z.1 ∈ xs) :
      avg ys (split p q r) (lift r (fun _ => 1) 1) =
        avg ys (split p q r) (fun _ => 1) := by
    induction ys with
    | nil => rfl
    | cons z ys ih =>
      have := s.ratios z.1 (mem z (by simp)) z.2
      have e : lift r (fun _ => 1) 1 z = 1 := by
        unfold lift
        have h : (1+r z.1 z.2)/(1+r z.1 z.2)*(1+r z.1 z.2) = 1+r z.1 z.2 :=
          Field.div_mul_cancel (by grind)
        simp only [Semiring.mul_one]
        grind
      rw [head,head,e,ih (fun j m => mem j (by simp [m]))]
  rw [id _ (fun _ m => inCopies.mp m),s.balance] at av
  have := s.norm
  grind

theorem quotientPos {x y : K} (px : 0 < x) (py : 0 < y) : 0 < x/y := by
  apply Classical.byContradiction
  intro bad
  have cancel : x/y*y=x := Field.div_mul_cancel (by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ -(x/y) by grind) (Std.le_of_lt py)
  grind

theorem singleCharge {i : I} {t : Bool} (nr : 0 ≤ r i t)
    (pi : 0 < p i) (q : Bool → K) (c : K) :
    split p q r (i,t)*charge p r c (i,t) = q t*c := by
  have den := OrderedRing.mul_pos pi (show 0 < 1+r i t by grind)
  have cancel : c/(p i*(1+r i t))*(p i*(1+r i t))=c :=
    Field.div_mul_cancel (by grind)
  have := congrArg (fun z => q t*z) cancel
  simp only [split,charge]
  grind

/-- Each original index contributes c in total across its two copies. -/
theorem counted (one : q false+q true=1) (nr : ∀ i ∈ xs, ∀ t, 0 ≤ r i t)
    (rows : ∀ i ∈ xs, 0 < p i) (c : K) :
    avg (copies xs) (split p q r) (charge p r c) = total xs c := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have cut : copies (i::xs) = (i,false)::(i,true)::copies xs := rfl
    have add : total (i::xs) c = c+total xs c := by simp [total]
    rw [add,cut,head,head,
      ih (fun j m => nr j (by simp [m])) (fun j m => rows j (by simp [m]))]
    have pi := rows i (by simp)
    rw [singleCharge (nr i (by simp) false) pi, singleCharge (nr i (by simp) true) pi]
    have := congrArg (fun z => z*c) one
    grind

theorem cancelLink {x u j d c : K} (xp : 0 < x) (up : 0 < u)
    (eq : j = x*d) : c/(x*u)*j = c*(d/u) := by
  have pos := OrderedRing.mul_pos xp up
  have v : c/(x*u)*(x*u) = c := Field.div_mul_cancel (by grind)
  have w : d/u*u = d := Field.div_mul_cancel (by grind)
  rw [eq]
  have := congrArg (fun z => z*(d/u)) v
  have := congrArg (fun z => c/(x*u)*x*z) w
  grind

/-- The expected pressure equals the required row charge. -/
theorem Mixture.contact (s : Mixture xs p q r p0)
    (W : I → I → K) (W0 D : I → K)
    (eq : ∀ i ∈ xs, p i*D i = avg xs p (W i)+p0*W0 i)
    (c : K) (z : I × Bool) (hz : z ∈ copies xs) :
    charge p r c z * avg (copies xs) (split p q r)
      (lift r (W z.1) (W0 z.1)) = c*scaled r D z := by
  have mem := inCopies.mp hz
  have := s.ratios z.1 mem z.2
  rw [liftMean s.one s.ratios, s.balance]
  exact cancelLink (s.rows z.1 mem) (show 0 < 1+r z.1 z.2 by grind) (eq z.1 mem).symm

/-- The two-type criterion on the original indices. The average score
on every retained row is the weighted mean of ordinary and exceptional
pressures. A strict pointwise certificate bounds the shifted objective. -/
theorem Mixture.compare (s : Mixture xs p q r p0)
    (W : I → I → K) (W0 D x : I → K) (h c b : K)
    (cp : 0 < c) (dp : ∀ i ∈ xs, 0 < D i)
    (eq : ∀ i ∈ xs, p i*D i = avg xs p (W i)+p0*W0 i)
    (P β f A : I × Bool → K)
    (beta : ∀ z ∈ copies xs, 0 ≤ β z)
    (shift : ∀ z ∈ copies xs, 0 ≤ A z)
    (point : ∀ i ∈ copies xs, ∀ j ∈ copies xs,
      0 < (2*f i-total xs c-P i) -
        (f i*f i/(c*scaled r D i))*lift r (W i.1) (W0 i.1) j +
        P j - β j*(lift r x (-h) i-b) + A i*(b-lift r x (-h) j)) :
    avg xs p x-h*p0 < b := by
  let J := fun i : I × Bool => lift r (W i.1) (W0 i.1)
  let g := fun i => f i*f i/(c*scaled r D i)
  have pos (i : I × Bool) (hi : i ∈ copies xs) : 0 < 1+r i.1 i.2 := by
    have := s.ratios i.1 (inCopies.mp hi) i.2
    grind
  have tpos (i : I × Bool) (hi : i ∈ copies xs) : 0 < charge p r c i :=
    quotientPos cp (OrderedRing.mul_pos (s.rows i.1 (inCopies.mp hi)) (pos i hi))
  have link (i : I × Bool) (hi : i ∈ copies xs) :
      charge p r c i*g i*avg (copies xs) (split p q r) (J i) = f i*f i :=
    pressureLink cp (quotientPos (dp i.1 (inCopies.mp hi)) (pos i hi))
      (s.contact W W0 D eq c i hi)
  have result := s.law.count J (charge p r c) (lift r x (-h)) P β f g A
    (total xs c) b (counted s.one s.ratios s.rows c) tpos beta shift link point
  rw [liftMean s.one s.ratios,s.balance] at result
  grind

/-- Conversion between the reciprocal ratio and the coordinates used
in the partner interpolation lemma. -/
theorem liftCoord {x : I → K} {h : K} {z : I × Bool}
    (nr : 0 ≤ r z.1 z.2) :
    lift r x (-h) z = coord h (x z.1) (1/(1+r z.1 z.2)) := by
  let u := r z.1 z.2
  have pos : 0 < 1+u := by grind
  have one : (1:K)/(1+u)*(1+u)=1 := Field.div_mul_cancel (by grind)
  have eq : (x z.1+u*(-h))/(1+u)*(1+u) = x z.1+u*(-h) :=
    Field.div_mul_cancel (by grind)
  have := congrArg (fun a => (x z.1+u*(-h))/(1+u)*a) one
  have := congrArg (fun a => (1:K)/(1+u)*a) eq
  have := congrArg (fun a => h*a) one
  unfold lift coord
  grind

theorem liftPressure {W : K → K} {x : I → K} {h : K} {z : I × Bool}
    (nr : 0 ≤ r z.1 z.2) :
    lift r (fun i => W (2+x i)) (W (2-h)) z =
      pressure W h (x z.1) (1/(1+r z.1 z.2)) := by
  let u := r z.1 z.2
  let w := W (2+x z.1)
  let v := W (2-h)
  have pos : 0 < 1+u := by grind
  have one : (1:K)/(1+u)*(1+u)=1 := Field.div_mul_cancel (by grind)
  have eq : (w+u*v)/(1+u)*(1+u) = w+u*v := Field.div_mul_cancel (by grind)
  have := congrArg (fun a => (w+u*v)/(1+u)*a) one
  have := congrArg (fun a => (1:K)/(1+u)*a) eq
  have := congrArg (fun a => v*a) one
  unfold lift pressure
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem meanShare (xs : List I) (p : I → K) (q : Bool → K)
    (r : I → Bool → K) :
    avg xs p (share q r) = q false*avg xs p (fun i => r i false) +
      q true*avg xs p (fun i => r i true) := by
  induction xs with
  | nil => simp [avg]; grind
  | cons i xs ih =>
    rw [head,head i xs p (fun j => r j false),head i xs p (fun j => r j true),ih]
    unfold share
    grind

/-- The same mixture works for all rows, prices and tests. -/
theorem mixtureExists (rows : ∀ i ∈ xs, 0 < p i)
    (norm : avg xs p (fun _ => 1) + p0 = 1)
    (ratios : ∀ i ∈ xs, ∀ t, 0 ≤ r i t)
    (lower : avg xs p (fun i => r i false) ≤ p0)
    (upper : p0 ≤ avg xs p (fun i => r i true)) :
    ∃ q, Mixture xs p q r p0 := by
  obtain ⟨a,b,ha,hb,one,eq⟩ := between lower upper
  let q := fun t : Bool => if t then b else a
  refine ⟨q,rows,norm,ratios,?_,one,?_⟩
  · intro t
    cases t
    · exact ha
    · exact hb
  · rw [meanShare]
    exact eq.symm

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem shifted (xs : List I) (p x : I → K) :
    avg xs p (fun i => 2+x i) = 2*avg xs p (fun _ => 1)+avg xs p x := by
  induction xs with
  | nil => simp [avg]; grind
  | cons i xs ih =>
    simp only [head]
    rw [ih]
    grind

theorem unshift {x : I → K} {h b : K}
    (unit : avg xs p (fun _ => 1) + p0 = 1)
    (bound : avg xs p x-h*p0 < b) :
    avg xs p (fun i => 2+x i)+p0*(2-h) < 2+b := by
  rw [shifted]
  grind

/-- End-to-end algebraic criterion. The two ratio bounds, high-contact
identities and the pointwise test imply the original strict upper bound. -/
theorem twoType {x : I → K} {h c b : K}
    (rows : ∀ i ∈ xs, 0 < p i)
    (norm : avg xs p (fun _ => 1) + p0 = 1)
    (ratios : ∀ i ∈ xs, ∀ t, 0 ≤ r i t)
    (lower : avg xs p (fun i => r i false) ≤ p0)
    (upper : p0 ≤ avg xs p (fun i => r i true))
    (W : I → I → K) (W0 D : I → K)
    (cp : 0 < c) (dp : ∀ i ∈ xs, 0 < D i)
    (eq : ∀ i ∈ xs, p i*D i = avg xs p (W i)+p0*W0 i)
    (P β f A : I × Bool → K)
    (beta : ∀ z ∈ copies xs, 0 ≤ β z)
    (shift : ∀ z ∈ copies xs, 0 ≤ A z)
    (point : ∀ i ∈ copies xs, ∀ j ∈ copies xs,
      0 < (2*f i-total xs c-P i) -
        (f i*f i/(c*scaled r D i))*lift r (W i.1) (W0 i.1) j +
        P j - β j*(lift r x (-h) i-b) + A i*(b-lift r x (-h) j)) :
    avg xs p (fun i => 2+x i)+p0*(2-h) < 2+b := by
  obtain ⟨q,mix⟩ := mixtureExists rows norm ratios lower upper
  exact unshift norm (mix.compare W W0 D x h c b cp dp eq P β f A beta shift point)

#print axioms inCopies
#print axioms splitLift
#print axioms liftMean
#print axioms Mixture.law
#print axioms quotientPos
#print axioms singleCharge
#print axioms counted
#print axioms cancelLink
#print axioms Mixture.contact
#print axioms Mixture.compare
#print axioms liftCoord
#print axioms liftPressure
#print axioms meanShare
#print axioms mixtureExists
#print axioms shifted
#print axioms unshift
#print axioms twoType

end Partner

