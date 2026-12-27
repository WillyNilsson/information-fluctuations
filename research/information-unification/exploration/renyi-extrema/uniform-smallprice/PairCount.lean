import PartnerGrid
import TwoType

open Lean.Grind
namespace Partner

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem meanZero (xs : List I) (p : I → K) : avg xs p (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [head,ih]; grind

/-- Transposition on the two copies of the retained list. -/
theorem transposeMean (xs ys : List I) (p : I → K) (F : I → I → K) :
    avg xs p (fun i => avg ys p (F i)) =
    avg ys p (fun j => avg xs p (fun i => F i j)) := by
  induction xs with
  | nil =>
    change 0 = avg ys p (fun _ => 0)
    exact (meanZero ys p).symm
  | cons i xs ih =>
    rw [head,ih]
    simp only [head]
    clear ih
    induction ys with
    | nil => simp [avg]; grind
    | cons j ys ih => rw [head,head,head]; grind

theorem affineMean (xs : List I) (p U V Z F G : I → K) (c a b e : K) :
    avg xs p (fun i => c+a*U i+b*V i+e*Z i-F i-G i) =
    c*avg xs p (fun _ => 1) + a*avg xs p U + b*avg xs p V +
      e*avg xs p Z - avg xs p F - avg xs p G := by
  induction xs with
  | nil => simp [avg]; grind
  | cons i xs ih => simp only [head]; rw [ih]; grind

end

variable {xs : List I} {π : I → K}

/-- The strict test on each pair gives a bound on the mean, even for
corrections z of both signs. The weight π is shared by the two copies. -/
theorem Law.pairBound (law : Law xs π) (F : I → I → K) (P g z : I → K)
    (pen : avg xs π P ≤ 1) (gn : ∀ i ∈ xs, 0 ≤ g i)
    (point : ∀ i ∈ xs, ∀ j ∈ xs, F i j+F j i <
      2+g i*(P j-1)+g j*(P i-1)-2*z i*z j) :
    avg xs π (fun i => avg xs π (F i)) < 1 := by
  have one := law.norm
  have first (i : I) (hi : i ∈ xs) :
      0 < (2-avg xs π g)+(avg xs π P-1)*g i+avg xs π g*P i+
        (-2*avg xs π z)*z i-avg xs π (F i)-avg xs π (fun j => F j i) := by
    have row (j : I) (hj : j ∈ xs) :
        0 < (2-g i)+g i*P j+(P i-1)*g j+(-2*z i)*z j-F i j-F j i := by
      have := point i hi j hj
      grind
    have test := law.strict row
    rw [affineMean xs π P g z (F i) (fun j => F j i),one] at test
    grind
  have test := law.strict first
  rw [affineMean xs π g P z (fun i => avg xs π (F i))
    (fun i => avg xs π (fun j => F j i)),one,← transposeMean xs xs π F] at test
  have := OrderedRing.mul_nonneg (avgNonneg law.nn gn) (show 0 ≤ 1-avg xs π P by grind)
  have := square (avg xs π z)
  grind


/-- Endpoint contact estimate multiplied by the row weight. -/
theorem rowX {w p X d k : K} (upper : w ≤ p*X) (nx : 0 ≤ X) (dd : 0 < d)
    (contact : p*d ≤ k) : w*d ≤ X*k := by
  have := OrderedRing.mul_nonneg (show 0 ≤ d by grind) (show 0 ≤ p*X-w by grind)
  have := OrderedRing.mul_nonneg nx (show 0 ≤ k-p*d by grind)
  grind

/-- Positive part may be taken on the right of each trial before averaging. -/
theorem clipping (law : Law xs π) (H T : I → K) (shift B : K)
    (h : ∀ i ∈ xs, shift-B*T i ≤ H i) :
    shift-B*avg xs π T ≤ avg xs π H := by
  have nn := avgNonneg law.nn (f := fun i => H i - (shift-B*T i))
    (fun i hi => by have := h i hi; grind)
  have eq (ys : List I) : avg ys π (fun i => H i - (shift-B*T i)) =
      avg ys π H - (shift*avg ys π (fun _ => 1) - B*avg ys π T) := by
    induction ys with
    | nil => simp [avg]; grind
    | cons i ys ih => simp only [head]; rw [ih]; grind
  rw [eq,law.norm] at nn
  grind

/-- One oriented summand of the pair comparison. -/
def directed (a X c d k : K) := 2-2*a+a*a*X/(c*d)*k

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem meanDirected (ys : List I) (p H : I → K) (a X c d : K) :
    avg ys p (fun j => directed a X c d (H j)) =
      (2-2*a)*avg ys p (fun _ => 1)+a*a*X/(c*d)*avg ys p H := by
  induction ys with
  | nil => simp [avg]; grind
  | cons i ys ih => simp only [head]; rw [ih]; unfold directed; grind

/-- The nonnegative square (c-a*w)^2 and the contact estimate. -/
theorem rowLimit {w c a X d k : K} (nw : 0 ≤ w) (dc : 0 < c) (dd : 0 < d)
    (bound : w*d ≤ X*k) :
    w*(2-directed a X c d k) ≤ c := by
  let g := a*a*X/(c*d)
  have p := OrderedRing.mul_pos dc dd
  have eq : g * (c*d) = a*a*X := Field.div_mul_cancel (by grind)
  have times := congrArg (fun z => z*k) eq
  have up : a*a*w ≤ c*g*k := by
    have := OrderedRing.mul_nonneg (square a) (show 0 ≤ X*k-w*d by grind)
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos dd (show 0 < a*a*w-c*g*k by grind)
    grind
  have step := OrderedRing.mul_nonneg nw (show 0 ≤ c*g*k-a*a*w by grind)
  have sq := square (c-a*w)
  change w*(2-(2-2*a+g*k)) ≤ c
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos dc (show 0 < w*(2-(2-2*a+g*k))-c by grind)
  grind


theorem rowSum (T : I → K) (v c : K)
    (test : ∀ i ∈ xs, (v*π i)*(2-T i) ≤ c) :
    v*(2*avg xs π (fun _ => 1) - avg xs π T) ≤ total xs c := by
  induction xs with
  | nil => simp [avg,total]; grind
  | cons i xs ih =>
    have := test i (by simp)
    have := ih (fun j hj => test j (by simp [hj]))
    have cons : total (i::xs) c = c+total xs c := by simp [total]
    rw [head,head,cons]
    grind

theorem Law.cap (law : Law xs π) (F : I → I → K) (P g z : I → K) (v c : K)
    (pv : 0 < v) (pen : avg xs π P ≤ 1) (gn : ∀ i ∈ xs, 0 ≤ g i)
    (rows : ∀ i ∈ xs, (v*π i)*(2-avg xs π (F i)) ≤ c)
    (point : ∀ i ∈ xs, ∀ j ∈ xs, F i j+F j i <
      2+g i*(P j-1)+g j*(P i-1)-2*z i*z j) :
    v < total xs c := by
  have lower := rowSum (fun i => avg xs π (F i)) v c rows
  rw [law.norm] at lower
  have bound := law.pairBound F P g z pen gn point
  have := OrderedRing.mul_pos pv
    (show 0 < 1-avg xs π (fun i => avg xs π (F i)) by grind)
  grind

/-- The probability correction uses P(i)=B/X⁺(i), where X⁺ is an
upper bound on the actual shifted offset of each retained row. -/
theorem penalty {B v : K} (p X : I → K)
    (pv : 0 < v) (nb : 0 ≤ B) (large : B ≤ v)
    (mass : avg xs p (fun _ => 1) ≤ 1)
    (pos : ∀ i ∈ xs, 0 < X i) (upper : ∀ i ∈ xs, v*π i ≤ p i*X i) :
    avg xs π (fun i => B/X i) ≤ 1 := by
  have step (i : I) (hi : i ∈ xs) : v*π i*(B/X i) ≤ p i*B := by
    have xi := pos i hi
    have up := upper i hi
    have cancel : B/X i*X i = B := Field.div_mul_cancel (by grind)
    have := congrArg (fun z => z*(v*π i)) cancel
    have := OrderedRing.mul_nonneg nb (show 0 ≤ p i*X i-v*π i by grind)
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos xi (show 0 < v*π i*(B/X i)-p i*B by grind)
    grind
  have all (ys : List I) (test : ∀ i ∈ ys, v*π i*(B/X i) ≤ p i*B) :
      v*avg ys π (fun i => B/X i) ≤ B*avg ys p (fun _ => 1) := by
    induction ys with
    | nil => simp [avg]; grind
    | cons i ys ih =>
      have := test i (by simp)
      have := ih (fun j hj => test j (by simp [hj]))
      rw [head,head]
      grind
  have := all xs step
  have := OrderedRing.mul_nonneg nb (show 0 ≤ 1-avg xs p (fun _ => 1) by grind)
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos pv
    (show 0 < avg xs π (fun i => B/X i)-1 by grind)
  grind


/-- Reweighting the retained list by shifted offsets. -/
theorem shiftedLaw (p X : I → K) (v : K) (positive : 0 < v)
    (nn : ∀ i ∈ xs, 0 ≤ p i) (xn : ∀ i ∈ xs, 0 ≤ X i)
    (eq : avg xs p X = v)
    (defn : ∀ i ∈ xs, π i = p i*X i/v) :
    Law xs π ∧ ∀ i ∈ xs, v*π i = p i*X i := by
  have step (i : I) (hi : i ∈ xs) : v*π i = p i*X i := by
    have := defn i hi
    have : p i*X i/v*v = p i*X i := Field.div_mul_cancel (by grind)
    grind
  have weight (i : I) (hi : i ∈ xs) : 0 ≤ π i := by
    have := step i hi
    have := OrderedRing.mul_nonneg (nn i hi) (xn i hi)
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos positive (show 0 < -π i by grind)
    grind
  have all (ys : List I) (test : ∀ i ∈ ys, v*π i = p i*X i) :
      v*avg ys π (fun _ => 1) = avg ys p X := by
    induction ys with
    | nil => simp [avg]; grind
    | cons i ys ih =>
      have := test i (by simp)
      have := ih (fun j hj => test j (by simp [hj]))
      rw [head,head]
      grind
  have norm : avg xs π (fun _ => 1) = 1 := by
    have := all xs step
    grind
  exact ⟨⟨weight,norm⟩,step⟩

/-- All pointwise tests are on the *upper* offsets X. T is the secant,
s is the row shift, and H majorizes the signed bracket s-B*T. -/
theorem Law.retained (law : Law xs π) (p X a d s g z : I → K)
    (H T : I → I → K) (v c B : K)
    (pv : 0 < v) (pc : 0 < c) (nb : 0 ≤ B) (count : total xs c = B)
    (mass : avg xs p (fun _ => 1) ≤ 1) (pos : ∀ i ∈ xs, 0 < X i)
    (upper : ∀ i ∈ xs, v*π i ≤ p i*X i)
    (gn : ∀ i ∈ xs, 0 ≤ g i) (den : ∀ i ∈ xs, 0 < d i)
    (bracket : ∀ i ∈ xs, ∀ j ∈ xs, s i-B*T i j ≤ H i j)
    (contact : B ≤ v → ∀ i ∈ xs, p i*d i ≤ s i-B*avg xs π (T i))
    (point : ∀ i ∈ xs, ∀ j ∈ xs,
      directed (a i) (X i) c (d i) (H i j) + directed (a j) (X j) c (d j) (H j i) <
      2+g i*(B/X j-1)+g j*(B/X i-1)-2*z i*z j) :
    v < B := by
  apply Classical.byContradiction
  intro bad
  have large : B ≤ v := by grind
  have pen := penalty p X pv nb large mass pos upper
  let F (i j : I) := directed (a i) (X i) c (d i) (H i j)
  have rows (i : I) (hi : i ∈ xs) : v*π i*(2-avg xs π (F i)) ≤ c := by
    have clip := clipping law (H i) (T i) (s i) B (bracket i hi)
    have cnt := contact large i hi
    have posx := pos i hi
    have bound := rowX (upper i hi) (Std.le_of_lt posx) (den i hi)
      (show p i*d i ≤ avg xs π (H i) by grind)
    have nw := OrderedRing.mul_nonneg (Std.le_of_lt pv) (law.nn i hi)
    unfold F
    rw [meanDirected,law.norm]
    have := rowLimit (a := a i) nw pc (den i hi) bound
    unfold directed at this
    grind
  have cap := law.cap F (fun i => B/X i) g z v c pv pen gn rows point
  rw [count] at cap
  contradiction

#print axioms meanZero
#print axioms transposeMean
#print axioms affineMean
#print axioms Law.pairBound
#print axioms rowX
#print axioms clipping
#print axioms meanDirected
#print axioms rowLimit
#print axioms rowSum
#print axioms Law.cap
#print axioms penalty
#print axioms shiftedLaw
#print axioms Law.retained

end Partner

