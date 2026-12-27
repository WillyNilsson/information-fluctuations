import Std
open Lean.Grind
namespace Partner

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

def avg (xs : List I) (p f : I → K) :=
  (xs.map (fun i => p i*f i)).sum

variable {xs : List I} {p f : I → K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem head (x : I) (xs : List I) (p f : I → K) :
    avg (x :: xs) p f = p x*f x + avg xs p f := by
  simp [avg]

structure Law (xs : List I) (p : I → K) : Prop where
  nn : ∀ i ∈ xs, 0 ≤ p i
  norm : avg xs p (fun _ => 1) = 1

theorem avgNonneg (h : ∀ i ∈ xs, 0 ≤ p i) (g : ∀ i ∈ xs, 0 ≤ f i) :
    0 ≤ avg xs p f := by
  induction xs with
  | nil => simp [avg]
  | cons x xs ih =>
    have := OrderedRing.mul_nonneg (h x (by simp)) (g x (by simp))
    have := ih (fun i a => h i (by simp [a])) (fun i a => g i (by simp [a]))
    rw [head]
    grind

theorem positiveOrZero (h : ∀ i ∈ xs, 0 ≤ p i) (g : ∀ i ∈ xs, 0 < f i) :
    0 < avg xs p f ∨ avg xs p (fun _ => 1) = 0 := by
  induction xs with
  | nil => right; rfl
  | cons x xs ih =>
    have h' (i : I) (m : i ∈ xs) := h i (by simp [m])
    have g' (i : I) (m : i ∈ xs) := g i (by simp [m])
    rw [head,head]
    by_cases px : 0 < p x
    · have := OrderedRing.mul_pos px (g x (by simp))
      have := avgNonneg h' (fun i m => Std.le_of_lt (g' i m))
      left
      grind
    have := h x (by simp)
    have := ih h' g'
    grind

theorem Law.strict (law : Law xs p) (g : ∀ i ∈ xs, 0 < f i) :
    0 < avg xs p f := by
  have := law.norm
  have := positiveOrZero law.nn g
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- Average the pointwise test over the partner variable. -/
theorem meanTest (xs : List I) (p J P β Y : I → K) (c g R A b : K) :
    avg xs p (fun i => c-g*J i + P i - β i*R + A*(b-Y i)) =
      c * avg xs p (fun _ => 1) - g*avg xs p J + avg xs p P -
      avg xs p β * R + A*(b*avg xs p (fun _ => 1)-avg xs p Y) := by
  induction xs with
  | nil => simp [avg]; grind
  | cons x xs ih =>
    simp only [head]
    rw [ih]
    grind

/-- The nonnegative square (T-f)^2 is the row comparison. -/
theorem squareBound {T u g j : K} (positive : 0 < T)
    (link : T*g*j = u*u) : 2*u-g*j ≤ T := by
  have sq : 0 ≤ (T-u)*(T-u) := by
    by_cases p : 0 ≤ T-u
    · exact OrderedRing.mul_nonneg p p
    have p' : 0 ≤ -(T-u) := by grind
    have := OrderedRing.mul_nonneg p' p'
    grind
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos positive (show 0 < 2*u-g*j-T by grind)
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem meanSecond (xs : List I) (p T P Y : I → K) (m u β b : K) :
    avg xs p (fun i => T i - m - P i + u - β*(Y i-b)) =
      avg xs p T - m*avg xs p (fun _ => 1) - avg xs p P +
      u*avg xs p (fun _ => 1) - β*(avg xs p Y-b*avg xs p (fun _ => 1)) := by
  induction xs with
  | nil => simp [avg]; grind
  | cons x xs ih =>
    simp only [head]
    rw [ih]
    grind

/-- A pointwise two-type certificate gives a strict bound on the mean.
T is the row mass reciprocal times the scaling constant. The pressure
coefficient g is the factor multiplying J in the pointwise test. -/
theorem Law.count (law : Law xs p) (J : I → I → K)
    (T Y P β f g A : I → K) (m b : K)
    (counted : avg xs p T = m)
    (positive : ∀ i ∈ xs, 0 < T i)
    (beta : ∀ i ∈ xs, 0 ≤ β i)
    (shift : ∀ i ∈ xs, 0 ≤ A i)
    (contact : ∀ i ∈ xs, T i*g i*avg xs p (J i) = f i*f i)
    (point : ∀ i ∈ xs, ∀ j ∈ xs,
      0 < (2*f i-m-P i)-g i*J i j + P j - β j*(Y i-b) + A i*(b-Y j)) :
    avg xs p Y < b := by
  apply Classical.byContradiction
  intro bad
  have large : 0 ≤ avg xs p Y-b := by grind
  have one := law.norm
  have each (i : I) (mem : i ∈ xs) :
      0 < T i-m-P i+avg xs p P-avg xs p β*(Y i-b) := by
    have row := law.strict (point i mem)
    rw [meanTest,one] at row
    have lim := squareBound (positive i mem) (contact i mem)
    have := OrderedRing.mul_nonneg (shift i mem) large
    grind
  have second := law.strict each
  rw [meanSecond,one,counted] at second
  have := OrderedRing.mul_nonneg (avgNonneg law.nn beta) large
  grind

/-- Conversion from the denominator form used by the numerical test. -/
theorem pressureLink {T j d c u : K} (pos : 0 < c) (den : 0 < d)
    (eq : T*j = c*d) : T*(u*u/(c*d))*j = u*u := by
  have p := OrderedRing.mul_pos pos den
  have cancel : u*u/(c*d)*(c*d) = u*u := Field.div_mul_cancel (by grind)
  have := congrArg (fun y => u*u/(c*d)*y) eq
  grind

#print axioms head
#print axioms avgNonneg
#print axioms positiveOrZero
#print axioms Law.strict
#print axioms meanTest
#print axioms squareBound
#print axioms meanSecond
#print axioms Law.count
#print axioms pressureLink

end Partner

