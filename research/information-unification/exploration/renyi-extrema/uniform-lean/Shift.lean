import Finite
open Lean.Grind
namespace UniformShift
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}

/-- The full law is the concatenation of M (retained) and T (removed).
The kernel is denoted by ker, the shift by h and the threshold by B. -/
structure Model (R K : Type) where
  M : List R
  T : List R
  m : R → K
  s : R → K
  h : K
  B : K
  k : K
  j : K
  P : R → K
  Δ : R → K
  ker : R → R → K
  α : R → K
  L : K
  G : R → K
  U : R → K

namespace Model
variable (d : Model R K)

def full (f : R → K) := E d.M d.m f+E d.T d.m f
def avg := d.full d.s
def b := d.B-d.h
def c := d.b/d.k
def x (i : R) := d.s i-d.h
def e := E d.T d.m (fun i => d.h-d.s i)
def v := E d.M d.m d.x
def π (i : R) := d.m i*d.x i/d.v
def y (i : R) := d.b/d.x i-1
def r (i : R) := d.α i*d.α i*d.x i/(d.c*d.Δ i)
def F (i t : R) := (2-2*d.α i)+d.r i*d.ker i t
def count := E d.M d.m (fun i => d.Δ i/d.P i)
def fee := E d.M d.m (fun i => d.x i*d.r i)
def pair := E d.M d.π (fun i => E d.M d.π (d.F i))
end Model

structure Law (d : Model R K) : Prop where
  retained : ∀ i ∈ d.M, 0 ≤ d.m i ∧ d.h < d.s i
  removed : ∀ i ∈ d.T, 0 ≤ d.m i ∧ d.s i ≤ d.h
  norm : mass d.M d.m+mass d.T d.m = 1
  base : d.h < d.B
  columns : 0 < d.k

variable {d : Model R K}

theorem shift (a : Law d) :
    d.avg-d.h = d.v-d.e ∧ 0 ≤ d.e ∧ 0 < d.b ∧ 0 < d.c ∧ d.c*d.k = d.b := by
  have b : 0 < d.b := by unfold Model.b; have := a.base; grind
  have k := a.columns
  have e : 0 ≤ d.e := nonneg (rs:=d.T) (p:=d.m) (f:=fun i => d.h-d.s i)
    (fun i hi => (a.removed i hi).1) (fun i hi => by have := a.removed i hi; grind)
  refine ⟨?_,e,b,divpos b k,Field.div_mul_cancel (by grind)⟩
  have x : d.x = fun i => -d.h+1*d.s i := by funext i; unfold Model.x; grind
  have low : (fun i => d.h-d.s i) = fun i => d.h+(-1)*d.s i := by funext i; grind
  have := congrArg (fun t => d.h*t) a.norm
  unfold Model.v Model.e Model.avg Model.full
  rw [x,low,one,one]
  grind

theorem bad_mean (a : Law d) (bad : d.B ≤ d.avg) : 0 < d.v ∧ d.b+d.e ≤ d.v := by
  have := shift a
  unfold Model.b at *
  grind

theorem change (pv : 0 < d.v) (f : R → K) :
    d.v*E d.M d.π f = E d.M d.m (fun i => d.x i*f i) := by
  have aux (rs : List R) : d.v*E rs d.π f = E rs d.m (fun i => d.x i*f i) := by
    induction rs with
    | nil => simp [E]; grind
    | cons i rs ih =>
      have w : d.π i*d.v = d.m i*d.x i := Field.div_mul_cancel (by grind)
      have := congrArg (fun t => t*f i) w
      simp only [E,List.map_cons,List.sum_cons] at ih ⊢
      grind
  exact aux d.M

theorem tilted (a : Law d) (pv : 0 < d.v) :
    (∀ i ∈ d.M, 0 ≤ d.π i) ∧ mass d.M d.π = 1 := by
  constructor
  · intro i hi
    have := a.retained i hi
    have n := OrderedRing.mul_nonneg (a.retained i hi).1 (show 0 ≤ d.x i by unfold Model.x; grind)
    have w : d.π i*d.v = d.m i*d.x i := Field.div_mul_cancel (by grind)
    apply le_cancel pv
    grind
  · apply cancel pv
    have h := change pv (fun _ => 1)
    simp only [Semiring.mul_one] at h
    unfold mass
    rw [h,Semiring.mul_one]
    rfl

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem agree {rs : List R} {p f g : R → K} (eq : ∀ i ∈ rs, f i = g i) :
    E rs p f = E rs p g := by
  induction rs with
  | nil => rfl
  | cons i rs ih =>
    have h₁ := eq i (by simp)
    have h₂ := ih (fun j hj => eq j (by simp [hj]))
    simp only [E,List.map_cons,List.sum_cons] at h₂ ⊢
    rw [h₁,h₂]

theorem x_pos (a : Law d) {i : R} (hi : i ∈ d.M) : 0 < d.x i := by
  unfold Model.x
  have := a.retained i hi
  grind

/-- The expected drift is nonpositive when the full mean reaches B. -/
theorem correction (a : Law d) (bad : d.B ≤ d.avg) :
    d.v*E d.M d.π d.y = d.b*mass d.M d.m-d.v ∧ E d.M d.π d.y ≤ 0 := by
  obtain ⟨pv,ge⟩ := bad_mean a bad
  have h := change pv d.y
  have eq : E d.M d.m (fun i => d.x i*d.y i) = E d.M d.m (fun i => d.b+(-1)*d.x i) := by
    apply agree
    intro i hi
    have := (show d.b/d.x i*d.x i=d.b from Field.div_mul_cancel (by have := x_pos a hi; grind))
    unfold Model.y
    grind
  rw [eq,one] at h
  have hv : E d.M d.m d.x = d.v := rfl
  have hb := shift a
  have hm : 0 ≤ mass d.T d.m := nonneg (rs:=d.T) (f:=fun _ => 1) (p:=d.m)
    (fun i hi => (a.removed i hi).1) (by intros; grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ d.b by grind) hm
  have := congrArg (fun t => d.b*t) a.norm
  exact ⟨by grind,le_cancel pv (by grind)⟩

#print axioms shift
#print axioms bad_mean
#print axioms change
#print axioms tilted
#print axioms correction
end UniformShift
