import Finite
open Lean.Grind
namespace UniformShift.Compressed
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

/-- Retained rows M, all-low row 0 and least-price high a.
A i and A0 stand for 1+z_i/r and 1+z_*/r, respectively. -/
structure Data (I K : Type) where
  M : List I
  p : I → K
  p0 : K
  pa : K
  h : K
  xa : K
  x : I → K
  A : I → K
  A0 : K
  T : I → K
  T0 : K
  b : K
  R : K

namespace Data
variable (d : Data I K)
def C (i : I) := d.R*d.A i+d.T i
def X (i : I) := d.x i+d.C i
def B := d.b+d.R
def gain := E d.M d.p d.x+d.pa*d.xa-d.p0*d.h
def v := E d.M d.p d.X
def π (i : I) := d.p i*d.X i/d.v
def k := mass d.M (fun _ => (1 : K))
end Data

structure Balanced (d : Data I K) : Prop where
  masses : 0 ≤ d.pa ∧ 0 ≤ d.p0 ∧ mass d.M d.p+d.pa+d.p0=1
  base : 0 < d.b ∧ 0 < d.R ∧ 0 < d.A0
  shift : d.A0*d.R=d.h-d.T0
  balance : E d.M d.p d.A=1-d.p0*d.A0
  stationarity : d.pa*d.xa=d.p0*d.T0+E d.M d.p d.T
  row : ∀ i ∈ d.M, 0 ≤ d.p i ∧ 0 < d.x i ∧ 0 ≤ d.C i ∧ d.A0*d.T i ≤ d.A i*d.T0

variable {d : Data I K}

theorem compressed_gain (a : Balanced d) : d.v=d.gain+d.R := by
  have aux (M : List I) :
      E M d.p d.X=E M d.p d.x+d.R*E M d.p d.A+E M d.p d.T := by
    induction M with
    | nil => simp [E]; grind
    | cons i M ih =>
      simp only [E,List.map_cons,List.sum_cons,Data.X,Data.C] at ih ⊢
      grind
  unfold Data.v Data.gain
  rw [aux,a.balance,a.stationarity]
  have := congrArg (fun y => d.p0*y) a.shift
  grind

theorem reached (a : Balanced d) (bad : d.b ≤ d.gain) : 0 < d.v ∧ d.B ≤ d.v ∧ 0 < d.B := by
  have := compressed_gain a
  have := a.base
  unfold Data.B
  grind

theorem change (pv : 0 < d.v) (f : I → K) :
    d.v*E d.M d.π f=E d.M d.p (fun i => d.X i*f i) := by
  have aux (M : List I) :
      d.v*E M d.π f=E M d.p (fun i => d.X i*f i) := by
    induction M with
    | nil => simp [E]; grind
    | cons i M ih =>
      have w : d.π i*d.v=d.p i*d.X i := Field.div_mul_cancel (by grind)
      have := congrArg (fun t => t*f i) w
      simp only [E,List.map_cons,List.sum_cons] at ih ⊢
      grind
  exact aux d.M

theorem tilt (a : Balanced d) (pv : 0 < d.v) :
    (∀ i ∈ d.M, 0 ≤ d.π i) ∧ mass d.M d.π=1 := by
  constructor
  · intro i hi
    obtain ⟨hp,hx,hC,_⟩ := a.row i hi
    have := OrderedRing.mul_nonneg hp (show 0 ≤ d.X i by unfold Data.X; grind)
    have w : d.π i*d.v=d.p i*d.X i := Field.div_mul_cancel (by grind)
    apply le_cancel pv
    grind
  · have h := change pv (fun _ => 1)
    simp only [Semiring.mul_one] at h
    apply cancel pv
    unfold mass
    rw [h,Semiring.mul_one]
    rfl

/-- Per-column secants, with the three cases for J treated identically.
J on the retained rows is written as J₂−xD and similarly on 0,a. -/
structure Column (I K : Type) where
  J : K
  D0 : K
  Da : K
  D : I → K
  L : K

namespace Column
variable (q : Column I K) (d : Data I K)
def law := d.p0*(q.J+d.h*q.D0)+d.pa*(q.J-d.xa*q.Da)+
  E d.M d.p (fun t => q.J-d.x t*q.D t)
def ker (t : I) := q.J+d.R*q.L+(-d.B)*q.D t
def charge (t : I) := d.x t*q.D t+d.T t*q.Da+d.R*d.A t*q.L
end Column

structure Secants (d : Data I K) (q : Column I K) : Prop where
  lower : q.Da ≤ q.D0
  secants : ∀ t ∈ d.M, 0 ≤ q.D t ∧ q.D t ≤ q.D0
  adjusted : (d.h-d.T0)*q.L=d.h*q.D0-d.T0*q.Da

variable {q : Column I K}

/-- The exact remainder is a nonnegative combination of two secant
differences. This argument needs no order between Da and D t. -/
theorem charge (a : Balanced d) (s : Secants d q) {t : I} (ht : t ∈ d.M) :
    d.X t*q.D t ≤ q.charge d t := by
  obtain ⟨_,_,pC,rat⟩ := a.row t ht
  have p := a.base.2.2
  have up : d.A0*d.C t ≤ d.h*d.A t := by
    have := congrArg (fun y => y*d.A t) a.shift
    unfold Data.C
    grind
  have first := OrderedRing.mul_nonneg (show 0 ≤ d.h*d.A t-d.A0*d.C t by grind)
    (show 0 ≤ q.D0-q.Da by have := s.lower; grind)
  have last := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show 0 ≤ d.A0 by grind) pC)
    (show 0 ≤ q.D0-q.D t by have := s.secants t ht; grind)
  have := congrArg (fun y => y*d.A t*q.L) a.shift
  have := congrArg (fun y => y*d.A t*q.Da) a.shift
  have := congrArg (fun y => y*d.A t) s.adjusted
  apply le_cancel p
  unfold Column.charge Data.X
  unfold Data.C at first last ⊢
  grind

theorem price_identity (a : Balanced d) (s : Secants d q) :
    q.law d + E d.M d.p (q.charge d)=q.J+d.R*q.L := by
  have aux (M : List I) :
      E M d.p (fun t => q.J-d.x t*q.D t)+E M d.p (q.charge d)=
        q.J*mass M d.p+q.Da*E M d.p d.T+d.R*q.L*E M d.p d.A := by
    induction M with
    | nil => simp [E,mass]; grind
    | cons t M ih =>
      simp only [mass,E,List.map_cons,List.sum_cons,Column.charge] at ih ⊢
      grind
  have := aux d.M
  have := congrArg (fun y => q.J*y) a.masses.2.2
  have := congrArg (fun y => y*q.Da) a.stationarity
  have := congrArg (fun y => y*d.R*q.L) a.balance
  have := congrArg (fun y => d.p0*y*q.L) a.shift
  have := congrArg (fun y => d.p0*y) s.adjusted
  unfold Column.law
  grind

/-- The expected partner price may be bounded using the tilted
distribution, including for negative individual kernel values. -/
theorem price_bound (a : Balanced d) (bad : d.b ≤ d.gain) (s : Secants d q) :
    q.law d ≤ E d.M d.π (q.ker d) := by
  obtain ⟨pv,ge,_⟩ := reached a bad
  obtain ⟨wt,norm⟩ := tilt a pv
  have cmp : E d.M d.p (fun t => d.X t*q.D t) ≤ E d.M d.p (q.charge d) :=
    mean_le (fun t ht => (a.row t ht).1) (fun _ ht => charge a s ht)
  rw [← change pv q.D] at cmp
  have := price_identity a s
  have := OrderedRing.mul_le_mul_of_nonneg_right ge
    (nonneg (f:=q.D) wt (fun t ht => (s.secants t ht).1))
  unfold Column.ker
  rw [one,norm]
  grind

theorem drift (a : Balanced d) (bad : d.b ≤ d.gain) {P : I → K}
    (cap : ∀ i ∈ d.M, d.X i*P i ≤ d.B) : E d.M d.π P ≤ 1 := by
  obtain ⟨pv,ge,pb⟩ := reached a bad
  have cmp : E d.M d.p (fun i => d.X i*P i) ≤ E d.M d.p (fun _ => d.B) :=
    mean_le (fun i hi => (a.row i hi).1) cap
  rw [← change pv P,constant] at cmp
  have := OrderedRing.mul_le_mul_of_nonneg_left (show mass d.M d.p ≤ 1 by
    have := a.masses; grind) (show 0 ≤ d.B by grind)
  apply le_cancel pv
  grind

/-- The common cap from the two endpoints of the R range. -/
theorem cap_from_endpoints {x C b R r z P : K} (nr : 0 ≤ R) (up : R ≤ r)
    (pos : 0 < r) (cap : C ≤ R+z) (nn : 0 ≤ P)
    (lo : (x+z)*P ≤ b) (hi : (x+r+z)*P ≤ b+r) :
    (x+C)*P ≤ b+R := by
  have := OrderedRing.mul_le_mul_of_nonneg_right cap nn
  have := OrderedRing.mul_le_mul_of_nonneg_left lo (show 0 ≤ r-R by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left hi nr
  have br : (x+R+z)*P ≤ b+R := le_cancel pos (by grind)
  grind

#print axioms compressed_gain
#print axioms reached
#print axioms change
#print axioms tilt
#print axioms charge
#print axioms price_identity
#print axioms price_bound
#print axioms drift
#print axioms cap_from_endpoints
end UniformShift.Compressed

