import Columns
open Lean.Grind
namespace UniformShift
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}
variable {d : Model R K}

def Y (d : Model R K) (i : R) := d.x i*d.x i/(d.c*d.Δ i)

/-- The modified comparison of the signed-low note. Here z is 1−w.
On ordinary rows we assume the original pair test. On the other rows
we assume only the range and kernel estimates prior to that test. -/
structure Guard (d : Model R K) (z : R → K) : Prop where
  scale : 0 < d.L
  slack : ∀ t ∈ d.M, 0 ≤ z t ∧ 14*z t ≤ 100*d.G t ∧ 0 ≤ d.U t
  cases : ∀ i ∈ d.M,
    (d.α i=1 ∧ 10*Y d i ≤ 9 ∧
      ∀ t ∈ d.M, 0 ≤ d.L*(1-d.F i t)+d.G t*d.y i+d.U t-d.U i) ∨
    (25*d.α i=17 ∧ 10*Y d i ≤ 19 ∧ 5*d.x i ≤ d.b ∧ d.U i=0 ∧
      ∃ price : K, 0 ≤ price ∧ 100*d.L*price ≤ 6*d.b ∧
      ∀ t ∈ d.M, 40*d.ker i t ≤ 40*z t*price+d.x i)

variable {z : R → K} {i t : R}

theorem point_fee (a : Law d) (n : Count d) (g : Guard d z) (hi : i ∈ d.M) :
    10*d.x i*d.r i ≤ 9 := by
  have pd := OrderedRing.mul_pos (shift a).2.2.2.1 (n.positive i hi).1
  have r : d.r i*(d.c*d.Δ i)=d.α i*d.α i*d.x i := Field.div_mul_cancel (by grind)
  have y : Y d i*(d.c*d.Δ i)=d.x i*d.x i := Field.div_mul_cancel (by grind)
  have e : d.x i*d.r i=d.α i*d.α i*Y d i := by
    apply cancel pd
    have := congrArg (fun t => d.x i*t) r
    have := congrArg (fun t => d.α i*d.α i*t) y
    grind
  have e' : 10*d.x i*d.r i=10*(d.α i*d.α i*Y d i) := by grind
  rw [e']
  rcases g.cases i hi with ⟨eq,h,_⟩ | ⟨eq,h,_⟩
  · rw [eq]; grind
  · have := congrArg (fun y => y*y*Y d i) eq
    grind

/-- Scalar step of the α=.68 comparison after multiplication by x.
The rational estimates are written with cleared denominators. -/
theorem modified_scalar {x b l u v z g price r ker : K}
    (px : 0 < x) (pl : 0 < l) (pb : 5*x ≤ b) (nz : 0 ≤ z)
    (gg : 14*z ≤ 100*g) (nu : 0 ≤ u) (zero : v=0)
    (pp : 0 ≤ price) (cap : 100*l*price ≤ 6*b)
    (pr : 0 ≤ r) (fee : 10*x*r ≤ 9) (kernel : 40*ker ≤ 40*z*price+x) :
    0 < l*(9*x-25*x*r*ker)+25*g*(b-x)+25*(u-v)*x := by
  have nx : 0 ≤ x := by grind
  have nl : 0 ≤ l := by grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left kernel (OrderedRing.mul_nonneg nx pr)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left fee
    (show 0 ≤ 40*z*price+x by have := OrderedRing.mul_nonneg nz pp; grind)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left cap nz
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left
    (show 400*x*r*ker ≤ 360*z*price+9*x by grind) nl
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_left gg (show 0 ≤ b-x by grind)
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_left pb nz
  have := OrderedRing.mul_nonneg nu nx
  have := OrderedRing.mul_nonneg nz nx
  have := OrderedRing.mul_pos pl px
  have gbound : 112*z*b ≤ 1000*g*(b-x) := by grind
  have kbound : 1000*l*x*r*ker ≤ 54*z*b+23*l*x := by grind
  rw [zero]
  grind

theorem guarded (a : Law d) (n : Count d) (g : Guard d z) : WeakDirected d := by
  refine ⟨g.scale,fun j hj => by have := g.slack j hj; grind,?_⟩
  intro i hi t ht
  rcases g.cases i hi with ⟨_,_,test⟩ | ⟨eq,_,range,zero,price,pp,cap,ker⟩
  · exact test t ht
  obtain ⟨nz,gg,nu⟩ := g.slack t ht
  have px := x_pos a hi
  have cmp := modified_scalar px g.scale range nz gg nu zero pp cap
    (square_identity a n hi).2.1 (point_fee a n g hi) (ker t ht)
  have byx : d.b/d.x i*d.x i=d.b := Field.div_mul_cancel (by grind)
  have yh : d.x i*d.y i=d.b-d.x i := by unfold Model.y; grind
  have := congrArg (fun y => d.G t*y) yh
  have := congrArg (fun y => d.L*d.x i*y) eq
  apply le_cancel px
  unfold Model.F
  grind

/-- Both signed cases using the original comparison on ordinary rows
and the .68 tangent on the remaining rows. -/
theorem guarded_low (a : Law d) (n : Count d) {W : R → K → K} (w : Prices d W)
    (g : Guard d z)
    (paid : (d.j ≤ 0 ∧ 0 < d.e) ∨ (d.j = 1 ∧ 10*d.c < d.e)) : d.avg < d.B :=
  signed_low a n w (guarded a n g) (fun _ hi => point_fee a n g hi) paid

#print axioms point_fee
#print axioms modified_scalar
#print axioms guarded
#print axioms guarded_low
end UniformShift
