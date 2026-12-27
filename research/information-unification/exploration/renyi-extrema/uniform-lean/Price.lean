import Tangent
open Lean.Grind
namespace UniformShift
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}
variable {d : Model R K}

def dropAt (d : Model R K) (W : R → K → K) (i t : R) := W i d.h-W i (d.s t)
def riseAt (d : Model R K) (W : R → K → K) (i t : R) := W i (d.s t)-W i d.h

/-- Only the comparisons with Wᵢ(h) will be used. -/
structure Prices (d : Model R K) (W : R → K → K) : Prop where
  full : ∀ i ∈ d.M, d.P i = d.full (fun t => W i (d.s t))
  kernel : ∀ i ∈ d.M, ∀ t ∈ d.M, d.ker i t = W i d.h-d.b/d.x t*dropAt d W i t
  retained : ∀ i ∈ d.M, ∀ t ∈ d.M, W i (d.s t) ≤ W i d.h
  removed : ∀ i ∈ d.M, ∀ t ∈ d.T, W i (d.s t)-W i d.h ≤ d.h-d.s t

/-- A nonincreasing 1-Lipschitz price on all scalar arguments supplies
both one-sided inequalities for each retained column. -/
def PriceLaw (d : Model R K) (W : R → K → K) : Prop :=
  ∀ i ∈ d.M, ∀ u v : K, u ≤ v → 0 ≤ W i u-W i v ∧ W i u-W i v ≤ v-u

variable {W : R → K → K} {i : R}

theorem from_lipschitz (a : Law d) (lip : PriceLaw d W)
    (full : ∀ i ∈ d.M, d.P i = d.full (fun t => W i (d.s t)))
    (ker : ∀ i ∈ d.M, ∀ t ∈ d.M, d.ker i t = W i d.h-d.b/d.x t*dropAt d W i t) :
    Prices d W := by
  refine ⟨full,ker,?_,?_⟩
  · intro j hj t ht
    have := (lip j hj d.h (d.s t) (by have := a.retained t ht; grind)).1
    grind
  · intro j hj t ht
    exact (lip j hj (d.s t) d.h (a.removed t ht).2).2

/-- Expand P about Wᵢ(h), separately for both parts of the law. -/
theorem full_identity (a : Law d) (w : Prices d W) (hi : i ∈ d.M) :
    d.P i = W i d.h-E d.M d.m (dropAt d W i)+E d.T d.m (riseAt d W i) := by
  have em : dropAt d W i = fun t => W i d.h+(-1)*W i (d.s t) := by
    funext t; unfold dropAt; grind
  have et : riseAt d W i = fun t => -W i d.h+1*W i (d.s t) := by
    funext t; unfold riseAt; grind
  have := congrArg (fun z => W i d.h*z) a.norm
  rw [w.full i hi,em,et,one,one]
  unfold Model.full
  grind

/-- Exact tilted-kernel identity. -/
theorem kernel_identity (a : Law d) (pv : 0 < d.v) (w : Prices d W) (hi : i ∈ d.M) :
    d.v*E d.M d.π (d.ker i) = d.v*W i d.h-d.b*E d.M d.m (dropAt d W i) := by
  have eq : E d.M d.m (fun t => d.x t*d.ker i t) =
      E d.M d.m (fun t => 0+W i d.h*d.x t+(-d.b)*dropAt d W i t) := by
    apply agree
    intro t ht
    have := x_pos a ht
    have hb : d.b/d.x t*d.x t = d.b := Field.div_mul_cancel (by grind)
    have := congrArg (fun y => y*dropAt d W i t) hb
    rw [w.kernel i hi t ht]
    grind
  have v : E d.M d.m d.x = d.v := rfl
  rw [change pv,eq,affine,v]
  grind

/-- The gap to the price majorant is exactly a retained drop term and
a removed Lipschitz slack term. Neither term requires W to be positive. -/
theorem price_gap (a : Law d) (pv : 0 < d.v) (w : Prices d W) (hi : i ∈ d.M) :
    d.v*(E d.M d.π (d.ker i)+d.e-d.P i) =
      (d.v-d.b)*E d.M d.m (dropAt d W i)+d.v*(d.e-E d.T d.m (riseAt d W i)) := by
  have := kernel_identity a pv w hi
  rw [full_identity a w hi]
  grind

theorem price_bound (a : Law d) (bad : d.B ≤ d.avg) (w : Prices d W) : PriceBound d := by
  intro i hi
  obtain ⟨pv,ge⟩ := bad_mean a bad
  have drop : 0 ≤ E d.M d.m (dropAt d W i) := by
    apply nonneg (fun t ht => (a.retained t ht).1)
    intro t ht
    have := w.retained i hi t ht
    unfold dropAt
    grind
  have rise : E d.T d.m (riseAt d W i) ≤ d.e :=
    mean_le (rs:=d.T) (p:=d.m) (g:=fun t => d.h-d.s t)
      (fun t ht => (a.removed t ht).1) (w.removed i hi)
  have := OrderedRing.mul_nonneg (show 0 ≤ d.v-d.b by have := shift a; grind) drop
  have := OrderedRing.mul_le_mul_of_nonneg_left rise (show 0 ≤ d.v by grind)
  have := price_gap a pv w hi
  apply le_cancel pv
  grind

/-- End-to-end statement using only the W comparisons at the shift. -/
theorem shifted (a : Law d) (n : Count d) (w : Prices d W)
    (test : Directed d) (cost : Budget d) : d.avg < d.B := by
  apply Classical.byContradiction
  intro hn
  have p := price_bound a (by grind) w
  exact hn (comparison a n p test cost)

/-- Explicit version for a globally nonincreasing 1-Lipschitz W. -/
theorem lipschitz_comparison (a : Law d) (n : Count d) (lip : PriceLaw d W)
    (full : ∀ i ∈ d.M, d.P i = d.full (fun t => W i (d.s t)))
    (ker : ∀ i ∈ d.M, ∀ t ∈ d.M, d.ker i t = W i d.h-d.b/d.x t*dropAt d W i t)
    (test : Directed d) (cost : Budget d) : d.avg < d.B :=
  shifted a n (from_lipschitz a lip full ker) test cost

/-- Relaxation case with zero deficit. Positive mass at exactly h
is harmless. There is no assumption bounding the size of the fee. -/
theorem relaxation (a : Law d) (n : Count d) (w : Prices d W)
    (test : Directed d) (he : d.e = 0) (hj : d.j = 0) : d.avg < d.B := by
  apply shifted a n w test
  unfold Budget
  rw [he,hj]
  grind

/-- One extra column, covered by the unused fraction of the deficit. -/
theorem extra_column (a : Law d) (n : Count d) (w : Prices d W)
    (test : Directed d) (hj : d.j = 1) {η : K} (fee : d.fee ≤ η)
    (paid : d.c ≤ (1-η)*d.e) : d.avg < d.B :=
  shifted a n w test (covered a fee (by rw [hj]; grind))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- The ordinary tangent at xᵢ is the specialization αᵢ=1. -/
theorem unit_tangent (u : ∀ i ∈ d.M, d.α i = 1) :
    (∀ i ∈ d.M, ∀ t, d.F i t = d.x i/(d.c*d.Δ i)*d.ker i t) ∧
    d.fee = E d.M d.m (fun i => d.x i*(d.x i/(d.c*d.Δ i))) := by
  constructor
  · intro j hj t
    unfold Model.F Model.r
    rw [u j hj]
    grind
  · apply agree
    intro j hj
    unfold Model.r
    rw [u j hj]
    grind

#print axioms from_lipschitz
#print axioms full_identity
#print axioms kernel_identity
#print axioms price_gap
#print axioms price_bound
#print axioms shifted
#print axioms lipschitz_comparison
#print axioms relaxation
#print axioms extra_column
#print axioms unit_tangent
end UniformShift
