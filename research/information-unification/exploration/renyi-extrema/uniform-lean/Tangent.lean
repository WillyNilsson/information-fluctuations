import Directed
open Lean.Grind
namespace UniformShift
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}
variable {d : Model R K}

structure Count (d : Model R K) : Prop where
  positive : ∀ i ∈ d.M, 0 < d.Δ i ∧ 0 < d.P i
  bound : d.count ≤ d.k+d.j

def PriceBound (d : Model R K) : Prop :=
  ∀ i ∈ d.M, d.P i ≤ E d.M d.π (d.ker i)+d.e

def Budget (d : Model R K) : Prop := d.e*d.fee+d.j*d.c ≤ d.e

/-- This quantity is the column count charged for a unit of mass,
scaled by c. It is the denominator of the square remainder. -/
def A (d : Model R K) (i : R) := d.c*(d.Δ i/d.P i)

variable {i : R}

/-- The exact identity holds for any αᵢ, including negative values. -/
theorem square_identity (a : Law d) (n : Count d) (hi : i ∈ d.M) :
    0 < A d i ∧ 0 ≤ d.r i ∧
    A d i*(A d i-2*d.α i*d.x i+d.x i*d.r i*d.P i) =
      (A d i-d.α i*d.x i)*(A d i-d.α i*d.x i) := by
  obtain ⟨pg,pp⟩ := n.positive i hi
  have pc := (shift a).2.2.2.1
  have px := x_pos a hi
  have pd := OrderedRing.mul_pos pc pg
  have r : d.r i*(d.c*d.Δ i)=d.α i*d.α i*d.x i := Field.div_mul_cancel (by grind)
  have nn := OrderedRing.mul_nonneg (sq (d.α i)) (show 0 ≤ d.x i by grind)
  refine ⟨OrderedRing.mul_pos pc (divpos pg pp),le_cancel pd (by grind),?_⟩
  have p : d.Δ i/d.P i*d.P i=d.Δ i := Field.div_mul_cancel (by grind)
  have := congrArg (fun y => d.c*d.x i*d.r i*y) p
  have := congrArg (fun y => d.x i*y) r
  unfold A
  grind

/-- A rowwise tangent inequality with the actual price P. -/
theorem tangent (a : Law d) (n : Count d) (hi : i ∈ d.M) :
    2*d.α i*d.x i ≤ A d i+d.x i*d.r i*d.P i := by
  obtain ⟨pa,_,eq⟩ := square_identity a n hi
  have := sq (A d i-d.α i*d.x i)
  apply le_cancel pa
  grind

/-- Replace P with its price bound. The constant 2−2αᵢ in F makes
the left side 2xᵢ independent of the chosen tangent. -/
theorem per_row (a : Law d) (pv : 0 < d.v) (n : Count d) (p : PriceBound d) (hi : i ∈ d.M) :
    2*d.x i ≤ A d i + d.x i*E d.M d.π (d.F i) + d.e*(d.x i*d.r i) := by
  have h := tangent a n hi
  have px := x_pos a hi
  have nr := (square_identity a n hi).2.1
  have := OrderedRing.mul_le_mul_of_nonneg_left (p i hi)
    (OrderedRing.mul_nonneg (show 0 ≤ d.x i by grind) nr)
  have f : E d.M d.π (d.F i) = (2-2*d.α i)+d.r i*E d.M d.π (d.ker i) := by
    unfold Model.F
    rw [one,(tilted a pv).2]
    grind
  have := congrArg (fun y => d.x i*y) f
  grind

/-- Sum the tangent inequality under the original weights, then switch
to the tilted weights only in the kernel term. -/
theorem sum_tangent (a : Law d) (pv : 0 < d.v) (n : Count d) (p : PriceBound d) :
    2*d.v ≤ d.b+d.j*d.c+d.v*d.pair+d.e*d.fee := by
  let f := fun i => E d.M d.π (d.F i)
  have aux (rs : List R) (sub : ∀ i ∈ rs, i ∈ d.M) :
      2*E rs d.m d.x ≤ d.c*E rs d.m (fun i => d.Δ i/d.P i) +
        E rs d.m (fun i => d.x i*f i) + d.e*E rs d.m (fun i => d.x i*d.r i) := by
    induction rs with
    | nil => simp [E]; grind
    | cons i rs ih =>
      have h := ih (fun j hj => sub j (by simp [hj]))
      have hi := sub i (by simp)
      have c := OrderedRing.mul_le_mul_of_nonneg_left (per_row a pv n p hi) (a.retained i hi).1
      unfold A at c
      simp only [E,List.map_cons,List.sum_cons,f] at h c ⊢
      grind
  have cmp : 2*d.v ≤ d.c*d.count + E d.M d.m (fun i => d.x i*f i) + d.e*d.fee :=
    aux d.M (fun _ hi => hi)
  have ch : d.v*d.pair = E d.M d.m (fun i => d.x i*f i) := change pv f
  have hb := shift a
  have := OrderedRing.mul_le_mul_of_nonneg_left n.bound (show 0 ≤ d.c by grind)
  grind

/-- The gap from the threshold, plus the gap in the averaged test, must
be paid by the net budget overrun. -/
theorem necessary (a : Law d) (bad : d.B ≤ d.avg) (n : Count d) (p : PriceBound d) :
    d.avg-d.B+d.v*(1-d.pair) ≤ d.e*d.fee+d.j*d.c-d.e := by
  have h := sum_tangent a (bad_mean a bad).1 n p
  have := (shift a).1
  unfold Model.b at h
  grind

/-- No upper bound on the fee alone is required. -/
theorem comparison (a : Law d) (n : Count d) (p : PriceBound d)
    (test : Directed d) (cost : Budget d) : d.avg < d.B := by
  apply Classical.byContradiction
  intro hn
  have bad : d.B ≤ d.avg := by grind
  have := necessary a bad n p
  have lt := pair_lt a bad test
  have := OrderedRing.mul_pos (bad_mean a bad).1 (show 0 < 1-d.pair by grind)
  unfold Budget at cost
  grind

/-- A sufficient way to pay for extra columns via the removed rows. -/
theorem covered (a : Law d) {η : K} (fee : d.fee ≤ η)
    (paid : d.j*d.c ≤ (1-η)*d.e) : Budget d := by
  have := OrderedRing.mul_le_mul_of_nonneg_left fee (shift a).2.1
  unfold Budget
  grind

theorem with_fee_cap (a : Law d) (n : Count d) (p : PriceBound d)
    (test : Directed d) {η : K} (fee : d.fee ≤ η)
    (paid : d.j*d.c ≤ (1-η)*d.e) : d.avg < d.B :=
  comparison a n p test (covered a fee paid)

/-- For zero removed deficit and zero extra columns even very large
values of the fee are harmless. -/
theorem no_fee_needed (a : Law d) (n : Count d) (p : PriceBound d)
    (test : Directed d) (he : d.e = 0) (hj : d.j = 0) : d.avg < d.B := by
  apply comparison a n p test
  unfold Budget
  rw [he,hj]
  grind

#print axioms square_identity
#print axioms tangent
#print axioms per_row
#print axioms sum_tangent
#print axioms necessary
#print axioms comparison
#print axioms covered
#print axioms with_fee_cap
#print axioms no_fee_needed
end UniformShift
