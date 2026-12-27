import Price
open Lean.Grind
namespace UniformShift
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}
variable {d : Model R K}

structure WeakDirected (d : Model R K) : Prop where
  scale : 0 < d.L
  drift : ∀ i ∈ d.M, 0 ≤ d.G i
  pair : ∀ i ∈ d.M, ∀ t ∈ d.M,
    0 ≤ d.L*(1-d.F i t)+d.G t*d.y i+d.U t-d.U i

/-- Average the directed inequality in the second coordinate. -/
theorem first_weak (a : Law d) (pv : 0 < d.v) (b : WeakDirected d) {i : R} (hi : i ∈ d.M) :
    d.L*E d.M d.π (d.F i)+d.U i ≤ d.L+E d.M d.π d.U+E d.M d.π d.G*d.y i := by
  obtain ⟨wt,norm⟩ := tilted a pv
  have cmp : E d.M d.π (fun t => d.U i+d.L*d.F i t) ≤
      E d.M d.π (fun t => d.L+1*d.U t+d.y i*d.G t) := by
    apply mean_le wt
    intro t ht
    have := b.pair i hi t ht
    grind
  rw [one,affine,norm] at cmp
  grind

/-- Average in the first coordinate as well. The unrestricted potential
U cancels exactly, leaving a nonpositive product of the two means. -/
theorem pair_le (a : Law d) (bad : d.B ≤ d.avg) (b : WeakDirected d) : d.pair ≤ 1 := by
  have pv := (bad_mean a bad).1
  obtain ⟨wt,norm⟩ := tilted a pv
  have cmp : E d.M d.π (fun i => 0+d.L*E d.M d.π (d.F i)+1*d.U i) ≤
      E d.M d.π (fun i => (d.L+E d.M d.π d.U)+E d.M d.π d.G*d.y i) := by
    apply mean_le wt
    intro i hi
    have := first_weak a pv b hi
    grind
  rw [affine,one,norm] at cmp
  have := OrderedRing.mul_le_mul_of_nonneg_left (correction a bad).2 (nonneg wt b.drift)
  have := b.scale
  unfold Model.pair
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos b.scale
    (show 0 < E d.M d.π (fun i => E d.M d.π (d.F i))-1 by grind)
  grind

/-- An upper bound on the fee follows from a pointwise test. -/
theorem fee_bound (a : Law d) {η : K} (nn : 0 ≤ η)
    (test : ∀ i ∈ d.M, d.x i*d.r i ≤ η) : d.fee ≤ η := by
  have cmp : d.fee ≤ E d.M d.m (fun _ => η) :=
    mean_le (rs:=d.M) (p:=d.m) (f:=fun i => d.x i*d.r i)
      (fun i hi => (a.retained i hi).1) test
  rw [constant] at cmp
  have hm : 0 ≤ mass d.T d.m := nonneg (rs:=d.T) (f:=fun _ => 1) (p:=d.m)
    (fun i hi => (a.removed i hi).1) (by intros; grind)
  have := OrderedRing.mul_nonneg nn hm
  have := congrArg (fun t => η*t) a.norm
  grind

/-- With the weak directed test, a putative counterexample must cover
its excess by the net budget overrun. -/
theorem weak_gap (a : Law d) (bad : d.B ≤ d.avg) (n : Count d)
    {W : R → K → K} (w : Prices d W) (test : WeakDirected d) :
    d.avg-d.B ≤ d.e*d.fee+d.j*d.c-d.e := by
  have := necessary a bad n (price_bound a bad w)
  have pv := (bad_mean a bad).1
  have := OrderedRing.mul_le_mul_of_nonneg_left (pair_le a bad test)
    (show 0 ≤ d.v by grind)
  grind

theorem weak_comparison (a : Law d) (n : Count d) {W : R → K → K} (w : Prices d W)
    (test : WeakDirected d) (cost : Budget d) : d.avg ≤ d.B := by
  apply Classical.byContradiction
  intro hn
  have := weak_gap a (by grind) n w test
  unfold Budget at cost
  grind

theorem strict_budget (a : Law d) (n : Count d) {W : R → K → K} (w : Prices d W)
    (test : WeakDirected d) (cost : d.e*d.fee+d.j*d.c < d.e) : d.avg < d.B := by
  apply Classical.byContradiction
  intro hn
  have := weak_gap a (by grind) n w test
  grind

/-- The two all-low cases. The fee estimate is given pointwise.
For j≤0, any positive deficit suffices. For j=1, require 10c<e. -/
theorem signed_low (a : Law d) (n : Count d) {W : R → K → K} (w : Prices d W)
    (test : WeakDirected d) (fee : ∀ i ∈ d.M, 10*d.x i*d.r i ≤ 9)
    (paid : (d.j ≤ 0 ∧ 0 < d.e) ∨ (d.j = 1 ∧ 10*d.c < d.e)) : d.avg < d.B := by
  let η : K := 9/10
  have h : η*10 = 9 := Field.div_mul_cancel (by grind)
  have f : d.fee ≤ η := by
    apply fee_bound a (by grind)
    intro i hi
    have := fee i hi
    grind
  have s := shift a
  have := OrderedRing.mul_le_mul_of_nonneg_left f s.2.1
  have := congrArg (fun y => d.e*y) h
  apply strict_budget a n w test
  rcases paid with ⟨neg,pos⟩ | ⟨one,cost⟩
  · have := OrderedRing.mul_nonneg (show 0 ≤ -d.j by grind) (show 0 ≤ d.c by grind)
    grind
  · rw [one]
    grind

#print axioms first_weak
#print axioms pair_le
#print axioms fee_bound
#print axioms weak_gap
#print axioms weak_comparison
#print axioms strict_budget
#print axioms signed_low
end UniformShift
