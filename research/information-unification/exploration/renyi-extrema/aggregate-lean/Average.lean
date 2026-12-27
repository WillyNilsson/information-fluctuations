import Model
open Lean.Grind PairwiseCount SlackCount
namespace Endpoint
attribute [local instance] Lean.Grind.Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}

variable {d : Model R K}


theorem weight_identity (a : Inputs d) :
    d.v*E d.M d.π d.inv = 1-d.q ∧
    d.v*E d.M d.π d.y = d.b*(1-d.q)-d.v := by
  have law := a.law
  have m := law.mass
  have h : E d.M d.π d.inv*d.v = E d.M d.p (fun _ => 1) :=
    SlackCount.change (mean_pos law) law.high d.p (fun _ => 1)
  have f : d.y = (fun i => -1+d.b*d.inv i) := by funext i; unfold Model.y; grind
  have hh : d.v*E d.M d.π d.inv = 1-d.q := by grind
  have := congrArg (fun t => d.b*t) hh
  rw [f,affine (prob a).2]
  grind

/-- Average the two-row comparison, keeping the penalty for both
orientations of a small/central pair. -/
theorem averaged_pair (a : Inputs d) :
    d.v*pair d.M d.π d.F ≤ d.v + d.G*(d.b*(1-d.q)-d.v) - d.D - d.extra := by
  obtain ⟨wt,mass⟩ := prob a
  have step := pair_average wt mass d.g d.y d.ell d.small d.center d.α d.F a.pairs
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left step
    (show 0 ≤ d.v by have := a.vrange; grind)
  have h₂ := congrArg (fun t => E d.M d.π d.g*t) (weight_identity a).2
  unfold Model.D Model.extra Model.G
  grind

/-- For either price region, bound each retained z by its averaged
surrogate plus 52·10⁻⁹ + .0094(−δ)₊. -/
theorem row_error (a : Inputs d) {i : R} (hi : i ∈ d.M) :
    1000000000*d.z i ≤ 1000000000*E d.M d.π (d.F i)+52+9400000*d.neg := by
  have nn := neg_pos d
  obtain ⟨wt,mass⟩ := prob a
  obtain ⟨pr,id,_⟩ := diagonal a hi
  by_cases small : d.x i < 48
  · obtain ⟨hfee,hker⟩ := a.short i hi small
    have le : E d.M d.π (fun j => 24*d.rate i+(100*d.rate i)*d.raw i j) ≤
        E d.M d.π (fun j => 0+100*d.F i j) := by
      apply mean_le wt
      intro j hj
      have := hker j hj
      grind
    rw [affine mass,affine mass] at le
    have := OrderedRing.mul_le_mul_of_nonneg_left hfee (show 0 ≤ d.rate i by grind)
    grind
  · obtain ⟨hfee,hcap,hker⟩ := a.long i hi (by grind)
    have le : E d.M d.π (fun j => 0+d.rate i*d.raw i j) ≤ E d.M d.π (d.F i) := by
      apply mean_le wt
      intro j hj
      have := hker j hj
      grind
    rw [affine mass] at le
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hfee (show 0 ≤ d.rate i by grind)
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hcap nn
    grind

theorem error (a : Inputs d) :
    1000000*d.v*E d.M d.π d.z ≤ 1000000*d.v*pair d.M d.π d.F+6+790000*d.neg := by
  obtain ⟨wt,mass⟩ := prob a
  have le : E d.M d.π (fun i => 0+1000000000*d.z i) ≤
      E d.M d.π (fun i => (52+9400000*d.neg)+1000000000*E d.M d.π (d.F i)) := by
    apply mean_le wt
    intro i hi
    have := row_error a hi
    grind
  rw [affine mass,affine mass] at le
  have hv := a.vrange
  have nn := neg_pos d
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left le (show 0 ≤ d.v by grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (show d.v ≤ 83 by grind) nn
  unfold pair
  grind

/-- The main inequality of Section 5, multiplied by one million.
No sign condition has yet been imposed on δ. -/
theorem main_bound (a : Inputs d) :
    1000000*(d.D'+(d.N:K)*d.c+d.G*(d.b*d.q-d.δ+d.e))
      ≤ 1000000*d.δ+6+790000*d.neg := by
  have h₁ := square_sum a
  have h₂ := error a
  have h₃ := averaged_pair a
  have h₄ := a.value
  have h₅ := congrArg (fun t => d.G*t) h₄
  unfold Model.D'
  grind

#print axioms weight_identity
#print axioms averaged_pair
#print axioms row_error
#print axioms error
#print axioms main_bound
end Endpoint
