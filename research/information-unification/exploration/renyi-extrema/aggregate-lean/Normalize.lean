import Charge
open Lean.Grind PairwiseCount SlackCount
namespace Endpoint
attribute [local instance] Lean.Grind.Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}

variable {d : Model R K}


theorem coarse (a : Inputs d) : d.v < 68 ∧ 1000*d.D' < 27 := by
  obtain ⟨neg,h⟩ := budget a
  have := basic a
  have := a.low
  have := costs a
  have := a.base
  have := a.value
  have nn : 0 ≤ (d.N:K) := OrderedRing.natCast_nonneg
  have hn : -d.δ ≤ d.neg := by unfold Model.neg; split <;> grind
  unfold Stability.allowance Stability.correction at h
  split at h <;> grind

/-- Convert the reciprocal-square term back to the original law. -/
theorem slope (a : Inputs d) : 13000*d.I ≤ 171+10000*d.D' := by
  obtain ⟨wt,mass⟩ := prob a
  have pv := mean_pos a.law
  have eq : E d.M d.π (fun i => d.inv i*d.inv i)*d.v = d.I := by
    have e : (fun i => d.inv i/d.x i) = (fun i => d.inv i*d.inv i) := by
      funext i
      simp only [Model.inv,Field.div_eq_mul_inv,Semiring.one_mul]
    rw [← e]
    exact SlackCount.change pv a.law.high d.p d.inv
  have h : E d.M d.π (fun i => 0+5200*(d.inv i*d.inv i)) ≤
      E d.M d.π (fun i => 1+4000*d.ell i) := by
    apply mean_le wt
    intro i hi
    have := a.reciprocal i hi
    grind
  rw [affine mass,affine mass] at h
  have := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ d.v by grind)
  have := coarse a
  have le := (costs a).2.1
  unfold Model.D at le
  grind

/-- The nonnegative upper envelope r of .855−b/x bounds the low mass.
Keep the gain of at least .8(q−p₀) from the omitted high rows. -/
theorem low_mass (a : Inputs d) :
    1000*d.p0 ≤ 145+1000*E d.M d.π d.r-800*(d.q-d.p0) := by
  obtain ⟨wt,mass⟩ := prob a
  have h : E d.M d.π (fun _ => 171) ≤
      E d.M d.π (fun i => 200*d.r i+(200*d.b)*d.inv i) := by
    apply mean_le wt
    intro i hi
    have := (a.part i hi).2
    grind
  rw [constant mass,SlackCount.linear] at h
  have pv := mean_pos a.law
  have := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ d.v by grind)
  have := congrArg (fun t => d.b*t) (weight_identity a).1
  have hv := a.vrange
  have hq := (basic a).2.2.2
  have hm : d.b-d.v ≤ 10*(d.q-d.p0) := by
    have := (excluded_mass a).2.2
    have := a.value
    have := a.excess
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hm (show 0 ≤ 1-d.q by grind)
  have h₀ : 0 ≤ d.q-d.p0 := by grind
  have := OrderedRing.mul_nonneg a.law.slack h₀
  have := OrderedRing.mul_nonneg (show 0 ≤ d.v-50 by grind) h₀
  apply le_cancel pv
  grind

theorem mean_square (a : Inputs d) :
    7*d.v*E d.M d.π d.r*E d.M d.π d.r ≤ 250*d.D' := by
  obtain ⟨wt,mass⟩ := prob a
  have h : E d.M d.π (fun i => 0+7*(d.r i*d.r i)) ≤
      E d.M d.π (fun i => 0+250*d.ell i) := by
    apply mean_le wt
    intro i hi
    have := a.quadratic i hi
    grind
  rw [affine mass,affine mass] at h
  have := jensen wt mass d.r
  have hr : 7*E d.M d.π d.r*E d.M d.π d.r ≤ 250*E d.M d.π d.ell := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hr (show 0 ≤ d.v by have := a.vrange; grind)
  have le := (costs a).2.1
  unfold Model.D at le
  grind

/-- A square-root-free mass witness for the scalar theorem. If v is
below 67.15 the retained average m loses 10%, offset by the omitted
high mass. This works over an arbitrary ordered field. -/
theorem witness (a : Inputs d) :
    ∃ u : K, 500*d.p0 ≤ 73+500*u ∧ 47*u*u ≤ 25*d.D' := by
  let m := E d.M d.π d.r
  have hm : 1000*d.p0 ≤ 145+1000*m-800*(d.q-d.p0) := low_mass a
  have hq := (basic a).2.2.2.1
  have hs : 7*d.v*m*m ≤ 250*d.D' := mean_square a
  by_cases high : 1343 ≤ 20*d.v
  · have := OrderedRing.mul_le_mul_of_nonneg_left high (sq m)
    have := sq m
    exact ⟨m,by grind,by grind⟩
  · have hv := a.vrange
    have := OrderedRing.mul_nonneg (show 0 ≤ d.v-57 by grind) (sq m)
    have := (coarse a).2
    have small : 5*m < 1 := by
      apply Classical.byContradiction
      intro hx
      have := OrderedRing.mul_nonneg (show 0 ≤ 5*m-1 by grind) (show 0 ≤ 5*m+1 by grind)
      grind
    have missing : 79 < 1000*(d.q-d.p0) := by
      have := (excluded_mass a).2.2
      have := a.value
      have := a.base
      have := a.excess
      grind
    let u := 9*m/10
    have hu : u*10 = 9*m := Field.div_mul_cancel (by grind)
    have := congrArg (fun t => t*t) hu
    have := sq m
    exact ⟨u,by grind,by grind⟩

/-- All conclusions use the same D′, including the square remainder,
pair penalty and value excess. The only assumed estimates are listed
in Inputs. In particular there is no aggregate budget hypothesis. -/
theorem endpoint (a : Inputs d) :
    d.N = 0 ∧ 1000000*d.D' < 6343 ∧ 1000000*d.I < 18033 ∧
      1000000*d.p0 < 204114 := by
  obtain ⟨u,hm,hr⟩ := witness a
  exact Stability.scalar_cut (slope a) (budget a).2 hm hr

#print axioms coarse
#print axioms slope
#print axioms low_mass
#print axioms mean_square
#print axioms witness
#print axioms endpoint
end Endpoint
