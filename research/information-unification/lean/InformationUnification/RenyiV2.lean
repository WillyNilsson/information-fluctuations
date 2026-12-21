import InformationUnification.QuantumClassical

namespace InformationUnification.ClassicalSupercritical
open Finset Real Filter Extensions.Dispersion
open scoped Topology
open InformationUnification.Capacity InformationUnification.CapacityFractional
noncomputable section
variable {N : ℕ} [NeZero N]

/-- The rare event construction also works at the upper endpoint. -/
theorem fixed_alphabet_unbounded_le (C t : ℝ) (hC : 0 < C)
    (hupper : C ≤ log N) (ht : 1 < t) (R : ℝ) :
    ∃ (p : Option (Fin N) → ℝ) (W : Option (Fin N) → Option (Fin N) → ℝ),
      (∀ i, 0 < p i) ∧ (∑ i, p i=1) ∧
      (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j, W i j=1) ∧
      (∀ j, 0 < outputLaw p W j) ∧ mutualInformation p W=C ∧
      (∀ r : Option (Fin N) → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i=1) →
        mutualInformation r W ≤ C) ∧ R < moment p W (outputLaw p W) t := by
  have hc : ∀ᶠ k : ℝ in atTop, commonCapacity C k ∈ Set.Ioo 0 (log N) := by
    filter_upwards [(commonCapacity_tendsto C).eventually (Ioi_mem_nhds hC),
      eventually_gt_atTop (0 : ℝ)] with k hlo hk
    have he := success_mem C k
    have hη : exp (-k) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨exp_pos _, exp_lt_one_iff.mpr (neg_neg_of_pos hk)⟩
    refine ⟨hlo, lt_of_lt_of_le ?_ hupper⟩
    unfold commonCapacity
    exact add_lt_of_neg_right _ (Real.log_neg (common_mass_pos hη he)
      (sub_lt_self _ (mul_pos hη.1 he.1)))
  have hr := (rare_lower_tendsto C t hC ht).eventually (eventually_gt_atTop R)
  have hall : ∀ᶠ k : ℝ in atTop,
      C < k ∧ commonCapacity C k ∈ Set.Ioo 0 (log N) ∧
        R < C/k*exp ((t-1)*k) := by
    filter_upwards [eventually_gt_atTop C,hc,hr] with k hk hc hr
    exact ⟨hk,hc,hr⟩
  obtain ⟨k,hk,hcommon,hlarge⟩ := hall.exists
  let η := exp (-k)
  let e := success C k
  have hη : η ∈ Set.Ioo 0 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos (hC.trans hk))⟩
  have he : e ∈ Set.Ioo 0 1 := success_mem C k
  obtain ⟨s,_hs,hW⟩ := ClassicalSymmetric.exists_balanced_capacity
    (commonCapacity C k) hcommon.1.le hcommon.2.le
  have hb := block_balanced hW hη he (success_cost hC hk) rfl
  let p := blockPrior (N := N) η
  let W := blockChannel (ClassicalSymmetric.channel (N := N) s) e
  have ho : outputLaw p W=blockOutput η e := funext hb.output
  refine ⟨p,W,?_,hb.ps,hb.wn,hb.ws,?_,balanced_mutualInformation hb,
    balanced_maximizes_mutualInformation hb,?_⟩
  · intro i
    cases i with
    | none => exact hη.1
    | some i => exact div_pos (sub_pos.mpr hη.2) (by exact_mod_cast NeZero.pos N)
  · intro j
    rw [ho]
    exact hb.qp j
  · have hm := rare_cell_bound hb hη.1 he.1 t
    rw [exponential_rare_cell] at hm
    have hmass := mul_le_mul_of_nonneg_right (success_lower hC hk) (exp_pos ((t-1)*k)).le
    exact hlarge.trans_le (hmass.trans hm)

end
end InformationUnification.ClassicalSupercritical

namespace InformationUnification.QuantumClassical

open Matrix Finset Real
open InformationUnification.Capacity InformationUnification.CapacityFractional
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

/-- The diagonal embedding preserves the endpoint result. -/
theorem fixed_dimension_unbounded_le (N : ℕ) [NeZero N] (C t : ℝ)
    (hC : 0 < C) (hupper : C ≤ log N) (ht : 1 < t) (R : ℝ) :
    ∃ (p : Option (Fin N) → ℝ)
      (ρ : Option (Fin N) → Matrix (Option (Fin N)) (Option (Fin N)) ℂ),
      (∀ x, 0 < p x) ∧ (∑ x, p x=1) ∧
      (∀ x, (ρ x).PosSemidef) ∧ (∀ x, (ρ x).trace=1) ∧
      (∀ x z, Commute (ρ x) (ρ z)) ∧
      (Channel.averageState p ρ).PosDef ∧ (Channel.averageState p ρ).trace=1 ∧
      Channel.information p ρ=C ∧
      (∀ r : Option (Fin N) → ℝ, (∀ x, 0 ≤ r x) → (∑ x, r x=1) →
        Channel.information r ρ ≤ C) ∧ R < Channel.petzMoment p ρ t := by
  obtain ⟨p,W,hp,hp1,hW,hrows,hq,hinfo,hopt,hlarge⟩ :=
    ClassicalSupercritical.fixed_alphabet_unbounded_le (N := N) C t hC hupper ht R
  refine ⟨p,state W,hp,hp1,state_posSemidef W hW,state_trace W hrows,
    state_commute W,averageState_posDef p W hq,
    Channel.averageState_trace p (state W) hp1 (state_trace W hrows),?_,?_,?_⟩
  · exact (information_eq_mutualInformation p W (fun x => (hp x).le) hW).trans hinfo
  · intro r hr hr1
    rw [information_eq_mutualInformation r W hr hW]
    exact hopt r hr hr1
  · rwa [petzMoment_eq_moment p W (fun x => (hp x).le) hW t (by linarith)]

end
end InformationUnification.QuantumClassical
