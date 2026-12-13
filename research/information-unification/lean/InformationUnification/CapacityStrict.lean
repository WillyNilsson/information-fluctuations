import InformationUnification.CapacityFractional
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Strict fractional envelopes at actual positive capacity

The global scalar supporting line must have strictly positive slope: a
constant line cannot dominate the power remainder relative to KL cost at
large likelihoods. The strict finite-channel KL-cost budget therefore
gives strictness at every order `0 < t ≤ 1`, including boundary priors.
-/

namespace InformationUnification.CapacityStrict
open Finset Real Filter Extensions.Dispersion
open scoped Topology
open InformationUnification.Capacity InformationUnification.CapacitySupport
open InformationUnification.CapacityFractional
noncomputable section

/-- No constant multiple of KL cost dominates a positive-order power
remainder on the entire nonnegative half-line. -/
theorem no_constant_power_majorant {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ¬ (∀ r : ℝ, 0 ≤ r → powerRemainder t r ≤ a*phi r) := by
  intro hs
  have hi : Tendsto (fun r : ℝ => 1/r^t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop ht)
  have hj : Tendsto (fun r : ℝ => 1/r^(1+t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))
  have hl : Tendsto (fun r : ℝ => log r/r^t) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop ht).tendsto_div_nhds_zero
  have hleft : Tendsto (fun r : ℝ => 1-(1+t)*(1/r^t)+t*(1/r^(1+t))) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (hi.const_mul (1+t))).add
      (hj.const_mul t)
  have hright : Tendsto (fun r : ℝ => a*(log r/r^t-1/r^t+1/r^(1+t))) atTop (𝓝 0) := by
    simpa using ((hl.sub hi).add hj).const_mul a
  have hineq : ∀ᶠ r : ℝ in atTop,
      1-(1+t)*(1/r^t)+t*(1/r^(1+t)) ≤ a*(log r/r^t-1/r^t+1/r^(1+t)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have hrt : 0 < r^t := Real.rpow_pos_of_pos hr _
    have he : r^(1+t)=r*r^t := by rw [Real.rpow_add hr, Real.rpow_one]
    have hh := div_le_div_of_nonneg_right (hs r hr.le)
      (Real.rpow_pos_of_pos hr (1+t)).le
    have hleft_eq : 1-(1+t)*(1/r^t)+t*(1/r^(1+t)) =
        powerRemainder t r/r^(1+t) := by
      unfold powerRemainder
      rw [he]
      field_simp [hr.ne', hrt.ne']
    have hright_eq : a*(log r/r^t-1/r^t+1/r^(1+t)) = a*phi r/r^(1+t) := by
      unfold phi
      rw [he]
      field_simp [hr.ne', hrt.ne']
    rw [hleft_eq, hright_eq]
    exact hh
  have hbad : (1:ℝ) ≤ 0 := le_of_tendsto_of_tendsto hleft hright hineq
  norm_num at hbad

/-- Strict positivity follows from the global comparison itself and does
not need a strict covariance or strict integral inequality. -/
theorem majorant_slope_pos {t a b : ℝ} (ht : 0 < t) (hb : 0 ≤ b)
    (hs : ∀ r : ℝ, 0 ≤ r → powerRemainder t r ≤ (a+b*r)*phi r) : 0 < b := by
  rcases hb.eq_or_lt with he | he
  · have hh : ∀ r : ℝ, 0 ≤ r → powerRemainder t r ≤ a*phi r := by
      intro r hr
      simpa only [← he, zero_mul, add_zero] using hs r hr
    exact False.elim (no_constant_power_majorant ht a hh)
  · exact he

theorem exists_positive_scalar_majorant {t d : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hd : 1 < d) :
    ∃ a b : ℝ, 0 < b ∧ a+b*d=coefficient t d ∧
      ∀ r : ℝ, 0 ≤ r → powerRemainder t r ≤ (a+b*r)*phi r := by
  obtain ⟨a,b,hb,hab,hs⟩ := exists_scalar_majorant ht ht1 hd
  exact ⟨a,b,majorant_slope_pos ht hb hs,hab,hs⟩

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {W : X → Y → ℝ} {q : Y → ℝ} {C : ℝ}

/-- A quantitative gap certificate: the strictness is at least the
positive supporting slope times the unused KL-cost likelihood budget. -/
theorem exists_fractional_gap (h : Balanced p W q C) {t d : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hd : 1 < d) :
    ∃ b : ℝ, 0 < b ∧
      moment p W q t ≤ 1+C*coefficient t d -
        b*(d*C-(∑ i, ∑ j, (p i*charge q W i j)*(W i j/q j))) := by
  obtain ⟨a,b,hb,hab,hs⟩ := exists_positive_scalar_majorant ht ht1 hd
  refine ⟨b,hb,?_⟩
  have hh := remainder_affine_bound h hs
  rw [moment_eq_one_add_remainder h ht.le, ← hab]
  linarith

theorem fractional_strict_bound_from_cost (h : Balanced p W q C) {t d : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hd : 1 < d)
    (hm : (∑ i, ∑ j, (p i*charge q W i j)*(W i j/q j)) < d*C) :
    moment p W q t < 1+C*coefficient t d := by
  obtain ⟨b,hb,hgap⟩ := exists_fractional_gap h ht ht1 hd
  have hp := mul_pos hb (sub_pos.mpr hm)
  linarith

theorem cost_moment_lt_min_alphabet (h : Balanced p W q C) (hC : 0 < C) :
    (∑ i, ∑ j, (p i*charge q W i j)*(W i j/q j)) <
      (min (Fintype.card X) (Fintype.card Y) : ℕ)*C := by
  have hsizes := positive_capacity_alphabets h hC
  rcases le_total (Fintype.card X) (Fintype.card Y) with hXY | hYX
  · rw [min_eq_left hXY]
    exact input_cost_moment_strict h hC hsizes.1
  · rw [min_eq_right hYX]
    let _ : Nonempty Y := Fintype.card_pos_iff.mp (lt_trans Nat.zero_lt_one hsizes.2)
    exact output_cost_moment_strict h hC

/-- Every positive-capacity balanced finite channel lies strictly below
the fractional envelope, for the entire range `0 < t ≤ 1`. -/
theorem finite_classical_capacity_envelope_strict (h : Balanced p W q C)
    (hC : 0 < C) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    moment p W q t < 1+C*coefficient t (min (Fintype.card X) (Fintype.card Y) : ℕ) := by
  have hsizes := positive_capacity_alphabets h hC
  have hd : (1:ℝ) < (min (Fintype.card X) (Fintype.card Y) : ℕ) := by
    exact_mod_cast lt_min hsizes.1 hsizes.2
  exact fractional_strict_bound_from_cost h ht ht1 hd (cost_moment_lt_min_alphabet h hC)

/-- End-to-end strictness for every actual capacity-achieving finite
channel prior. Zero input weights and unused outputs are permitted. -/
theorem capacity_envelope_of_optimizer_strict (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hunit : ∑ i, p i=1)
    (hW : ∀ i j, 0 ≤ W i j) (hrows : ∀ i, ∑ j, W i j=1)
    (hopt : ∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i=1) →
      mutualInformation r W ≤ mutualInformation p W)
    (hC : 0 < mutualInformation p W) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    moment p W (outputLaw p W) t < 1+mutualInformation p W*
      coefficient t (min (Fintype.card X) (Fintype.card Y) : ℕ) := by
  have hbal := balanced_restriction_of_optimizer p W hp hunit hW hrows hopt
  have hsizes := positive_capacity_alphabets hbal hC
  have hcard : min (Fintype.card (Active p)) (Fintype.card (Used p W)) ≤
      min (Fintype.card X) (Fintype.card Y) :=
    min_le_min (Fintype.card_subtype_le _) (Fintype.card_subtype_le _)
  have hd : (1:ℝ) < (min (Fintype.card X) (Fintype.card Y) : ℕ) := by
    exact_mod_cast (lt_min hsizes.1 hsizes.2).trans_le hcard
  have hcard' : ((min (Fintype.card (Active p)) (Fintype.card (Used p W)) : ℕ):ℝ) ≤
      ((min (Fintype.card X) (Fintype.card Y) : ℕ):ℝ) := by exact_mod_cast hcard
  have hcost := (cost_moment_lt_min_alphabet hbal hC).trans_le
    (mul_le_mul_of_nonneg_right hcard' hC.le)
  have hh := fractional_strict_bound_from_cost hbal ht ht1 hd hcost
  rw [moment_restriction p W hp hW] at hh
  exact hh

end
end InformationUnification.CapacityStrict
