import InformationUnification.SharpScalar
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Scalar and positive-measure core of internal-contrast saturation

These theorems prove the projection-shift comparison for an actual positive
probability measure supported in [0,1]. They do not construct the BMV
measure of a noncommuting matrix pair. The complete matrix reduction is
recorded separately as a written proof in FRONTIER_SATURATION.md.
-/

namespace InformationUnification.FrontierSaturation
open Real Set MeasureTheory
open InformationUnification.SharpScalar
noncomputable section

theorem remainder_nonnegative (x : ℝ) : 0 ≤ remainder x := by
  rw [remainder_eq_square_mul_kernel]
  exact mul_nonneg (sq_nonneg _) (kernel_positive _).le

theorem remainder_positive {x : ℝ} (hx : x ≠ 0) : 0 < remainder x := by
  rw [remainder_eq_square_mul_kernel]
  exact mul_pos (sq_pos_of_ne_zero hx) (kernel_positive _)

theorem remainder_scale_lower {Δ s : ℝ} (hΔ : 0 ≤ Δ) (hs : s ∈ Icc 0 1) :
    s^2 * remainder Δ ≤ remainder (Δ*s) := by
  rw [remainder_eq_square_mul_kernel, remainder_eq_square_mul_kernel]
  have hh := mul_le_mul_of_nonneg_left
    (kernel_antitone (show Δ*s ≤ Δ by nlinarith [hs.2])) (sq_nonneg (Δ*s))
  nlinarith only [hh]

theorem remainder_scale_upper {Δ u : ℝ} (hu : u ∈ Icc 0 1) :
    remainder (Δ*u) ≤ u * remainder Δ := by
  have hh := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (-Δ))
    (sub_nonneg.mpr hu.2) hu.1 (show 1-u+u=1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hh
  unfold remainder
  have he : u*(-Δ)=-(Δ*u) := by ring
  rw [he] at hh
  linarith

theorem remainder_reflection {x : ℝ} (hx : 0 ≤ x) :
    remainder x ≤ remainder (-x) := by
  rw [remainder_eq_square_mul_kernel, remainder_eq_square_mul_kernel, neg_sq]
  exact mul_le_mul_of_nonneg_left (kernel_antitone (by linarith)) (sq_nonneg _)

private theorem remainder_derivative (x : ℝ) :
    HasDerivAt remainder (1-Real.exp (-x)) x := by
  unfold remainder
  convert (((hasDerivAt_id x).neg.exp).sub_const 1).add (hasDerivAt_id x) using 1 <;>
    first | rfl | (dsimp; ring)

/-- Moving the bottom of [0,Δ] upward has a definite remainder cost. -/
theorem remainder_positive_shift {Δ s u : ℝ} (hΔ : 0 ≤ Δ)
    (hs : s ∈ Icc 0 1) (hu : u ∈ Icc 0 1) :
    remainder (Δ*u)+(1-u)*remainder (Δ*s) ≤
      remainder (Δ*(s+(1-s)*u)) := by
  let f := fun v : ℝ => remainder (Δ*(s+(1-s)*v))-
    remainder (Δ*v)-(1-v)*remainder (Δ*s)
  let f' := fun v : ℝ => Δ*(1-s)*(1-exp (-(Δ*(s+(1-s)*v))))-
    Δ*(1-exp (-(Δ*v)))+remainder (Δ*s)
  let f'' := fun v : ℝ => Δ^2*((1-s)^2*exp (-(Δ*(s+(1-s)*v)))-exp (-(Δ*v)))
  have hd (v : ℝ) : HasDerivAt f (f' v) v := by
    have h₁ := (remainder_derivative (Δ*(s+(1-s)*v))).comp v
      ((((hasDerivAt_id v).const_mul (1-s)).const_add s).const_mul Δ)
    have h₂ := (remainder_derivative (Δ*v)).comp v ((hasDerivAt_id v).const_mul Δ)
    have h₃ := ((hasDerivAt_const v (1:ℝ)).sub (hasDerivAt_id v)).mul_const
      (remainder (Δ*s))
    convert (h₁.sub h₂).sub h₃ using 1 <;>
      first | rfl | (dsimp [f,f']; ring)
  have hdd (v : ℝ) : HasDerivAt f' (f'' v) v := by
    have h₁ := (((((hasDerivAt_id v).const_mul (1-s)).const_add s).const_mul Δ).neg.exp)
    have h₂ := (((hasDerivAt_id v).const_mul Δ).neg.exp)
    convert ((((hasDerivAt_const v (1:ℝ)).sub h₁).const_mul (Δ*(1-s))).sub
      (((hasDerivAt_const v (1:ℝ)).sub h₂).const_mul Δ)).add_const (remainder (Δ*s))
      using 1 <;> first | rfl | (dsimp [f',f'']; ring)
  have hc : ConcaveOn ℝ (Icc 0 1) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
      (fun v _ => (hd v).continuousAt.continuousWithinAt)
      (fun v _ => (hd v).hasDerivWithinAt)
      (fun v _ => (hdd v).hasDerivWithinAt)
    intro v hv
    have hv' : v ∈ Icc (0:ℝ) 1 := interior_subset hv
    have he : exp (-(Δ*(s+(1-s)*v))) ≤ exp (-(Δ*v)) := by
      apply Real.exp_le_exp.mpr
      have hh := mul_nonneg hΔ (mul_nonneg hs.1 (sub_nonneg.mpr hv'.2))
      nlinarith
    have hh := mul_le_mul (show (1-s)^2 ≤ (1:ℝ) by nlinarith [hs.1,hs.2])
      he (exp_pos _).le (by norm_num : (0:ℝ) ≤ 1)
    dsimp [f'']
    apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    simpa using sub_nonpos.mpr hh
  have hh := hc.2 (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (sub_nonneg.mpr hu.2) hu.1 (show 1-u+u=1 by ring)
  have hf0 : f 0=0 := by simp [f,remainder]
  have hf1 : f 1=0 := by simp [f]
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hf0,hf1] at hh
  dsimp [f] at hh
  linarith

/-- Positive-measure projection-shift comparison in multiplication form.
The measure and its support are real hypotheses; no matrix representation
or matrix variance identity is silently assumed. -/
theorem probability_shift_comparison {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → ℝ)
    {Δ s : ℝ} (hΔ : 0 ≤ Δ) (hs : s ∈ Icc 0 1)
    (hU : Integrable U μ) (hsupp : ∀ᵐ x ∂μ, U x ∈ Icc 0 1)
    (hg : Integrable (fun x => remainder (Δ*U x)) μ)
    (hgs : Integrable (fun x => remainder (Δ*(s+(1-s)*U x))) μ) :
    ((∫ x, U x ∂μ)+(1-∫ x, U x ∂μ)*s^2)*(∫ x, remainder (Δ*U x) ∂μ) ≤
      (∫ x, U x ∂μ)*(∫ x, remainder (Δ*(s+(1-s)*U x)) ∂μ) := by
  let p := ∫ x, U x ∂μ
  let G := ∫ x, remainder (Δ*U x) ∂μ
  let Gs := ∫ x, remainder (Δ*(s+(1-s)*U x)) ∂μ
  have hp0 : 0 ≤ p := integral_nonneg_of_ae (hsupp.mono fun _ hx => hx.1)
  have hp1 : p ≤ 1 := by
    have hh := integral_mono_ae hU (integrable_const (1:ℝ))
      (hsupp.mono fun _ hx => hx.2)
    simpa [p] using hh
  have hG : G ≤ p*remainder Δ := by
    have hh := integral_mono_ae hg (hU.mul_const (remainder Δ))
      (hsupp.mono fun _ hx => remainder_scale_upper hx)
    simpa [G,p,integral_mul_const] using hh
  have hshift : G+(1-p)*remainder (Δ*s) ≤ Gs := by
    have hi := ((integrable_const (1:ℝ)).sub hU).mul_const (remainder (Δ*s))
    have hh := integral_mono_ae (hg.add hi) hgs
      (hsupp.mono fun _ hx => remainder_positive_shift hΔ hs hx)
    dsimp only [Pi.add_apply, Pi.sub_apply] at hh hi
    rw [integral_add hg hi, integral_mul_const,
      integral_sub (integrable_const (1:ℝ)) hU] at hh
    simpa [G,p,Gs] using hh
  have hscale := mul_le_mul_of_nonneg_left (remainder_scale_lower hΔ hs)
    (sub_nonneg.mpr hp1)
  have hprod := mul_le_mul_of_nonneg_left hG
    (mul_nonneg (sub_nonneg.mpr hp1) (sq_nonneg s))
  have hscaled := mul_le_mul_of_nonneg_left
    (show G+(1-p)*s^2*remainder Δ ≤ Gs by nlinarith only [hshift,hscale]) hp0
  change (p+(1-p)*s^2)*G ≤ p*Gs
  nlinarith only [hprod,hscaled]

/-- Division form used for the semidefinite exceptional blocks. -/
theorem probability_shift_ratio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → ℝ)
    {Δ s : ℝ} (hΔ : 0 ≤ Δ) (hs : s ∈ Icc 0 1)
    (hU : Integrable U μ) (hsupp : ∀ᵐ x ∂μ, U x ∈ Icc 0 1)
    (hg : Integrable (fun x => remainder (Δ*U x)) μ)
    (hgs : Integrable (fun x => remainder (Δ*(s+(1-s)*U x))) μ)
    (hG : 0 < ∫ x, remainder (Δ*U x) ∂μ)
    (hGs : 0 < ∫ x, remainder (Δ*(s+(1-s)*U x)) ∂μ) :
    (Δ^2*((∫ x, U x ∂μ)+(1-∫ x, U x ∂μ)*s^2)) /
        (∫ x, remainder (Δ*(s+(1-s)*U x)) ∂μ) ≤
      (Δ^2*(∫ x, U x ∂μ))/(∫ x, remainder (Δ*U x) ∂μ) := by
  apply (div_le_div_iff₀ hGs hG).mpr
  have hh := mul_le_mul_of_nonneg_left
    (probability_shift_comparison μ U hΔ hs hU hsupp hg hgs) (sq_nonneg Δ)
  nlinarith only [hh]

/-- A ratio of affine endpoint interpolants never exceeds both endpoint
ratios when the two denominators are positive. -/
theorem affine_ratio_endpoint_bound (N₀ N₁ D₀ D₁ u : ℝ)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hu : u ∈ Icc 0 1) :
    ((1-u)*N₀+u*N₁)/((1-u)*D₀+u*D₁) ≤ max (N₀/D₀) (N₁/D₁) := by
  let M := max (N₀/D₀) (N₁/D₁)
  have h₀ : N₀ ≤ M*D₀ := (div_le_iff₀ hD₀).mp (le_max_left _ _)
  have h₁ : N₁ ≤ M*D₁ := (div_le_iff₀ hD₁).mp (le_max_right _ _)
  have hp : 0 < (1-u)*D₀+u*D₁ := by
    by_cases hz : u=0
    · simpa [hz] using hD₀
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hu.2) hD₀.le)
        (mul_pos (lt_of_le_of_ne hu.1 (Ne.symm hz)) hD₁)
  apply (div_le_iff₀ hp).mpr
  have hh₀ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu.2)
  have hh₁ := mul_le_mul_of_nonneg_left h₁ hu.1
  change (1-u)*N₀+u*N₁ ≤ M*((1-u)*D₀+u*D₁)
  nlinarith only [hh₀,hh₁]

/-- Exact change of coordinates used to make the qubit quotient affine. -/
theorem coordinate_numerator (b r t a c v q : ℝ) (hr : r ≠ 0)
    (hv : v=r*a*c) (hq : q^2=b^2+a^2-2*b*a*c) :
    t^2+a^2+2*t*r*a*c = q^2-b^2+t^2+2*(t+b/r)*v := by
  rw [hv,hq]
  field_simp
  ring

theorem coordinate_interval_identity (b r a c v q : ℝ)
    (hv : v=r*a*c) (hq : q^2=b^2+a^2-2*b*a*c) :
    (v-r*b)^2-r^2*q^2 = r^2*a^2*(c^2-1) := by
  rw [hv,hq]
  ring

end
end InformationUnification.FrontierSaturation
