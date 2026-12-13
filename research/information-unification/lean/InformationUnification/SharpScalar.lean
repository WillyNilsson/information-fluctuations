import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Sharp finite likelihood-law comparison, including the zero endpoint.
The scalar argument is an integral remainder identity with no singularity at
zero. The finite-law theorems make all normalization, support and moment
conditions explicit and may be applied to a classical reduction of a quantum
problem after those conditions have been established. -/
namespace InformationUnification.SharpScalar
open Finset MeasureTheory
noncomputable section

def remainder (x : ℝ) : ℝ := Real.exp (-x) - 1 + x

def kernel (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (-x * s)

private theorem integrand_continuous (x : ℝ) :
    Continuous (fun s : ℝ => (1 - s) * Real.exp (-x * s)) := by fun_prop

private theorem primitive_derivative (x s : ℝ) :
    HasDerivAt (fun t : ℝ => (1 + x * (t - 1)) * Real.exp (-x * t))
      (x ^ 2 * ((1 - s) * Real.exp (-x * s))) s := by
  convert ((((hasDerivAt_id s).sub_const 1).const_mul x).const_add 1).mul
    (((hasDerivAt_id s).const_mul (-x)).exp) using 1
  all_goals first | rfl | (dsimp; ring)

/-- Exact integral remainder, valid at zero as well as either sign of x. -/
theorem remainder_eq_square_mul_kernel (x : ℝ) : remainder x = x ^ 2 * kernel x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => primitive_derivative x s)
    ((continuous_const.mul (integrand_continuous x)).intervalIntegrable (0 : ℝ) 1)
  rw [intervalIntegral.integral_const_mul] at h
  have h' : x ^ 2 * kernel x = Real.exp (-x) - (1 - x) := by
    simpa [kernel, sub_eq_add_neg] using h
  unfold remainder
  linarith

theorem kernel_antitone : Antitone kernel := by
  intro x y hxy
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    ((integrand_continuous y).intervalIntegrable 0 1)
    ((integrand_continuous x).intervalIntegrable 0 1)
  intro s hs
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.2)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hs.1]

/-- Multiplication form of the optimal pointwise quadratic minorant. -/
theorem sharp_scalar_minorant (M x : ℝ) (hx : x ≤ M) :
    kernel M * x ^ 2 ≤ remainder x := by
  rw [remainder_eq_square_mul_kernel]
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (kernel_antitone hx))]

theorem kernel_zero : kernel 0 = 1 / 2 := by
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => t - t * t / 2) (1 - s) s := by
    convert (hasDerivAt_id s).sub
      (((hasDerivAt_id s).mul (hasDerivAt_id s)).div_const 2) using 1
    all_goals first | rfl | (dsimp; ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((show Continuous (fun s : ℝ => 1 - s) by fun_prop).intervalIntegrable (0 : ℝ) 1)
  norm_num at h
  simpa [kernel] using h

theorem kernel_positive (M : ℝ) : 0 < kernel M := by
  by_cases hm : M = 0
  · rw [hm, kernel_zero]
    norm_num
  have he := Real.add_one_lt_exp (neg_ne_zero.mpr hm)
  have hr : 0 < remainder M := by unfold remainder; linarith
  rw [remainder_eq_square_mul_kernel] at hr
  exact pos_of_mul_pos_right hr (sq_nonneg M)

/-- The sharp coefficient. The integral definition handles M=0. -/
def coefficient (M : ℝ) : ℝ := 1 / kernel M

theorem coefficient_positive (M : ℝ) : 0 < coefficient M :=
  one_div_pos.mpr (kernel_positive M)

theorem coefficient_zero : coefficient 0 = 2 := by
  norm_num [coefficient, kernel_zero]

theorem coefficient_formula (M : ℝ) (hm : M ≠ 0) :
    coefficient M = M ^ 2 / (Real.exp (-M) - 1 + M) := by
  rw [← remainder, remainder_eq_square_mul_kernel]
  unfold coefficient
  field_simp

/-- Optimal pointwise bound, with exact coefficient and no sign requirement
on x or M beyond x≤M. -/
theorem sharp_scalar_bound (M x : ℝ) (hx : x ≤ M) :
    x ^ 2 ≤ coefficient M * remainder x := by
  have h := sharp_scalar_minorant M x hx
  unfold coefficient
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ (kernel_positive M)).mpr
  simpa [mul_comm] using h

theorem scalar_coefficient_is_best (M c : ℝ) (hm : M ≠ 0)
    (h : ∀ x : ℝ, x ≤ M → x ^ 2 ≤ c * remainder x) : coefficient M ≤ c := by
  have hp := kernel_positive M
  have hM := h M le_rfl
  rw [remainder_eq_square_mul_kernel] at hM
  have hs : 0 < M ^ 2 := sq_pos_of_ne_zero hm
  unfold coefficient
  apply (div_le_iff₀ hp).mpr
  nlinarith

/-- Finite-law transfer of the exact scalar coefficient. -/
theorem sharp_second_moment_bound {I : Type*} [Fintype I]
    (w U : I → ℝ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hlaplace : ∑ i, w i * Real.exp (-U i) = 1) (hupper : ∀ i, U i ≤ M) :
    ∑ i, w i * U i ^ 2 ≤ coefficient M * ∑ i, w i * U i := by
  have hs := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
    mul_le_mul_of_nonneg_left (sharp_scalar_bound M (U i) (hupper i)) (hw i))
  have he : (∑ i, w i * (coefficient M * remainder (U i))) =
      coefficient M * ((∑ i, w i * Real.exp (-U i)) - ∑ i, w i + ∑ i, w i * U i) := by
    calc
      _ = coefficient M * ∑ i, (w i * Real.exp (-U i) - w i + w i * U i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        unfold remainder
        ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib]
  rw [he, hlaplace, hunit] at hs
  simpa using hs

theorem sharp_variance_bound {I : Type*} [Fintype I]
    (w U : I → ℝ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hlaplace : ∑ i, w i * Real.exp (-U i) = 1) (hupper : ∀ i, U i ≤ M) :
    ∑ i, w i * (U i - ∑ j, w j * U j) ^ 2 ≤
      coefficient M * (∑ i, w i * U i) - (∑ i, w i * U i) ^ 2 := by
  have hv : (∑ i, w i * (U i - ∑ j, w j * U j) ^ 2) =
      (∑ i, w i * U i ^ 2) - (∑ i, w i * U i) ^ 2 := by
    simp only [sub_sq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    have he : (∑ i, w i * (2 * U i * ∑ j, w j * U j)) =
        2 * (∑ i, w i * U i) ^ 2 := by
      calc
        _ = ∑ i, (w i * U i) * (2 * ∑ j, w j * U j) := by
          apply sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [← sum_mul]; ring
    rw [he, ← sum_mul, hunit]
    ring
  rw [hv]
  exact sub_le_sub_right (sharp_second_moment_bound w U M hw hunit hlaplace hupper) _

/-- At an upper endpoint of zero, normalization forces both moments to vanish. -/
theorem zero_endpoint {I : Type*} [Fintype I] (w U : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hlaplace : ∑ i, w i * Real.exp (-U i) = 1) (hupper : ∀ i, U i ≤ 0) :
    (∑ i, w i * U i = 0) ∧ (∑ i, w i * U i ^ 2 = 0) := by
  have hd : (∑ i, w i * U i) ≤ 0 :=
    sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (hupper i))
  have hs : 0 ≤ ∑ i, w i * U i ^ 2 :=
    sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hb := sharp_second_moment_bound w U 0 hw hunit hlaplace hupper
  rw [coefficient_zero] at hb
  constructor <;> linarith

/-- General probability-measure transfer. In particular, this supports a
positive spectral measure once its integrability, normalization and support
conditions have independently been established. -/
theorem sharp_integral_second_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → ℝ) (M : ℝ)
    (hU : Integrable U μ) (hU2 : Integrable (fun x => U x ^ 2) μ)
    (hExp : Integrable (fun x => Real.exp (-U x)) μ)
    (hnorm : ∫ x, Real.exp (-U x) ∂μ = 1) (hupper : ∀ᵐ x ∂μ, U x ≤ M) :
    ∫ x, U x ^ 2 ∂μ ≤ coefficient M * ∫ x, U x ∂μ := by
  have hr : Integrable (fun x => remainder (U x)) μ :=
    (hExp.sub (integrable_const 1)).add hU
  have hs := integral_mono_ae hU2 (hr.const_mul (coefficient M))
    (hupper.mono (fun x hx => sharp_scalar_bound M (U x) hx))
  rw [integral_const_mul] at hs
  have he : (∫ x, remainder (U x) ∂μ) = ∫ x, U x ∂μ := by
    unfold remainder
    have hsub : Integrable (fun x => Real.exp (-U x) - 1) μ :=
      hExp.sub (integrable_const 1)
    rw [integral_add hsub hU,
      integral_sub hExp (integrable_const 1), hnorm]
    simp
  rwa [he] at hs

theorem sharp_integral_variance_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → ℝ) (M : ℝ)
    (hU : Integrable U μ) (hU2 : Integrable (fun x => U x ^ 2) μ)
    (hExp : Integrable (fun x => Real.exp (-U x)) μ)
    (hnorm : ∫ x, Real.exp (-U x) ∂μ = 1) (hupper : ∀ᵐ x ∂μ, U x ≤ M) :
    ∫ x, (U x - ∫ y, U y ∂μ) ^ 2 ∂μ ≤
      coefficient M * (∫ x, U x ∂μ) - (∫ x, U x ∂μ) ^ 2 := by
  let D := ∫ x, U x ∂μ
  have he : (∫ x, (U x - D) ^ 2 ∂μ) = (∫ x, U x ^ 2 ∂μ) - D ^ 2 := by
    calc
      _ = ∫ x, (U x ^ 2 - (2 * D) * U x + D ^ 2) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by ring)
      _ = (∫ x, U x ^ 2 ∂μ) - (2 * D) * (∫ x, U x ∂μ) + D ^ 2 := by
        have hsub : Integrable (fun x => U x ^ 2 - (2 * D) * U x) μ :=
          hU2.sub (hU.const_mul (2 * D))
        rw [integral_add hsub (integrable_const _),
          integral_sub hU2 (hU.const_mul (2 * D)), integral_const_mul]
        simp
      _ = _ := by dsimp [D]; ring
  change (∫ x, (U x - D) ^ 2 ∂μ) ≤ _
  rw [he]
  exact sub_le_sub_right
    (sharp_integral_second_moment_bound μ U M hU hU2 hExp hnorm hupper) _


def exponentialRatio (t M : ℝ) : ℝ := t ^ 2 * kernel (-t * M) / kernel M

def exponentialCoefficient (t M : ℝ) : ℝ := t + exponentialRatio t M

theorem exponential_ratio_nonnegative (t M : ℝ) : 0 ≤ exponentialRatio t M := by
  exact div_nonneg (mul_nonneg (sq_nonneg t) (kernel_positive _).le)
    (kernel_positive M).le

/-- Positive exponential remainders are controlled by the normalized
negative exponential remainder, at every nonnegative order. -/
theorem positive_exponential_remainder (t M x : ℝ) (ht : 0 ≤ t) (hx : x ≤ M) :
    remainder (-t * x) ≤ exponentialRatio t M * remainder x := by
  have hg : kernel (-t * x) ≤ kernel (-t * M) :=
    kernel_antitone (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hx)])
  have hu : remainder (-t * x) ≤ (t ^ 2 * kernel (-t * M)) * x ^ 2 := by
    rw [remainder_eq_square_mul_kernel]
    have hs := mul_le_mul_of_nonneg_left hg (sq_nonneg (-t * x))
    nlinarith only [hs]
  have hk := (kernel_positive M).ne'
  calc
    _ ≤ (t ^ 2 * kernel (-t * M)) * x ^ 2 := hu
    _ = exponentialRatio t M * (kernel M * x ^ 2) := by
      unfold exponentialRatio
      field_simp
    _ ≤ exponentialRatio t M * remainder x :=
      mul_le_mul_of_nonneg_left (sharp_scalar_minorant M x hx)
        (exponential_ratio_nonnegative t M)

theorem positive_exponential_pointwise (t M x : ℝ) (ht : 0 ≤ t) (hx : x ≤ M) :
    Real.exp (t * x) ≤ 1 + t * x + exponentialRatio t M * remainder x := by
  have h := positive_exponential_remainder t M x ht hx
  unfold remainder at h
  simp only [neg_mul, neg_neg] at h
  unfold remainder
  linarith

theorem exponential_ratio_formula (t M : ℝ) (hm : M ≠ 0) :
    exponentialRatio t M = remainder (-t * M) / remainder M := by
  rw [remainder_eq_square_mul_kernel, remainder_eq_square_mul_kernel]
  unfold exponentialRatio
  have hk := (kernel_positive M).ne'
  field_simp

theorem exponential_coefficient_formula (t M : ℝ) (hm : M ≠ 0) :
    exponentialCoefficient t M =
      t + (Real.exp (t * M) - 1 - t * M) / (Real.exp (-M) - 1 + M) := by
  unfold exponentialCoefficient
  rw [exponential_ratio_formula t M hm]
  simp only [remainder, neg_mul, neg_neg, sub_eq_add_neg]

theorem exponential_coefficient_zero (t : ℝ) : exponentialCoefficient t 0 = t + t ^ 2 := by
  norm_num [exponentialCoefficient, exponentialRatio, kernel_zero]

theorem sharp_positive_exponential_moment_bound {I : Type*} [Fintype I]
    (w U : I → ℝ) (t M : ℝ) (ht : 0 ≤ t)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hlaplace : ∑ i, w i * Real.exp (-U i) = 1) (hupper : ∀ i, U i ≤ M) :
    ∑ i, w i * Real.exp (t * U i) ≤
      1 + exponentialCoefficient t M * ∑ i, w i * U i := by
  have hs := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
    mul_le_mul_of_nonneg_left (positive_exponential_pointwise t M (U i) ht (hupper i)) (hw i))
  have hr : (∑ i, w i * remainder (U i)) = ∑ i, w i * U i := by
    simp only [remainder, mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,
      hlaplace, hunit]
    ring
  have he : (∑ i, w i * (1 + t * U i + exponentialRatio t M * remainder (U i))) =
      1 + exponentialCoefficient t M * ∑ i, w i * U i := by
    have hi (i : I) : w i * (1 + t * U i + exponentialRatio t M * remainder (U i)) =
        w i + t * (w i * U i) + exponentialRatio t M * (w i * remainder (U i)) := by ring
    simp only [hi, sum_add_distrib, ← mul_sum, hunit, hr]
    unfold exponentialCoefficient
    ring
  rwa [he] at hs

theorem sharp_integral_positive_exponential_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → ℝ) (t M : ℝ) (ht : 0 ≤ t)
    (hU : Integrable U μ) (hExp : Integrable (fun x => Real.exp (-U x)) μ)
    (hMoment : Integrable (fun x => Real.exp (t * U x)) μ)
    (hnorm : ∫ x, Real.exp (-U x) ∂μ = 1) (hupper : ∀ᵐ x ∂μ, U x ≤ M) :
    ∫ x, Real.exp (t * U x) ∂μ ≤
      1 + exponentialCoefficient t M * ∫ x, U x ∂μ := by
  have hr : Integrable (fun x => remainder (U x)) μ :=
    (hExp.sub (integrable_const 1)).add hU
  have hi : Integrable (fun x => 1 + t * U x) μ :=
    (integrable_const 1).add (hU.const_mul t)
  have hb : Integrable (fun x => 1 + t * U x + exponentialRatio t M * remainder (U x)) μ :=
    hi.add (hr.const_mul (exponentialRatio t M))
  have hs := integral_mono_ae hMoment hb
    (hupper.mono (fun x hx => positive_exponential_pointwise t M (U x) ht hx))
  have hrem : (∫ x, remainder (U x) ∂μ) = ∫ x, U x ∂μ := by
    unfold remainder
    have hsub : Integrable (fun x => Real.exp (-U x) - 1) μ :=
      hExp.sub (integrable_const 1)
    rw [integral_add hsub hU, integral_sub hExp (integrable_const 1), hnorm]
    simp
  have he : (∫ x, 1 + t * U x + exponentialRatio t M * remainder (U x) ∂μ) =
      1 + exponentialCoefficient t M * ∫ x, U x ∂μ := by
    rw [integral_add hi (hr.const_mul (exponentialRatio t M)),
      integral_add (integrable_const 1) (hU.const_mul t), integral_const_mul,
      integral_const_mul, hrem]
    simp
    unfold exponentialCoefficient
    ring
  rwa [he] at hs


end
end InformationUnification.SharpScalar
