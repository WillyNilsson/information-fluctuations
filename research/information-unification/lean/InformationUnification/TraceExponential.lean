import InformationUnification.Canonical
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Module

/-!
# Noncommutative derivatives of the actual matrix exponential

The exponential difference formula is proved by differentiating a product
of two scalar-parameter matrix exponentials. Its continuous difference
quotient gives the Duhamel directional derivative without assuming that
the two matrices commute.

This module does not assume or assert the BMV representation or the
entropy/canonical-variance inequality. It establishes actual analytic
interfaces needed for that further argument.
-/

namespace InformationUnification.TraceExponential

open Matrix Finset MeasureTheory Set Filter NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

def duhamel (H E : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ s : ℝ in 0..1, exp ((1-s) • H) * E * exp (s • H)

private theorem continuous_matrix_exp : Continuous (exp : Matrix n n ℂ → Matrix n n ℂ) :=
  continuous_iff_continuousAt.mpr (fun H => (exp_analytic (𝕂 := ℝ) H).continuousAt)

private theorem continuous_exp_smul (A : Matrix n n ℂ) :
    Continuous (fun s : ℝ => exp (s • A)) :=
  continuous_matrix_exp.comp (continuous_id.smul continuous_const)

private theorem continuous_sandwich (A E B : Matrix n n ℂ) :
    Continuous (fun s : ℝ => exp ((1-s) • A) * E * exp (s • B)) := by
  exact (((continuous_exp_smul A).comp (continuous_const.sub continuous_id)).mul
    continuous_const).mul (continuous_exp_smul B)

/-- Exact exponential difference formula for arbitrary complex matrices.
No commutation hypothesis is imposed. -/
theorem exp_sub_exp_eq_integral (A B : Matrix n n ℂ) :
    exp B-exp A = ∫ s : ℝ in 0..1,
      exp ((1-s) • A) * (B-A) * exp (s • B) := by
  have hd (s : ℝ) : HasDerivAt
      (fun t : ℝ => exp ((1-t) • A) * exp (t • B))
      (exp ((1-s) • A) * (B-A) * exp (s • B)) s := by
    have h₁ : HasDerivAt (fun t : ℝ => exp ((1-t) • A))
        (-(exp ((1-s) • A)*A)) s := by
      simpa only [Function.comp_def, zero_sub, neg_smul, one_smul] using
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (1-s)).scomp s
          ((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s))
    have h₂ := hasDerivAt_exp_smul_const' (𝕂 := ℝ) B s
    convert! h₁.mul h₂ using 1
    noncomm_ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) ((continuous_sandwich A (B-A) B).intervalIntegrable 0 1)
  simpa only [sub_self, zero_smul, exp_zero, one_mul, sub_zero, one_smul, mul_one]
    using hi.symm

/-- The factored difference quotient has a continuous extension through
zero. This is the matrix-valued extension, not only its trace. -/
theorem continuous_difference_integral (H E : Matrix n n ℂ) :
    Continuous (fun t : ℝ => ∫ s : ℝ in 0..1,
      exp ((1-s) • H) * E * exp (s • (H+t • E))) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      exp ((1-p.2) • H) * E * exp (p.2 • (H+p.1 • E))) := by
    apply Continuous.mul
    · exact (continuous_matrix_exp.comp ((continuous_const.sub continuous_snd).smul
        continuous_const)).mul continuous_const
    · exact continuous_matrix_exp.comp
        (continuous_snd.smul (continuous_const.add (continuous_fst.smul continuous_const)))
  have hh := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun t s : ℝ => exp ((1-s) • H) * E * exp (s • (H+t • E))) hc
    (isCompact_Icc : IsCompact (Icc (0:ℝ) 1))
  simpa only [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc] using hh

theorem exp_add_smul_sub (H E : Matrix n n ℂ) (t : ℝ) :
    exp (H+t • E)-exp H = t • (∫ s : ℝ in 0..1,
      exp ((1-s) • H) * E * exp (s • (H+t • E))) := by
  rw [exp_sub_exp_eq_integral H (H+t • E)]
  simp only [add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul,
    intervalIntegral.integral_smul]

/-- Duhamel's derivative formula for a matrix exponential along an
arbitrary affine matrix line. -/
theorem hasDerivAt_exp_affine_zero (H E : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => exp (H+t • E)) (duhamel H E) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht := ((continuous_difference_integral H E).continuousAt (x := 0)).tendsto
  have hc : Tendsto (fun t : ℝ => ∫ s : ℝ in 0..1,
      exp ((1-s) • H) * E * exp (s • (H+t • E))) (𝓝[≠] 0) (𝓝 (duhamel H E)) := by
    simpa only [zero_smul, add_zero, duhamel] using ht.mono_left nhdsWithin_le_nhds
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htn : t ≠ 0 := ht
  simp only [zero_add, zero_smul, add_zero, exp_add_smul_sub,
    inv_smul_smul₀ htn]

theorem hasDerivAt_exp_affine (H E : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp (H+u • E)) (duhamel (H+t • E) E) t := by
  have hh : HasDerivAt (fun u : ℝ => exp ((H+t • E)+u • E))
      (duhamel (H+t • E) E) (t-t) := by
    simpa only [sub_self] using hasDerivAt_exp_affine_zero (H+t • E) E
  convert! hh.comp_sub_const t t using 1
  funext u
  apply congrArg exp
  module

def traceReCLM : Matrix n n ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (((traceLinearMap n ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap)

omit [DecidableEq n] in
@[simp] theorem traceReCLM_apply (A : Matrix n n ℂ) : traceReCLM A = A.trace.re := rfl

def traceRightCLM (E : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℝ :=
  traceReCLM.comp ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip E)

@[simp] theorem traceRightCLM_apply (A E : Matrix n n ℂ) :
    traceRightCLM E A = (A*E).trace.re := rfl

private theorem exp_smul_mul_exp_smul (H : Matrix n n ℂ) (s : ℝ) :
    exp (s • H)*exp ((1-s) • H) = exp H := by
  rw [← Matrix.exp_add_of_commute _ _
    (((Commute.refl H).smul_left s).smul_right (1-s))]
  congr 1
  module

theorem trace_duhamel (H E : Matrix n n ℂ) :
    (duhamel H E).trace.re = (exp H*E).trace.re := by
  change traceReCLM (∫ s : ℝ in 0..1, exp ((1-s) • H)*E*exp (s • H)) = _
  rw [← traceReCLM.intervalIntegral_comp_comm
    ((continuous_sandwich H E H).intervalIntegrable 0 1)]
  have hh (s : ℝ) : traceReCLM (exp ((1-s) • H)*E*exp (s • H)) =
      (exp H*E).trace.re := by
    rw [traceReCLM_apply,Matrix.trace_mul_cycle,exp_smul_mul_exp_smul]
  simp_rw [hh]
  simp only [intervalIntegral.integral_const,sub_zero,one_smul]

def traceExp (H E : Matrix n n ℂ) (t : ℝ) : ℝ :=
  (exp (H+t • E)).trace.re

/-- The first derivative of the actual trace exponential, valid without
commutation. Cyclicity removes the Duhamel integral only at first order. -/
theorem hasDerivAt_traceExp (H E : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (traceExp H E) (exp (H+t • E)*E).trace.re t := by
  change HasDerivAt (fun u : ℝ => (exp (H+u • E)).trace.re)
    (exp (H+t • E)*E).trace.re t
  have hh := traceReCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_affine H E t)
  simpa only [Function.comp_def,traceReCLM_apply,trace_duhamel] using! hh

theorem deriv_traceExp (H E : Matrix n n ℂ) (t : ℝ) :
    deriv (traceExp H E) t = (exp (H+t • E)*E).trace.re :=
  (hasDerivAt_traceExp H E t).deriv

theorem exp_smul_eq_rpow {H : Matrix n n ℂ} (hH : H.IsHermitian) (s : ℝ) :
    exp (s • H) = (exp H)^s := by
  rw [Quantum.gibbs_rpow hH s]
  have hs : (s • H).IsHermitian := hH.smul (IsSelfAdjoint.all _)
  rw [← CFC.real_exp_eq_normedSpace_exp hs.isSelfAdjoint,
    ← cfc_smul_id (R := ℝ) s H]
  simp only [smul_eq_mul]
  rw [← cfc_comp' Real.exp (fun x : ℝ => s*x) H
      Real.continuous_exp.continuousOn (by fun_prop) hH.isSelfAdjoint]

/-- The second directional derivative is the actual Kubo--Mori integral,
not the ordinary equal-time second moment. -/
theorem trace_duhamel_mul_eq_form {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (E : Matrix n n ℂ) :
    (duhamel H E*E).trace.re = Canonical.form (exp H) E := by
  change traceRightCLM E (∫ s : ℝ in 0..1,
    exp ((1-s) • H)*E*exp (s • H)) = _
  rw [← (traceRightCLM E).intervalIntegral_comp_comm
    ((continuous_sandwich H E H).intervalIntegrable 0 1)]
  simp only [traceRightCLM_apply,exp_smul_eq_rpow hH,Canonical.form]

theorem hasDerivAt_deriv_traceExp_zero {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (E : Matrix n n ℂ) :
    HasDerivAt (deriv (traceExp H E)) (Canonical.form (exp H) E) 0 := by
  have hh := (traceRightCLM E).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exp_affine_zero H E)
  have hfun : deriv (traceExp H E) = fun t : ℝ => (exp (H+t • E)*E).trace.re :=
    funext (deriv_traceExp H E)
  rw [hfun]
  simpa only [Function.comp_def,traceRightCLM_apply,trace_duhamel_mul_eq_form hH] using hh


/-- The actual second trace derivative at every point of a Hermitian
matrix line. -/
theorem hasDerivAt_deriv_traceExp {H E : Matrix n n ℂ}
    (hH : H.IsHermitian) (hE : E.IsHermitian) (t : ℝ) :
    HasDerivAt (deriv (traceExp H E)) (Canonical.form (exp (H+t • E)) E) t := by
  have hh := (traceRightCLM E).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_affine H E t)
  have hfun : deriv (traceExp H E) = fun u : ℝ => (exp (H+u • E)*E).trace.re :=
    funext (deriv_traceExp H E)
  rw [hfun]
  have hHt : (H+t • E).IsHermitian := hH.add (hE.smul (IsSelfAdjoint.all _))
  simpa only [Function.comp_def,traceRightCLM_apply,trace_duhamel_mul_eq_form hHt] using hh

theorem duhamel_one (H : Matrix n n ℂ) :
    duhamel H (1 : Matrix n n ℂ) = exp H := by
  unfold duhamel
  have hh (s : ℝ) : exp ((1-s) • H)*1*exp (s • H) = exp H := by
    rw [mul_one,← Matrix.exp_add_of_commute _ _
      (((Commute.refl H).smul_left (1-s)).smul_right s)]
    congr 1
    module
  simp_rw [hh]
  simp only [intervalIntegral.integral_const,sub_zero,one_smul]

theorem duhamel_sub (H E F : Matrix n n ℂ) :
    duhamel H (E-F) = duhamel H E-duhamel H F := by
  unfold duhamel
  simp only [mul_sub,sub_mul]
  exact intervalIntegral.integral_sub
    ((continuous_sandwich H E H).intervalIntegrable 0 1)
    ((continuous_sandwich H F H).intervalIntegrable 0 1)

theorem duhamel_smul (H E : Matrix n n ℂ) (u : ℝ) :
    duhamel H (u • E) = u • duhamel H E := by
  simp only [duhamel,Matrix.mul_smul,Matrix.smul_mul,intervalIntegral.integral_smul]

/-- Centering the actual canonical form subtracts its squared mean when
the base matrix is normalized. This is derived from the matrix integral. -/
theorem form_sub_scalar_one {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (E : Matrix n n ℂ) (u : ℝ) :
    Canonical.form (exp H) (E-u • (1 : Matrix n n ℂ)) =
      Canonical.form (exp H) E-2*u*(exp H*E).trace.re+u^2*(exp H).trace.re := by
  rw [← trace_duhamel_mul_eq_form hH,duhamel_sub,duhamel_smul,duhamel_one]
  simp only [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,smul_smul,
    trace_sub,trace_smul,Complex.sub_re,Complex.real_smul,Complex.re_ofReal_mul]
  rw [trace_duhamel_mul_eq_form hH,trace_duhamel]
  ring

/-- For actual faithful states, the uncentered canonical curvature equals
canonical relative variance plus the squared relative entropy. -/
theorem form_logContrast {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef)
    (htrace : ρ.trace = 1) :
    Canonical.form ρ (CFC.log ρ-CFC.log σ) =
      Canonical.relativeCanonicalVariance ρ σ+(Quantum.relativeEntropy ρ σ)^2 := by
  have hH : (CFC.log ρ).IsHermitian := Canonical.logHermitian ρ
  have hh := form_sub_scalar_one hH (CFC.log ρ-CFC.log σ)
    (Quantum.relativeEntropy ρ σ)
  rw [CFC.exp_log ρ hρ.isStrictlyPositive,htrace] at hh
  change Canonical.relativeCanonicalVariance ρ σ =
    Canonical.form ρ (CFC.log ρ-CFC.log σ)-
      2*Quantum.relativeEntropy ρ σ*Quantum.relativeEntropy ρ σ+
        (Quantum.relativeEntropy ρ σ)^2*(1:ℂ).re at hh
  simp only [Complex.one_re] at hh
  linarith

end
end InformationUnification.TraceExponential
