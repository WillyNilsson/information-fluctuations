import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import InformationUnification.SharpScalar

/-!
# Actual matrix information spectra

Finite-dimensional Nussbaum–Szkoła spectral reduction for Hermitian logarithms.
The definitions below use actual matrices, Mathlib's spectral theorem and its
continuous functional calculus. No moment-identification hypothesis is assumed.

The spectral trace calculation follows the standard diagonalization argument;
the analogous QICLean implementation was inspected at
https://github.com/LionSR/QICLean/tree/f806e295e00dfeae30ab0c6610dbf9083333d3bc
(Apache-2.0, TNLean/QICLean contributors, 2026). This module is independently
assembled against this repository's locked Mathlib version and imports no
QICLean declarations.
-/

namespace InformationUnification.Quantum
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem spectral_cfc {H : Matrix n n ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    cfc f H = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) *
      star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- Squared eigenbasis overlaps. Zero overlaps are allowed. -/
def overlap {H K : Matrix n n ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (i j : n) : ℝ :=
  ‖((star (hH.eigenvectorUnitary : Matrix n n ℂ)) *
      (hK.eigenvectorUnitary : Matrix n n ℂ)) i j‖ ^ 2

theorem overlap_nonneg {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) (i j : n) : 0 ≤ overlap hH hK i j := sq_nonneg _

/-- Trace products are actual double spectral sums, for arbitrary functions
on the finite spectra. -/
theorem trace_cfc_product {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) (f g : ℝ → ℝ) :
    (cfc f H * cfc g K).trace.re =
      ∑ i, ∑ j, f (hH.eigenvalues i) * g (hK.eigenvalues j) * overlap hH hK i j := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let V : Matrix n n ℂ := hK.eigenvectorUnitary
  let W : Matrix n n ℂ := star U * V
  let A : Matrix n n ℂ := diagonal (fun i => (f (hH.eigenvalues i) : ℂ))
  let B : Matrix n n ℂ := diagonal (fun j => (g (hK.eigenvalues j) : ℂ))
  rw [spectral_cfc hH f, spectral_cfc hK g]
  change (U * A * star U * (V * B * star V)).trace.re = _
  have ht : (U * A * star U * (V * B * star V)).trace =
      (A * W * B * star W).trace := by
    calc
      _ = (U * (A * star U * (V * B * star V))).trace := by simp only [mul_assoc]
      _ = (A * star U * (V * B * star V) * U).trace := trace_mul_comm _ _
      _ = _ := by simp only [W, star_mul, star_star, mul_assoc]
  rw [ht]
  simp only [trace, Matrix.diag, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  simp only [A, B, mul_apply, diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte, star_apply]
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro j _
  have hr : (((f (hH.eigenvalues i) : ℂ) * W i j *
      (g (hK.eigenvalues j) : ℂ)) * star (W i j)) =
      ((f (hH.eigenvalues i) * g (hK.eigenvalues j) : ℝ) : ℂ) *
        (W i j * star (W i j)) := by push_cast; ring
  rw [hr, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

private theorem cfc_mul_finite {H : Matrix n n ℂ} (hH : H.IsHermitian) (f g : ℝ → ℝ) :
    cfc (fun x => f x * g x) H = cfc f H * cfc g H := by
  rw [hH.cfc_eq, hH.cfc_eq, hH.cfc_eq]
  have hd : (RCLike.ofReal ∘ (fun x => f x * g x) ∘ hH.eigenvalues) =
      (fun i => ((RCLike.ofReal : ℝ → ℂ) ∘ f ∘ hH.eigenvalues) i *
        ((RCLike.ofReal : ℝ → ℂ) ∘ g ∘ hH.eigenvalues) i) := by
    funext i
    simp [Function.comp_apply]
  simp only [Matrix.IsHermitian.cfc]
  rw [← map_mul, diagonal_mul_diagonal, hd]

private theorem cfc_id_matrix {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    cfc (fun x : ℝ => x) H = H := by
  exact cfc_id ℝ H hH.isSelfAdjoint

private theorem cfc_one_matrix {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    cfc (fun _ : ℝ => (1 : ℝ)) H = 1 := by
  exact cfc_const_one ℝ H hH.isSelfAdjoint

private theorem cfc_exp_matrix {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    cfc Real.exp H = NormedSpace.exp H :=
  CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint

private theorem exp_mul_self_cfc {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    cfc (fun x => Real.exp x * x) H = NormedSpace.exp H * H := by
  rw [cfc_mul_finite hH Real.exp (fun x => x), cfc_exp_matrix hH, cfc_id_matrix hH]

private theorem exp_mul_square_cfc {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    cfc (fun x => Real.exp x * x ^ 2) H = NormedSpace.exp H * H ^ 2 := by
  rw [cfc_mul_finite hH Real.exp (fun x => x ^ 2), cfc_exp_matrix hH]
  have hh : cfc (fun x : ℝ => x ^ 2) H = H ^ 2 := by
    simp only [pow_two]
    rw [cfc_mul_finite hH (fun x => x) (fun x => x), cfc_id_matrix hH]
  rw [hh]

/-- Nussbaum–Szkoła probabilities for Gibbs matrices with Hermitian logs. -/
def spectralWeight {H K : Matrix n n ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (ij : n × n) : ℝ :=
  Real.exp (hH.eigenvalues ij.1) * overlap hH hK ij.1 ij.2

/-- The information spectrum uses two eigenbases, rather than the eigenvalues
of the noncommuting difference H-K. -/
def spectralValue {H K : Matrix n n ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (ij : n × n) : ℝ := hH.eigenvalues ij.1 - hK.eigenvalues ij.2

theorem spectralWeight_nonneg {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) (ij : n × n) : 0 ≤ spectralWeight hH hK ij :=
  mul_nonneg (Real.exp_pos _).le (overlap_nonneg hH hK _ _)

theorem spectralWeight_sum {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) :
    ∑ ij, spectralWeight hH hK ij = (NormedSpace.exp H).trace.re := by
  have ht := trace_cfc_product hH hK Real.exp (fun _ => 1)
  rw [cfc_exp_matrix hH, cfc_one_matrix hK, mul_one] at ht
  simpa only [spectralWeight, Fintype.sum_prod_type, mul_one] using ht.symm

theorem spectral_likelihood_normalization {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) :
    ∑ ij, spectralWeight hH hK ij * Real.exp (-spectralValue hH hK ij) =
      (NormedSpace.exp K).trace.re := by
  have ht := trace_cfc_product hH hK (fun _ => 1) Real.exp
  rw [cfc_one_matrix hH, cfc_exp_matrix hK, one_mul] at ht
  rw [Fintype.sum_prod_type]
  rw [ht]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [spectralWeight, spectralValue, one_mul]
  have he : Real.exp (hH.eigenvalues i) *
      Real.exp (-(hH.eigenvalues i - hK.eigenvalues j)) = Real.exp (hK.eigenvalues j) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (hH.eigenvalues i) *
      Real.exp (-(hH.eigenvalues i - hK.eigenvalues j))) * overlap hH hK i j := by ring
    _ = _ := by rw [he]

/-- Exact first-moment correspondence for actual matrix logarithms. -/
theorem spectral_first_moment {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) :
    ∑ ij, spectralWeight hH hK ij * spectralValue hH hK ij =
      (NormedSpace.exp H * (H-K)).trace.re := by
  have h1 := trace_cfc_product hH hK (fun x => Real.exp x * x) (fun _ => 1)
  rw [exp_mul_self_cfc hH, cfc_one_matrix hK, mul_one] at h1
  have h2 := trace_cfc_product hH hK Real.exp (fun x => x)
  rw [cfc_exp_matrix hH, cfc_id_matrix hK] at h2
  rw [mul_sub, trace_sub, Complex.sub_re, h1, h2, Fintype.sum_prod_type, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [spectralWeight, spectralValue]
  ring

private theorem square_cfc {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    cfc (fun x : ℝ => x ^ 2) H = H ^ 2 := by
  simp only [pow_two]
  rw [cfc_mul_finite hH (fun x => x) (fun x => x), cfc_id_matrix hH]

private theorem exp_commute_self {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    NormedSpace.exp H * H = H * NormedSpace.exp H := by
  calc
    _ = cfc (fun x => Real.exp x * x) H := (exp_mul_self_cfc hH).symm
    _ = cfc (fun x => x * Real.exp x) H := by congr 1; funext x; ring
    _ = _ := by
      rw [cfc_mul_finite hH (fun x => x) Real.exp, cfc_id_matrix hH, cfc_exp_matrix hH]

/-- Exact second-moment correspondence. Noncommutativity is handled by
cyclicity of the trace and the fact that exp H commutes with H. -/
theorem spectral_second_moment {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) :
    ∑ ij, spectralWeight hH hK ij * spectralValue hH hK ij ^ 2 =
      (NormedSpace.exp H * (H-K)^2).trace.re := by
  have h1 := trace_cfc_product hH hK (fun x => Real.exp x * x^2) (fun _ => 1)
  rw [exp_mul_square_cfc hH, cfc_one_matrix hK, mul_one, pow_two, ← mul_assoc] at h1
  have h2 := trace_cfc_product hH hK (fun x => Real.exp x * x) (fun x => x)
  rw [exp_mul_self_cfc hH, cfc_id_matrix hK] at h2
  have h3 := trace_cfc_product hH hK Real.exp (fun x => x^2)
  rw [cfc_exp_matrix hH, square_cfc hK, pow_two, ← mul_assoc] at h3
  have hc : (NormedSpace.exp H * K * H).trace =
      (NormedSpace.exp H * H * K).trace := by
    rw [trace_mul_cycle, ← exp_commute_self hH]
  have he : NormedSpace.exp H * (H-K)^2 =
      NormedSpace.exp H * H * H - NormedSpace.exp H * H * K -
      NormedSpace.exp H * K * H + NormedSpace.exp H * K * K := by noncomm_ring
  rw [he, trace_add, trace_sub, trace_sub, hc,
    Complex.add_re, Complex.sub_re, Complex.sub_re, h1, h2, h3,
    Fintype.sum_prod_type, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [spectralWeight, spectralValue]
  ring

/-- The mean is the usual quantum relative entropy for these Gibbs states. -/
def mean (H K : Matrix n n ℂ) : ℝ := (NormedSpace.exp H * (H-K)).trace.re

/-- Ordinary information variance, with the quantum second moment. -/
def variance (H K : Matrix n n ℂ) : ℝ :=
  (NormedSpace.exp H * (H-K)^2).trace.re - mean H K ^ 2

theorem mean_eq_trace_log {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) :
    mean H K = (NormedSpace.exp H *
      (CFC.log (NormedSpace.exp H)-CFC.log (NormedSpace.exp K))).trace.re := by
  rw [CFC.log_exp H hH.isSelfAdjoint, CFC.log_exp K hK.isSelfAdjoint]
  rfl

theorem variance_eq_trace_log {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) :
    variance H K = (NormedSpace.exp H *
      (CFC.log (NormedSpace.exp H)-CFC.log (NormedSpace.exp K))^2).trace.re -
        mean H K ^ 2 := by
  rw [CFC.log_exp H hH.isSelfAdjoint, CFC.log_exp K hK.isSelfAdjoint]
  rfl

/-- Gibbs matrices are faithful, so the trace-log identities describe actual
finite-dimensional quantum states when their traces equal one. -/
theorem gibbs_posDef {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (NormedSpace.exp H).PosDef := by
  have hn : 0 ≤ NormedSpace.exp H := hH.isSelfAdjoint.exp_nonneg
  exact (Matrix.nonneg_iff_posSemidef.mp hn).posDef_iff_isUnit.mpr (Matrix.isUnit_exp H)

/-- The variance definition equals the ordinary centered trace expression. -/
theorem variance_eq_centered_trace (H K : Matrix n n ℂ)
    (htrace : (NormedSpace.exp H).trace.re = 1) :
    variance H K = (NormedSpace.exp H *
      (H-K-(mean H K) • (1 : Matrix n n ℂ))^2).trace.re := by
  simp only [pow_two, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, one_mul, smul_smul, trace_sub, trace_smul, Complex.sub_re,
    Complex.real_smul, Complex.re_ofReal_mul, htrace]
  unfold variance mean
  simp only [pow_two, sub_mul, mul_sub, trace_sub, Complex.sub_re]
  ring

/-- The sharp scalar coefficient controls the ordinary quantum variance
when the two-basis information spectrum has a known upper bound. -/
theorem spectral_variance_bound {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) (R : ℝ)
    (htraceH : (NormedSpace.exp H).trace.re = 1)
    (htraceK : (NormedSpace.exp K).trace.re = 1)
    (hupper : ∀ i j, hH.eigenvalues i - hK.eigenvalues j ≤ R) :
    variance H K ≤ SharpScalar.coefficient R * mean H K - mean H K ^ 2 := by
  have hs := SharpScalar.sharp_second_moment_bound
    (spectralWeight hH hK) (spectralValue hH hK) R
    (spectralWeight_nonneg hH hK)
    ((spectralWeight_sum hH hK).trans htraceH)
    ((spectral_likelihood_normalization hH hK).trans htraceK)
    (fun ij => hupper ij.1 ij.2)
  rw [spectral_second_moment hH hK, spectral_first_moment hH hK] at hs
  exact sub_le_sub_right hs (mean H K ^ 2)

/-- An operator upper bound on the log perturbation, combined with a bound
on the background log spectrum, bounds the two-basis information spectrum.
Only ordinary Loewner order and the actual spectral theorem are used. -/
theorem spectral_upper_of_resource_bounds {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a B M : ℝ)
    (hlower : algebraMap ℝ (Matrix n n ℂ) a ≤ H)
    (hupper : H ≤ algebraMap ℝ (Matrix n n ℂ) (a+B))
    (hcontrast : H-K ≤ algebraMap ℝ (Matrix n n ℂ) M) :
    ∀ i j, hH.eigenvalues i - hK.eigenvalues j ≤ B+M := by
  have hk1 : H - algebraMap ℝ (Matrix n n ℂ) M ≤ K := sub_le_comm.mp hcontrast
  have hk2 := sub_le_sub_right hlower (algebraMap ℝ (Matrix n n ℂ) M)
  rw [← map_sub] at hk2
  have hk : algebraMap ℝ (Matrix n n ℂ) (a-M) ≤ K := hk2.trans hk1
  have hhi := (le_algebraMap_iff_spectrum_le hH.isSelfAdjoint).mp hupper
  have hkj := (algebraMap_le_iff_le_spectrum hK.isSelfAdjoint).mp hk
  intro i j
  have hi := hhi _ (hH.eigenvalues_mem_spectrum_real i)
  have hj := hkj _ (hK.eigenvalues_mem_spectrum_real j)
  linarith

/-- **BMV-free quantum resource theorem.** For any finite-dimensional,
faithful Gibbs pair with trace one, a background log interval of width B and
the physical operator bound H-K≤M I imply V≤κ(B+M) D-D². All quantum-to-
classical steps are proved above, and κ is the verified sharp scalar factor. -/
theorem physical_variance_bound {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) (a B M : ℝ)
    (htraceH : (NormedSpace.exp H).trace = 1)
    (htraceK : (NormedSpace.exp K).trace = 1)
    (hlower : algebraMap ℝ (Matrix n n ℂ) a ≤ H)
    (hupper : H ≤ algebraMap ℝ (Matrix n n ℂ) (a+B))
    (hcontrast : H-K ≤ algebraMap ℝ (Matrix n n ℂ) M) :
    variance H K ≤ SharpScalar.coefficient (B+M) * mean H K - mean H K ^ 2 := by
  apply spectral_variance_bound hH hK (B+M)
  · simp [htraceH]
  · simp [htraceK]
  · exact spectral_upper_of_resource_bounds hH hK a B M hlower hupper hcontrast

/-- Umegaki relative entropy on faithful states, in its actual trace-log form. -/
def relativeEntropy (ρ σ : Matrix n n ℂ) : ℝ :=
  (ρ * (CFC.log ρ-CFC.log σ)).trace.re

/-- Ordinary relative information variance on faithful states. -/
def relativeVariance (ρ σ : Matrix n n ℂ) : ℝ :=
  (ρ * (CFC.log ρ-CFC.log σ)^2).trace.re - relativeEntropy ρ σ ^ 2

/-- Direct state formulation: no logarithm matrices or spectral data need
be supplied separately. Faithfulness and the physical operator bounds are
the only matrix hypotheses. -/
theorem faithful_state_variance_bound {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (a B M : ℝ)
    (htraceρ : ρ.trace = 1) (htraceσ : σ.trace = 1)
    (hlower : algebraMap ℝ (Matrix n n ℂ) a ≤ CFC.log ρ)
    (hupper : CFC.log ρ ≤ algebraMap ℝ (Matrix n n ℂ) (a+B))
    (hcontrast : CFC.log ρ-CFC.log σ ≤ algebraMap ℝ (Matrix n n ℂ) M) :
    relativeVariance ρ σ ≤
      SharpScalar.coefficient (B+M) * relativeEntropy ρ σ - relativeEntropy ρ σ ^ 2 := by
  have heρ : NormedSpace.exp (CFC.log ρ) = ρ := CFC.exp_log ρ hρ.isStrictlyPositive
  have heσ : NormedSpace.exp (CFC.log σ) = σ := CFC.exp_log σ hσ.isStrictlyPositive
  have hH : (CFC.log ρ).IsHermitian := IsSelfAdjoint.log.isHermitian
  have hK : (CFC.log σ).IsHermitian := IsSelfAdjoint.log.isHermitian
  have htρ : (NormedSpace.exp (CFC.log ρ)).trace = 1 := by rw [heρ, htraceρ]
  have htσ : (NormedSpace.exp (CFC.log σ)).trace = 1 := by rw [heσ, htraceσ]
  simpa only [variance, mean, heρ, relativeVariance, relativeEntropy] using
    physical_variance_bound hH hK a B M htρ htσ hlower hupper hcontrast

/-- The Gibbs matrix real powers agree with the exponential of its spectral
logarithms, including negative powers because every eigenvalue is positive. -/
theorem gibbs_rpow {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (NormedSpace.exp H)^t = cfc (fun x => Real.exp (t*x)) H := by
  rw [CFC.rpow_eq_cfc_real (gibbs_posDef hH).posSemidef.nonneg,
    ← cfc_exp_matrix hH, ← cfc_comp' (fun x : ℝ => x^t) Real.exp H
      ((H.finite_real_spectrum.image Real.exp).continuousOn _) Real.continuous_exp.continuousOn
      hH.isSelfAdjoint]
  congr 1
  funext x
  rw [← Real.exp_mul, mul_comm]

/-- Actual Petz power moments are exponential moments of the two-basis
information spectrum, for every real order parameter t. -/
theorem petz_moment_eq_spectral {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) (t : ℝ) :
    (((NormedSpace.exp H)^(1+t)) * ((NormedSpace.exp K)^(-t))).trace.re =
      ∑ ij, spectralWeight hH hK ij * Real.exp (t*spectralValue hH hK ij) := by
  rw [gibbs_rpow hH (1+t), gibbs_rpow hK (-t), trace_cfc_product hH hK,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [spectralWeight, spectralValue]
  have he : Real.exp ((1+t)*hH.eigenvalues i) * Real.exp (-t*hK.eigenvalues j) =
      Real.exp (hH.eigenvalues i) * Real.exp (t*(hH.eigenvalues i-hK.eigenvalues j)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

/-- All Petz moments above order one, including orders above two. This is
an algebraic spectral moment bound, not a data-processing assertion. -/
theorem spectral_petz_moment_bound {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) (t R : ℝ) (ht : 0 ≤ t)
    (htraceH : (NormedSpace.exp H).trace.re = 1)
    (htraceK : (NormedSpace.exp K).trace.re = 1)
    (hupper : ∀ i j, hH.eigenvalues i - hK.eigenvalues j ≤ R) :
    (((NormedSpace.exp H)^(1+t)) * ((NormedSpace.exp K)^(-t))).trace.re ≤
      1 + SharpScalar.exponentialCoefficient t R * mean H K := by
  rw [petz_moment_eq_spectral hH hK t]
  have hs := SharpScalar.sharp_positive_exponential_moment_bound
    (spectralWeight hH hK) (spectralValue hH hK) t R ht
    (spectralWeight_nonneg hH hK)
    ((spectralWeight_sum hH hK).trans htraceH)
    ((spectral_likelihood_normalization hH hK).trans htraceK)
    (fun ij => hupper ij.1 ij.2)
  rw [spectral_first_moment hH hK] at hs
  exact hs

/-- Direct faithful-state, all-positive-order resource theorem. -/
theorem faithful_state_petz_moment_bound {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (a B M t : ℝ) (ht : 0 ≤ t)
    (htraceρ : ρ.trace = 1) (htraceσ : σ.trace = 1)
    (hlower : algebraMap ℝ (Matrix n n ℂ) a ≤ CFC.log ρ)
    (hupper : CFC.log ρ ≤ algebraMap ℝ (Matrix n n ℂ) (a+B))
    (hcontrast : CFC.log ρ-CFC.log σ ≤ algebraMap ℝ (Matrix n n ℂ) M) :
    (ρ^(1+t) * σ^(-t)).trace.re ≤
      1 + SharpScalar.exponentialCoefficient t (B+M) * relativeEntropy ρ σ := by
  have heρ : NormedSpace.exp (CFC.log ρ) = ρ := CFC.exp_log ρ hρ.isStrictlyPositive
  have heσ : NormedSpace.exp (CFC.log σ) = σ := CFC.exp_log σ hσ.isStrictlyPositive
  have hH : (CFC.log ρ).IsHermitian := IsSelfAdjoint.log.isHermitian
  have hK : (CFC.log σ).IsHermitian := IsSelfAdjoint.log.isHermitian
  have htρ : (NormedSpace.exp (CFC.log ρ)).trace.re = 1 := by rw [heρ, htraceρ]; rfl
  have htσ : (NormedSpace.exp (CFC.log σ)).trace.re = 1 := by rw [heσ, htraceσ]; rfl
  have hb := spectral_petz_moment_bound hH hK t (B+M) ht htρ htσ
    (spectral_upper_of_resource_bounds hH hK a B M hlower hupper hcontrast)
  simpa only [mean, heρ, heσ, relativeEntropy] using hb

end
end InformationUnification.Quantum
