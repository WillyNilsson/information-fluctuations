import InformationUnification.TraceExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Dimension-independent local control of canonical curvature

The matrix norm in this module is the Euclidean operator norm. The
canonical form is compared through Loewner order and the actual operator
monotonicity of fractional powers, without a BMV representation.
-/

namespace InformationUnification.LocalCanonical
open Matrix Finset MeasureTheory Set Filter NormedSpace
open TraceExponential
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace of a product of positive semidefinite matrices is nonnegative,
although the product need not itself be Hermitian. -/
theorem trace_product_nonnegative {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A*B).trace.re := by
  have hh := Quantum.trace_cfc_product hA.isHermitian hB.isHermitian
    (fun x : ℝ => x) (fun x : ℝ => x)
  have hiA : cfc (fun x : ℝ => x) A = A := cfc_id ℝ A hA.isHermitian.isSelfAdjoint
  have hiB : cfc (fun x : ℝ => x) B = B := cfc_id ℝ B hB.isHermitian.isSelfAdjoint
  rw [hiA,hiB] at hh
  rw [hh]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j))
      (Quantum.overlap_nonneg _ _ _ _)

theorem trace_product_mono_left {A B C : Matrix n n ℂ}
    (hC : C.PosSemidef) (hAB : A ≤ B) :
    (A*C).trace.re ≤ (B*C).trace.re := by
  have hh := trace_product_nonnegative ((sub_nonneg.mpr hAB).posSemidef) hC
  simpa only [sub_mul,trace_sub,Complex.sub_re,sub_nonneg] using hh

/-- Each positive factor in the quadratic sandwich can be increased in
Loewner order without decreasing its real trace. -/
theorem trace_sandwich_mono {A₁ A₂ B₁ B₂ E : Matrix n n ℂ}
    (hA₂ : A₂.PosSemidef) (hB₁ : B₁.PosSemidef) (hE : E.IsHermitian)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    (A₁*E*B₁*E).trace.re ≤ (A₂*E*B₂*E).trace.re := by
  have hEB : (E*B₁*E).PosSemidef := by
    simpa only [hE.eq] using hB₁.conjTranspose_mul_mul_same E
  have hEA : (E*A₂*E).PosSemidef := by
    simpa only [hE.eq] using hA₂.conjTranspose_mul_mul_same E
  have h₁ := trace_product_mono_left hEB hA
  have h₂ := trace_product_mono_left hEA hB
  simp only [← mul_assoc] at h₁ h₂
  have hc (B : Matrix n n ℂ) : (B*E*A₂*E).trace = (A₂*E*B*E).trace := by
    calc
      _ = ((B*E)*(A₂*E)).trace := by simp only [mul_assoc]
      _ = ((A₂*E)*(B*E)).trace := trace_mul_comm _ _
      _ = _ := by simp only [mul_assoc]
  rw [hc B₁,hc B₂] at h₂
  exact h₁.trans h₂

private theorem continuous_form_integrand {ρ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (E : Matrix n n ℂ) :
    Continuous (fun t : ℝ => (ρ^(1-t)*E*ρ^t*E).trace.re) := by
  have hH : (CFC.log ρ).IsHermitian := Canonical.logHermitian ρ
  have he : exp (CFC.log ρ) = ρ := CFC.exp_log ρ hρ.isStrictlyPositive
  have hc : Continuous (exp : Matrix n n ℂ → Matrix n n ℂ) :=
    continuous_iff_continuousAt.mpr (fun H => (exp_analytic (𝕂 := ℝ) H).continuousAt)
  have hs : Continuous (fun t : ℝ =>
      exp ((1-t) • CFC.log ρ)*E*exp (t • CFC.log ρ)*E) :=
    (((hc.comp ((continuous_const.sub continuous_id).smul continuous_const)).mul
      continuous_const).mul (hc.comp (continuous_id.smul continuous_const))).mul
        continuous_const
  have ht := traceReCLM.continuous.comp hs
  simpa only [Function.comp_def,traceReCLM_apply,exp_smul_eq_rpow hH,he] using ht

/-- The actual canonical quadratic form is monotone in its positive
matrix argument. The observable need not commute with either state. -/
theorem form_mono {ρ σ E : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hE : E.IsHermitian) (hle : ρ ≤ σ) :
    Canonical.form ρ E ≤ Canonical.form σ E := by
  apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    ((continuous_form_integrand hρ E).intervalIntegrable 0 1)
    ((continuous_form_integrand hσ E).intervalIntegrable 0 1)
  intro t ht
  exact trace_sandwich_mono CFC.rpow_nonneg.posSemidef CFC.rpow_nonneg.posSemidef hE
    (CFC.rpow_le_rpow ⟨by linarith [ht.2],by linarith [ht.1]⟩ hle)
    (CFC.rpow_le_rpow ht hle)

/-- The exponential norm bound uses the Euclidean operator norm and a
spectral upper bound; it has no dimension factor. -/
theorem norm_exp_smul_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (M s : ℝ) (hs : 0 ≤ s)
    (hupper : H ≤ algebraMap ℝ (Matrix n n ℂ) M) :
    ‖exp (s • H)‖ ≤ Real.exp (s*M) := by
  rw [exp_smul_eq_rpow hH,Quantum.gibbs_rpow hH s]
  apply norm_cfc_le (le_of_lt (Real.exp_pos _))
  intro x hx
  simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((le_algebraMap_iff_spectrum_le hH.isSelfAdjoint).mp hupper x hx) hs)

/-- Operator-norm Lipschitz estimate obtained from the exact Duhamel
formula. It applies to arbitrary Hermitian matrices with a common upper
spectral bound. -/
theorem norm_exp_sub_exp_le {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (M δ : ℝ)
    (hHupper : H ≤ algebraMap ℝ (Matrix n n ℂ) M)
    (hKupper : K ≤ algebraMap ℝ (Matrix n n ℂ) M)
    (hdiff : ‖K-H‖ ≤ δ) :
    ‖exp K-exp H‖ ≤ δ*Real.exp M := by
  rw [exp_sub_exp_eq_integral]
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hdiff
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := δ*Real.exp M)
    (f := fun s : ℝ => exp ((1-s) • H)*(K-H)*exp (s • K)) (by
      intro s hs
      have hsi : s ∈ Ioc (0:ℝ) 1 := by
        simpa only [uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using hs
      have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hsi.1.le,hsi.2⟩
      calc
        ‖exp ((1-s) • H)*(K-H)*exp (s • K)‖
          ≤ (‖exp ((1-s) • H)‖*‖K-H‖)*‖exp (s • K)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (Real.exp ((1-s)*M)*δ)*Real.exp (s*M) :=
          mul_le_mul (mul_le_mul (norm_exp_smul_le hH M (1-s) (by linarith [hs'.2]) hHupper)
            hdiff (norm_nonneg _) (le_of_lt (Real.exp_pos _)))
            (norm_exp_smul_le hK M s hs'.1 hKupper)
            (norm_nonneg _) (mul_nonneg (le_of_lt (Real.exp_pos _)) hδ)
        _ = δ*(Real.exp ((1-s)*M)*Real.exp (s*M)) := by ring
        _ = δ*Real.exp M := by
          rw [← Real.exp_add]
          congr 2
          ring)
  simpa only [sub_zero,abs_one,mul_one] using hh


/-- Scalar shifts of a matrix logarithm scale its actual exponential. -/
theorem exp_add_scalar_one (H : Matrix n n ℂ) (a : ℝ) :
    exp (H+a • (1 : Matrix n n ℂ)) = Real.exp a • exp H := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right H).smul_right a),
    ← Algebra.algebraMap_eq_smul_one,
    ← NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Matrix n n ℂ),
    ← Real.exp_eq_exp_ℝ,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,mul_one]

/-- Homogeneity of canonical curvature under scalar shifts, with its
actual matrix-power integral on both sides. -/
theorem form_exp_shift {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (E : Matrix n n ℂ) (a : ℝ) :
    Canonical.form (exp (H+a • (1 : Matrix n n ℂ))) E =
      Real.exp a*Canonical.form (exp H) E := by
  have hS : (H+a • (1 : Matrix n n ℂ)).IsHermitian :=
    hH.add (isHermitian_one.smul (IsSelfAdjoint.all _))
  have he (u : ℝ) : exp (u • (H+a • (1 : Matrix n n ℂ))) =
      Real.exp (u*a) • exp (u • H) := by
    rw [smul_add,smul_smul,exp_add_scalar_one]
  have hi (t : ℝ) :
      ((exp (H+a • (1 : Matrix n n ℂ)))^(1-t)*E*
        (exp (H+a • (1 : Matrix n n ℂ)))^t*E).trace.re =
      Real.exp a*((exp H)^(1-t)*E*(exp H)^t*E).trace.re := by
    rw [← exp_smul_eq_rpow hS (1-t),← exp_smul_eq_rpow hS t,he,he,
      ← exp_smul_eq_rpow hH (1-t),← exp_smul_eq_rpow hH t]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,
      Complex.real_smul,Complex.re_ofReal_mul]
    rw [← Real.exp_add]
    congr 2
    ring
  unfold Canonical.form
  simp_rw [hi]
  exact intervalIntegral.integral_const_mul _ _

/-- Identity is below the exponential of a positive semidefinite matrix;
this is a scalar CFC comparison, not operator monotonicity of exp. -/
theorem one_le_exp {H : Matrix n n ℂ} (hH : H.IsHermitian) (hpos : 0 ≤ H) :
    (1 : Matrix n n ℂ) ≤ exp H := by
  rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
  apply one_le_cfc Real.exp H
  intro x hx
  have hx0 := (algebraMap_le_iff_le_spectrum hH.isSelfAdjoint).mp
    (show algebraMap ℝ (Matrix n n ℂ) 0 ≤ H by simpa using hpos) x hx
  exact Real.one_le_exp hx0

/-- A norm perturbation of a matrix above identity gives a multiplicative
Loewner lower bound. The norm is the C*-operator norm. -/
theorem scaled_le_of_norm_sub_le {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAone : 1 ≤ A)
    (ε : ℝ) (hε : 0 ≤ ε) (hdiff : ‖B-A‖ ≤ ε) :
    (1-ε) • A ≤ B := by
  have hlo : -(algebraMap ℝ (Matrix n n ℂ) ε) ≤ B-A :=
    (neg_le_neg (algebraMap_mono (Matrix n n ℂ) hdiff)).trans
      (hB.sub hA).isSelfAdjoint.neg_algebraMap_norm_le_self
  have hsc : ε • (1 : Matrix n n ℂ) ≤ ε • A :=
    smul_le_smul_of_nonneg_left hAone hε
  rw [Algebra.algebraMap_eq_smul_one] at hlo
  have hh : A-ε • A ≤ A-ε • (1 : Matrix n n ℂ) := sub_le_sub_left hsc A
  have hBA : A-ε • (1 : Matrix n n ℂ) ≤ B := by
    simpa only [sub_eq_add_neg,add_comm] using le_sub_iff_add_le.mp hlo
  calc
    (1-ε) • A = A-ε • A := by module
    _ ≤ A-ε • (1 : Matrix n n ℂ) := hh
    _ ≤ B := hBA

/-- Local curvature comparison for actual matrix exponentials. Its factor
approaches one uniformly over matrix dimension as the perturbation tends
to zero, at a fixed background spectral upper bound. -/
theorem form_exp_ge_of_norm_sub_le {H K E : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hE : E.IsHermitian)
    (M δ : ℝ) (hHpos : 0 ≤ H)
    (hHupper : H ≤ algebraMap ℝ (Matrix n n ℂ) M)
    (hKupper : K ≤ algebraMap ℝ (Matrix n n ℂ) M)
    (hdiff : ‖K-H‖ ≤ δ) (hsmall : δ*Real.exp M < 1) :
    (1-δ*Real.exp M)*Canonical.form (exp H) E ≤ Canonical.form (exp K) E := by
  let ε := δ*Real.exp M
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hdiff
  have hε : 0 ≤ ε := mul_nonneg hδ (Real.exp_pos M).le
  have hc : 0 < 1-ε := by dsimp [ε]; linarith
  have hpert := norm_exp_sub_exp_le hH hK M δ hHupper hKupper hdiff
  have hlo := scaled_le_of_norm_sub_le (Quantum.gibbs_posDef hH).isHermitian
    (Quantum.gibbs_posDef hK).isHermitian (one_le_exp hH hHpos) ε hε hpert
  let S := H+Real.log (1-ε) • (1 : Matrix n n ℂ)
  have hS : S.IsHermitian := hH.add (isHermitian_one.smul (IsSelfAdjoint.all _))
  have heS : exp S = (1-ε) • exp H := by
    change exp (H+Real.log (1-ε) • (1 : Matrix n n ℂ)) = _
    rw [exp_add_scalar_one,Real.exp_log hc]
  have hf := form_mono (Quantum.gibbs_posDef hS) (Quantum.gibbs_posDef hK) hE
    (show exp S ≤ exp K by rw [heS]; exact hlo)
  change Canonical.form (exp (H+Real.log (1-ε) • (1 : Matrix n n ℂ))) E ≤ _ at hf
  rw [form_exp_shift hH E,Real.exp_log hc] at hf
  exact hf


/-- Continuity of the actual canonical curvature along a Hermitian matrix
line follows from a joint continuous Duhamel integrand. -/
theorem continuous_form_exp_affine {H E : Matrix n n ℂ}
    (hH : H.IsHermitian) (hE : E.IsHermitian) (A : Matrix n n ℂ) :
    Continuous (fun t : ℝ => Canonical.form (exp (H+t • E)) A) := by
  have hce : Continuous (exp : Matrix n n ℂ → Matrix n n ℂ) :=
    continuous_iff_continuousAt.mpr (fun H => (exp_analytic (𝕂 := ℝ) H).continuousAt)
  have hc : Continuous (fun p : ℝ × ℝ =>
      exp ((1-p.2) • (H+p.1 • E))*A*exp (p.2 • (H+p.1 • E))) := by
    have hb : Continuous (fun p : ℝ × ℝ => H+p.1 • E) :=
      continuous_const.add (continuous_fst.smul continuous_const)
    exact ((hce.comp ((continuous_const.sub continuous_snd).smul hb)).mul
      continuous_const).mul (hce.comp (continuous_snd.smul hb))
  have hi := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun t s : ℝ => exp ((1-s) • (H+t • E))*A*exp (s • (H+t • E))) hc
    (isCompact_Icc : IsCompact (Icc (0:ℝ) 1))
  have hd : Continuous (fun t : ℝ => duhamel (H+t • E) A) := by
    simpa only [duhamel,intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
      integral_Icc_eq_integral_Ioc] using hi
  have ht := (traceRightCLM A).continuous.comp hd
  convert! ht using 1
  funext t
  exact (trace_duhamel_mul_eq_form
    (hH.add (hE.smul (IsSelfAdjoint.all _))) A).symm

/-- Exact second-order remainder for the actual trace exponential, with
the canonical quadratic form as its integrand. -/
theorem traceExp_remainder {H E : Matrix n n ℂ}
    (hH : H.IsHermitian) (hE : E.IsHermitian) :
    traceExp H E 1-traceExp H E 0-deriv (traceExp H E) 0 =
      ∫ t : ℝ in 0..1, (1-t)*Canonical.form (exp (H+t • E)) E := by
  have hd (t : ℝ) : HasDerivAt
      (fun u : ℝ => (1-u)*deriv (traceExp H E) u+traceExp H E u)
      ((1-t)*Canonical.form (exp (H+t • E)) E) t := by
    have hh := (((hasDerivAt_id t).const_sub 1).mul
      (hasDerivAt_deriv_traceExp hH hE t)).add (hasDerivAt_traceExp H E t)
    convert! hh using 1
    rw [deriv_traceExp]
    simp only [id_eq]
    ring
  have hc : Continuous (fun t : ℝ => (1-t)*Canonical.form (exp (H+t • E)) E) :=
    (continuous_const.sub continuous_id).mul (continuous_form_exp_affine hH hE E)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 1)
  simp only [sub_self,zero_mul,zero_add,sub_zero,one_mul] at hh
  linarith

/-- Scalar integration of a constant curvature lower bound. -/
theorem traceExp_remainder_ge {H E : Matrix n n ℂ}
    (hH : H.IsHermitian) (hE : E.IsHermitian) (C : ℝ)
    (hlower : ∀ t ∈ Icc (0:ℝ) 1, C ≤ Canonical.form (exp (H+t • E)) E) :
    C/2 ≤ traceExp H E 1-traceExp H E 0-deriv (traceExp H E) 0 := by
  rw [traceExp_remainder hH hE]
  have hc : Continuous (fun t : ℝ => (1-t)*Canonical.form (exp (H+t • E)) E) :=
    (continuous_const.sub continuous_id).mul (continuous_form_exp_affine hH hE E)
  have hs := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    ((show Continuous (fun t : ℝ => (1-t)*C) by fun_prop).intervalIntegrable 0 1)
    (hc.intervalIntegrable 0 1)
    (fun t ht => mul_le_mul_of_nonneg_left (hlower t ht) (by linarith [ht.2]))
  have hval : (∫ t : ℝ in 0..1, (1-t)*C) = C/2 := by
    have hd (t : ℝ) : HasDerivAt (fun u : ℝ => (u-u^2/2)*C) ((1-t)*C) t := by
      convert! (((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)).mul_const C) using 1
      simp only [id_eq]
      ring
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((show Continuous (fun t : ℝ => (1-t)*C) by fun_prop).intervalIntegrable 0 1)
    convert hh using 1
    norm_num
    ring
  rwa [hval] at hs

/-- A dimension-independent second-order trace-exponential estimate. It is
valid at every matrix size and uses no positivity representation theorem. -/
theorem traceExp_local_remainder {H E : Matrix n n ℂ}
    (hH : H.IsHermitian) (hE : E.IsHermitian) (B δ : ℝ)
    (hHpos : 0 ≤ H) (hHupper : H ≤ algebraMap ℝ (Matrix n n ℂ) B)
    (hEbound : ‖E‖ ≤ δ) (hsmall : δ*Real.exp (B+δ) < 1) :
    (1-δ*Real.exp (B+δ))*Canonical.form (exp H) E/2 ≤
      traceExp H E 1-traceExp H E 0-deriv (traceExp H E) 0 := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hEbound
  have hHupper' : H ≤ algebraMap ℝ (Matrix n n ℂ) (B+δ) :=
    hHupper.trans (algebraMap_mono (Matrix n n ℂ) (by linarith))
  apply traceExp_remainder_ge hH hE
  intro t ht
  have hT : (H+t • E).IsHermitian := hH.add (hE.smul (IsSelfAdjoint.all _))
  have hdiff : ‖(H+t • E)-H‖ ≤ δ := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left hEbound ht.1).trans
      (by nlinarith [ht.2])
  have hEU : t • E ≤ algebraMap ℝ (Matrix n n ℂ) δ :=
    (hE.smul (IsSelfAdjoint.all _)).isSelfAdjoint.le_algebraMap_norm_self.trans
      (algebraMap_mono (Matrix n n ℂ) (by simpa only [add_sub_cancel_left] using hdiff))
  have hTU : H+t • E ≤ algebraMap ℝ (Matrix n n ℂ) (B+δ) := by
    simpa only [map_add] using add_le_add hHupper hEU
  exact form_exp_ge_of_norm_sub_le hH hT hE (B+δ) δ hHpos hHupper' hTU hdiff hsmall


/-- Normalization turns a logarithmic oscillation bound into a bound in
the actual Euclidean operator norm. -/
theorem norm_logContrast_le {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (htρ : ρ.trace = 1) (htσ : σ.trace = 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hosc : Oscillation.HasLogOscillationBound ρ σ δ) :
    ‖CFC.log ρ-CFC.log σ‖ ≤ δ := by
  obtain ⟨b,hlo,hhi⟩ := hosc
  have hz := Oscillation.log_contrast_interval_contains_zero hρ hσ htρ htσ b δ hlo hhi
  have hL : (CFC.log ρ-CFC.log σ).IsHermitian :=
    (Canonical.logHermitian ρ).sub (Canonical.logHermitian σ)
  have hid : cfc (fun x : ℝ => x) (CFC.log ρ-CFC.log σ) = CFC.log ρ-CFC.log σ :=
    cfc_id ℝ _ hL.isSelfAdjoint
  rw [← hid]
  apply norm_cfc_le hδ
  intro x hx
  have hl := (algebraMap_le_iff_le_spectrum hL.isSelfAdjoint).mp hlo x hx
  have hu := (le_algebraMap_iff_spectrum_le hL.isSelfAdjoint).mp hhi x hx
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hz.2],by linarith [hz.1]⟩

theorem form_neg (ρ E : Matrix n n ℂ) : Canonical.form ρ (-E) = Canonical.form ρ E := by
  simp only [Canonical.form,mul_neg,neg_mul,neg_neg]

/-- Actual normalized-state entropy/canonical-curvature control in a
small contrast neighborhood. The coefficient is dimension independent;
no BMV measure or target-equivalent hypothesis is used. -/
theorem state_local_canonical_bound {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (htρ : ρ.trace = 1) (htσ : σ.trace = 1)
    (a B δ : ℝ) (hδ : 0 ≤ δ)
    (hlo : algebraMap ℝ (Matrix n n ℂ) a ≤ CFC.log ρ)
    (hhi : CFC.log ρ ≤ algebraMap ℝ (Matrix n n ℂ) (a+B))
    (hosc : Oscillation.HasLogOscillationBound ρ σ δ)
    (hsmall : δ*Real.exp (B+δ) < 1) :
    (1-δ*Real.exp (B+δ))*(Canonical.relativeCanonicalVariance ρ σ+
      (Quantum.relativeEntropy ρ σ)^2) ≤ 2*Quantum.relativeEntropy ρ σ := by
  let H := CFC.log ρ-a • (1 : Matrix n n ℂ)
  let E := CFC.log σ-CFC.log ρ
  have hH : H.IsHermitian := (Canonical.logHermitian ρ).sub
    (isHermitian_one.smul (IsSelfAdjoint.all _))
  have hE : E.IsHermitian := (Canonical.logHermitian σ).sub (Canonical.logHermitian ρ)
  have hHpos : 0 ≤ H := sub_nonneg.mpr (by
    simpa only [Algebra.algebraMap_eq_smul_one] using hlo)
  have hHupper : H ≤ algebraMap ℝ (Matrix n n ℂ) B := by
    change CFC.log ρ-a • (1 : Matrix n n ℂ) ≤ _
    apply sub_le_iff_le_add.mpr
    simpa only [map_add,Algebra.algebraMap_eq_smul_one,add_comm] using hhi
  have hEbound : ‖E‖ ≤ δ := by
    simpa only [E,norm_sub_rev] using norm_logContrast_le hρ hσ htρ htσ δ hδ hosc
  have hb := traceExp_local_remainder hH hE B δ hHpos hHupper hEbound hsmall
  have hHeq : H = CFC.log ρ+(-a) • (1 : Matrix n n ℂ) := by dsimp [H]; module
  have hHEeq : H+E = CFC.log σ+(-a) • (1 : Matrix n n ℂ) := by dsimp [H,E]; module
  have hexpH : exp H = Real.exp (-a) • ρ := by
    rw [hHeq,exp_add_scalar_one,CFC.exp_log ρ hρ.isStrictlyPositive]
  have hexpHE : exp (H+E) = Real.exp (-a) • σ := by
    rw [hHEeq,exp_add_scalar_one,CFC.exp_log σ hσ.isStrictlyPositive]
  have hEneg : E = -(CFC.log ρ-CFC.log σ) := by dsimp [E]; abel
  have hform : Canonical.form (exp H) E = Real.exp (-a)*
      (Canonical.relativeCanonicalVariance ρ σ+(Quantum.relativeEntropy ρ σ)^2) := by
    rw [hHeq,form_exp_shift (Canonical.logHermitian ρ) E (-a),
      CFC.exp_log ρ hρ.isStrictlyPositive,hEneg,form_neg,form_logContrast hρ htρ]
  have hf0 : traceExp H E 0 = Real.exp (-a) := by
    simp only [traceExp,zero_smul,add_zero,hexpH,trace_smul,htρ,
      Complex.real_smul,mul_one,Complex.ofReal_re]
  have hf1 : traceExp H E 1 = Real.exp (-a) := by
    simp only [traceExp,one_smul,hexpHE,trace_smul,htσ,
      Complex.real_smul,mul_one,Complex.ofReal_re]
  have hdf0 : deriv (traceExp H E) 0 = -Real.exp (-a)*Quantum.relativeEntropy ρ σ := by
    rw [deriv_traceExp]
    simp only [zero_smul,add_zero,hexpH,hEneg,Matrix.smul_mul,mul_neg,
      trace_smul,trace_neg,Complex.real_smul,Complex.re_ofReal_mul,Complex.neg_re]
    unfold Quantum.relativeEntropy
    ring
  rw [hform,hf0,hf1,hdf0] at hb
  have hb' : Real.exp (-a)*((1-δ*Real.exp (B+δ))*
      (Canonical.relativeCanonicalVariance ρ σ+(Quantum.relativeEntropy ρ σ)^2)/2) ≤
      Real.exp (-a)*Quantum.relativeEntropy ρ σ := by
    convert hb using 1 <;> ring
  have hh := le_of_mul_le_mul_left hb' (Real.exp_pos (-a))
  linarith

/-- The canonical lower comparison now gives a complete actual-state
small-contrast bound for ordinary information variance. -/
theorem state_local_variance_bound {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (htρ : ρ.trace = 1) (htσ : σ.trace = 1)
    (a B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hlo : algebraMap ℝ (Matrix n n ℂ) a ≤ CFC.log ρ)
    (hhi : CFC.log ρ ≤ algebraMap ℝ (Matrix n n ℂ) (a+B))
    (hosc : Oscillation.HasLogOscillationBound ρ σ δ)
    (hsmall : δ*Real.exp (B+δ) < 1) :
    Canonical.coherenceFactor B*(1-δ*Real.exp (B+δ))*Quantum.relativeVariance ρ σ ≤
      2*Quantum.relativeEntropy ρ σ := by
  have hc := (Canonical.relativeVariance_bounds (σ := σ) hρ htρ a B hB hlo hhi).1
  have hl := state_local_canonical_bound hρ hσ htρ htσ a B δ hδ hlo hhi hosc hsmall
  have he : 0 ≤ 1-δ*Real.exp (B+δ) := by linarith
  have hm := mul_le_mul_of_nonneg_left hc he
  have hs := mul_nonneg he (sq_nonneg (Quantum.relativeEntropy ρ σ))
  nlinarith

theorem coherenceFactor_positive (B : ℝ) (hB : 0 ≤ B) :
    0 < Canonical.coherenceFactor B := by
  rcases eq_or_lt_of_le hB with hb | hb
  · rw [← hb,Canonical.coherenceFactor_zero]
    norm_num
  · rw [Canonical.coherenceFactor_of_ne_zero B hb.ne']
    exact div_pos (mul_pos (by norm_num) (QubitNoGo.polarization_positive B hb)) hb

def localCoefficient (B δ : ℝ) : ℝ :=
  2/(Canonical.coherenceFactor B*(1-δ*Real.exp (B+δ)))

/-- A verified uniform coefficient, quantified over all finite matrix
sizes through the existing actual-state admissibility definition. -/
theorem local_coefficient_uniform (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hsmall : δ*Real.exp (B+δ) < 1) :
    PhysicalSharpness.UniformVarianceCoefficient B δ (localCoefficient B δ) := by
  intro d ρ σ hp
  obtain ⟨hρ,hσ,htρ,htσ,⟨a,hlo,hhi⟩,hosc⟩ := hp
  have hh := state_local_variance_bound hρ hσ htρ htσ a B δ hB hδ hlo hhi hosc hsmall
  have hc : 0 < Canonical.coherenceFactor B*(1-δ*Real.exp (B+δ)) :=
    mul_pos (coherenceFactor_positive B hB) (by linarith)
  calc
    Quantum.relativeVariance ρ σ ≤ 2*Quantum.relativeEntropy ρ σ /
        (Canonical.coherenceFactor B*(1-δ*Real.exp (B+δ))) :=
      (le_div_iff₀ hc).mpr (by nlinarith [hh])
    _ = localCoefficient B δ*Quantum.relativeEntropy ρ σ := by
      unfold localCoefficient
      ring


/-- The newly verified all-dimension coefficient approaches the canonical
local coefficient as the contrast tends to zero. -/
theorem localCoefficient_tendsto_zero (B : ℝ) (hB : 0 ≤ B) :
    Tendsto (localCoefficient B) (𝓝 0) (𝓝 (2/Canonical.coherenceFactor B)) := by
  have hc : ContinuousAt (localCoefficient B) 0 := by
    unfold localCoefficient
    apply ContinuousAt.div continuousAt_const
    · fun_prop
    · simpa only [zero_mul,sub_zero,mul_one] using (coherenceFactor_positive B hB).ne'
  simpa only [localCoefficient,zero_mul,sub_zero,mul_one] using hc.tendsto

/-- Every coefficient strictly above the proposed local value is valid on
some positive contrast neighborhood, uniformly over all finite dimensions. -/
theorem local_coefficient_sufficient (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ δ > 0, PhysicalSharpness.UniformVarianceCoefficient B δ
      (2/Canonical.coherenceFactor B+ε) := by
  have ht : Tendsto (fun δ : ℝ => δ*Real.exp (B+δ)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => δ*Real.exp (B+δ)) := by fun_prop
    simpa only [zero_mul] using hc.tendsto 0
  have he : ∀ᶠ δ : ℝ in 𝓝 0, δ*Real.exp (B+δ) < 1 ∧
      localCoefficient B δ < 2/Canonical.coherenceFactor B+ε :=
    (ht.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))).and
      ((localCoefficient_tendsto_zero B hB).eventually
        (gt_mem_nhds (by linarith : 2/Canonical.coherenceFactor B <
          2/Canonical.coherenceFactor B+ε)))
  obtain ⟨η,hη,hball⟩ := Metric.eventually_nhds_iff.mp he
  have hη2 : 0 < η/2 := by positivity
  have hh := hball (y := η/2) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos hη2]
    linarith)
  refine ⟨η/2,hη2,?_⟩
  exact PhysicalSharpness.uniform_coefficient_mono B (η/2) (localCoefficient B (η/2))
    (2/Canonical.coherenceFactor B+ε)
    (local_coefficient_uniform B (η/2) hB hη2.le hh.1) hh.2.le

theorem local_limit_coefficient (B : ℝ) (hB : 0 < B) :
    2/Canonical.coherenceFactor B = B/Qubit.polarization B := by
  rw [Canonical.coherenceFactor_of_ne_zero B hB.ne']
  have hr := QubitNoGo.polarization_positive B hB
  field_simp

/-- The exact local coefficient is now closed on both sides for actual
faithful quantum states in all finite dimensions. Sufficiency uses only
Duhamel calculus, operator norm estimates and fractional-power monotonicity;
necessity uses the already verified actual complex qubit witnesses. -/
theorem exact_local_coefficient (B : ℝ) (hB : 0 < B) :
    (∀ ε > 0, ∃ δ > 0, PhysicalSharpness.UniformVarianceCoefficient B δ
      (B/Qubit.polarization B+ε)) ∧
    (∀ δ K : ℝ, 0 < δ → PhysicalSharpness.UniformVarianceCoefficient B δ K →
      B/Qubit.polarization B ≤ K) := by
  constructor
  · intro ε hε
    simpa only [local_limit_coefficient B hB] using
      local_coefficient_sufficient B ε hB.le hε
  · intro δ K hδ hK
    exact PhysicalSharpness.local_coefficient_necessary B δ K hB hδ hK

end
end InformationUnification.LocalCanonical
