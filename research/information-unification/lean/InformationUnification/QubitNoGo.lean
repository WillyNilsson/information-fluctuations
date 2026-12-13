import InformationUnification.Qubit
import InformationUnification.Core
import InformationUnification.Quantum
import Mathlib.Analysis.Real.Sqrt

/-! Actual faithful trace-one qubit witnesses for the fixed-log-contrast
failure of every uniform linear variance/relative-entropy inequality. -/
namespace InformationUnification.QubitNoGo
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "C₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem polarization_gibbs (B : ℝ) :
    Qubit.polarization B = 1 - 2 * gibbsSmall B := by
  unfold Qubit.polarization gibbsSmall
  have hd : 1 + Real.exp B ≠ 0 := by positivity
  field_simp
  ring

theorem polarization_positive (B : ℝ) (hB : 0 < B) : 0 < Qubit.polarization B := by
  unfold Qubit.polarization
  exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hB)) (by positivity)

theorem relative_entropy_matches_law (B c s t : ℝ)
    (hcircle : c ^ 2 + s ^ 2 = 1) (hs : s ^ 2 = t) :
    Qubit.relativeEntropy (Qubit.state B c s) (Qubit.state B c (-s)) =
      moment t (gibbsSmall B) B 1 := by
  rw [Qubit.state_relativeEntropy B c s hcircle, moment_one, hs, polarization_gibbs]
  ring

theorem relative_variance_matches_law (B c s t : ℝ)
    (hcircle : c ^ 2 + s ^ 2 = 1) (hs : s ^ 2 = t) :
    Qubit.relativeVariance (Qubit.state B c s) (Qubit.state B c (-s)) =
      centeredVariance t (gibbsSmall B) B := by
  rw [Qubit.state_relativeVariance B c s hcircle, centered_variance,
    mul_pow, hs, polarization_gibbs]
  ring

/-- For each nonzero fixed contrast and each proposed coefficient K, actual
positive-definite trace-one real symmetric matrices violate V≤KD. Their CFC
logarithm difference has exactly the prescribed two-point spectrum. -/
theorem actual_state_no_uniform_variance_mean_bound (a K : ℝ)
    (ha : 0 < a) (hK : 0 ≤ K) :
    ∃ ρ σ : M₂, ρ.PosDef ∧ σ.PosDef ∧ Matrix.trace ρ = 1 ∧ Matrix.trace σ = 1 ∧
      spectrum ℝ (CFC.log ρ - CFC.log σ) = {-a, a} ∧
      0 < Qubit.relativeEntropy ρ σ ∧
      K * Qubit.relativeEntropy ρ σ < Qubit.relativeVariance ρ σ := by
  obtain ⟨B,t,hB,ht,ht1,hfix,hv⟩ := no_uniform_variance_mean_bound a K ha hK
  let s := Real.sqrt t
  let c := Real.sqrt (1 - t)
  have hs : s ^ 2 = t := Real.sq_sqrt ht
  have hc : c ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.mpr ht1)
  have hcircle : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs]; ring
  have hcircle' : c ^ 2 + (-s) ^ 2 = 1 := by simpa using hcircle
  have hprod : 0 < t * B ^ 2 := by rw [hfix]; exact sq_pos_of_pos ha
  have htpos : 0 < t := pos_of_mul_pos_left hprod (sq_nonneg B)
  have hBs : B * s = a := by
    apply (sq_eq_sq₀ (mul_nonneg hB.le (Real.sqrt_nonneg t)) ha.le).mp
    rw [mul_pow, hs, mul_comm, hfix]
  have hq := (gibbs_small_positive B).le
  have hq1 := gibbs_small_at_most_half B hB.le
  refine ⟨Qubit.state B c s, Qubit.state B c (-s),
    Qubit.state_posDef B c s, Qubit.state_posDef B c (-s),
    Qubit.state_trace B c s hcircle, Qubit.state_trace B c (-s) hcircle', ?_, ?_, ?_⟩
  · rw [Qubit.log_difference_spectrum, hBs]
  · rw [Qubit.state_relativeEntropy B c s hcircle, hs]
    exact mul_pos (mul_pos (polarization_positive B hB) hB) htpos
  · rw [relative_entropy_matches_law B c s t hcircle hs,
      relative_variance_matches_law B c s t hcircle hs]
    exact hv _ hq hq1

/-- Entrywise real-to-complex embedding, as an actual ring homomorphism. -/
def complexify : M₂ →+* C₂ := (algebraMap ℝ ℂ).mapMatrix

theorem complexify_continuous : Continuous complexify :=
  continuous_id.matrix_map Complex.continuous_ofReal

theorem complexify_selfAdjoint (A : M₂) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (complexify A) := by
  change (complexify A).conjTranspose = complexify A
  have hr : A.conjTranspose = A := hA
  ext i j
  have hij := congrArg (fun M : M₂ => M i j) hr
  change star (A j i) = A i j at hij
  change star ((A j i : ℝ) : ℂ) = ((A i j : ℝ) : ℂ)
  simpa using congrArg (fun x : ℝ => (x : ℂ)) hij

theorem complexify_exp (A : M₂) :
    complexify (NormedSpace.exp A) = NormedSpace.exp (complexify A) := by
  let : NormedAlgebra ℚ M₂ := NormedAlgebra.restrictScalars ℚ ℝ M₂
  let : NormedAlgebra ℚ C₂ := NormedAlgebra.restrictScalars ℚ ℂ C₂
  exact NormedSpace.map_exp complexify complexify_continuous A

theorem complexify_log (A : M₂) (hA : A.PosDef) :
    CFC.log (complexify A) = complexify (CFC.log A) := by
  have he := CFC.exp_log A hA.isStrictlyPositive
  calc
    _ = CFC.log (complexify (NormedSpace.exp (CFC.log A))) := by rw [he]
    _ = CFC.log (NormedSpace.exp (complexify (CFC.log A))) := by rw [complexify_exp]
    _ = _ := CFC.log_exp _ (complexify_selfAdjoint _ IsSelfAdjoint.log)

theorem complexify_posDef (A : M₂) (hA : A.PosDef) : (complexify A).PosDef := by
  have hlog := complexify_selfAdjoint (CFC.log A) IsSelfAdjoint.log
  have he : complexify A = NormedSpace.exp (complexify (CFC.log A)) := by
    rw [← complexify_exp, CFC.exp_log A hA.isStrictlyPositive]
  rw [he]
  have hn : 0 ≤ NormedSpace.exp (complexify (CFC.log A)) := hlog.exp_nonneg
  exact hn.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)

theorem complexify_trace (A : M₂) :
    Matrix.trace (complexify A) = ((Matrix.trace A : ℝ) : ℂ) := by
  exact (AddMonoidHom.map_trace (algebraMap ℝ ℂ) A).symm

theorem complexify_scalar (a : ℝ) :
    complexify (algebraMap ℝ M₂ a) = algebraMap ℝ C₂ a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexify, Matrix.algebraMap_matrix_apply]

theorem complexify_spectrum (A : M₂) :
    spectrum ℝ (complexify A) = spectrum ℝ A := by
  ext x
  simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hm : algebraMap ℝ C₂ x - complexify A = complexify (algebraMap ℝ M₂ x - A) := by
    rw [map_sub, complexify_scalar]
  rw [hm]
  change ((algebraMap ℝ ℂ).mapMatrix (algebraMap ℝ M₂ x - A)).det = 0 ↔ _
  rw [← (algebraMap ℝ ℂ).map_det]
  simp

theorem complexify_relativeEntropy (ρ σ : M₂) (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Quantum.relativeEntropy (complexify ρ) (complexify σ) = Qubit.relativeEntropy ρ σ := by
  unfold Quantum.relativeEntropy Qubit.relativeEntropy
  rw [complexify_log ρ hρ, complexify_log σ hσ, ← map_sub, ← map_mul, complexify_trace]
  simp

private theorem centered_variance_identity (ρ σ : M₂) (htrace : ρ.trace = 1) :
    Qubit.relativeVariance ρ σ =
      (ρ * (CFC.log ρ - CFC.log σ) ^ 2).trace - Qubit.relativeEntropy ρ σ ^ 2 := by
  let A := CFC.log ρ - CFC.log σ
  let D := Qubit.relativeEntropy ρ σ
  have hs : (A - algebraMap ℝ M₂ D) ^ 2 =
      A ^ 2 - (2 * D) • A + D ^ 2 • (1 : M₂) := by
    ext i j
    simp only [pow_two, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_succ, Matrix.algebraMap_matrix_apply, Matrix.smul_apply,
        Matrix.mul_apply, smul_eq_mul] <;> ring
  change (ρ * (A - algebraMap ℝ M₂ D) ^ 2).trace = (ρ * A ^ 2).trace - D ^ 2
  rw [hs, mul_add, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, htrace]
  change (ρ * A ^ 2).trace - (2 * D) * (ρ * A).trace + D ^ 2 * 1 =
    (ρ * A ^ 2).trace - D ^ 2
  have hd : (ρ * A).trace = D := rfl
  rw [hd]
  ring

theorem complexify_relativeVariance (ρ σ : M₂) (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (htrace : ρ.trace = 1) :
    Quantum.relativeVariance (complexify ρ) (complexify σ) = Qubit.relativeVariance ρ σ := by
  unfold Quantum.relativeVariance
  rw [complexify_log ρ hρ, complexify_log σ hσ, ← map_sub, ← map_pow, ← map_mul,
    complexify_trace, complexify_relativeEntropy ρ σ hρ hσ]
  simp only [Complex.ofReal_re]
  exact (centered_variance_identity ρ σ htrace).symm

/-- Actual faithful complex qubits have the fixed-contrast failure as well.
The real-to-complex logarithm, positivity, spectrum and moment bridges are
proved above using matrix exponentials and continuous functional calculus. -/
theorem complex_state_no_uniform_variance_mean_bound (a K : ℝ)
    (ha : 0 < a) (hK : 0 ≤ K) :
    ∃ ρ σ : C₂, ρ.PosDef ∧ σ.PosDef ∧ Matrix.trace ρ = 1 ∧ Matrix.trace σ = 1 ∧
      spectrum ℝ (CFC.log ρ - CFC.log σ) = {-a, a} ∧
      0 < Quantum.relativeEntropy ρ σ ∧
      K * Quantum.relativeEntropy ρ σ < Quantum.relativeVariance ρ σ := by
  obtain ⟨ρ,σ,hρ,hσ,htrρ,htrσ,hsp,hD,hv⟩ :=
    actual_state_no_uniform_variance_mean_bound a K ha hK
  refine ⟨complexify ρ, complexify σ, complexify_posDef ρ hρ, complexify_posDef σ hσ,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [complexify_trace, htrρ]
    simp
  · rw [complexify_trace, htrσ]
    simp
  · rw [complexify_log ρ hρ, complexify_log σ hσ, ← map_sub, complexify_spectrum, hsp]
  · rwa [complexify_relativeEntropy ρ σ hρ hσ]
  · rwa [complexify_relativeEntropy ρ σ hρ hσ, complexify_relativeVariance ρ σ hρ hσ htrρ]

/-- Direct unbounded-ratio formulation over actual complex qubit states. -/
theorem complex_state_variance_ratio_unbounded (a R : ℝ) (ha : 0 < a) :
    ∃ ρ σ : C₂, ρ.PosDef ∧ σ.PosDef ∧ Matrix.trace ρ = 1 ∧ Matrix.trace σ = 1 ∧
      spectrum ℝ (CFC.log ρ - CFC.log σ) = {-a, a} ∧
      0 < Quantum.relativeEntropy ρ σ ∧
      R < Quantum.relativeVariance ρ σ / Quantum.relativeEntropy ρ σ := by
  obtain ⟨ρ,σ,hρ,hσ,htrρ,htrσ,hsp,hD,hv⟩ :=
    complex_state_no_uniform_variance_mean_bound a (max R 0) ha (le_max_right _ _)
  refine ⟨ρ,σ,hρ,hσ,htrρ,htrσ,hsp,hD,?_⟩
  apply (lt_div_iff₀ hD).mpr
  exact (mul_le_mul_of_nonneg_right (le_max_left R 0) hD.le).trans_lt hv

end
end InformationUnification.QubitNoGo
