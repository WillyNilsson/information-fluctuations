import InformationUnification.LocalCanonical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The zero-background endpoint of the exact local coefficient

An actual maximally mixed qubit and a diagonal Gibbs perturbation have
D = log(cosh a) and V = a². The verified scalar inequality
cosh a ≤ exp(a²/2) therefore forces every local uniform coefficient at
zero background width to be at least two. Together with LocalCanonical,
this closes the exact local statement for every B ≥ 0.
-/

namespace InformationUnification.LocalEndpoint
set_option backward.isDefEq.respectTransparency false
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "C₂" => Matrix (Fin 2) (Fin 2) ℂ

private theorem logCenter_zero : Qubit.logCenter 0 = -Real.log 2 := by
  norm_num [Qubit.logCenter]

private theorem logCenter_two (a : ℝ) :
    Qubit.logCenter (2*a) = -Real.log 2-Real.log (Real.cosh a) := by
  have he2 : Real.exp (2*a) = Real.exp a*Real.exp a := by
    rw [show 2*a=a+a by ring,Real.exp_add]
  have he : 1+Real.exp (2*a) = (2*Real.exp a)*Real.cosh a := by
    rw [Real.cosh_eq,Real.exp_neg,he2]
    have hp := Real.exp_ne_zero a
    field_simp
    ring
  unfold Qubit.logCenter
  rw [he,Real.log_mul (by positivity) (Real.cosh_pos a).ne',
    Real.log_mul (by norm_num) (Real.exp_ne_zero a),Real.log_exp]
  ring

private theorem real_log_contrast (a : ℝ) :
    CFC.log (Qubit.state 0 1 0)-CFC.log (Qubit.state (2*a) 1 0) =
      algebraMap ℝ M₂ (Real.log (Real.cosh a))+(-a) • Qubit.pauli 1 0 := by
  rw [Qubit.state_log,Qubit.state_log]
  unfold Qubit.logState
  rw [logCenter_zero,logCenter_two]
  simp only [zero_div,zero_smul,add_zero,Algebra.algebraMap_eq_smul_one]
  module

private theorem real_entropy (a : ℝ) :
    Qubit.relativeEntropy (Qubit.state 0 1 0) (Qubit.state (2*a) 1 0) =
      Real.log (Real.cosh a) := by
  unfold Qubit.relativeEntropy
  rw [real_log_contrast,Qubit.state_entries 0 1 0 (by norm_num)]
  simp [Qubit.polarization,Qubit.pauli,Matrix.trace,Matrix.diag,Matrix.mul_apply,
    Fin.sum_univ_succ,Matrix.algebraMap_matrix_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem real_variance (a : ℝ) :
    Qubit.relativeVariance (Qubit.state 0 1 0) (Qubit.state (2*a) 1 0) = a^2 := by
  unfold Qubit.relativeVariance
  rw [real_log_contrast,real_entropy,Qubit.state_entries 0 1 0 (by norm_num)]
  simp [Qubit.polarization,Qubit.pauli,Matrix.trace,Matrix.diag,Matrix.mul_apply,pow_two,
    Fin.sum_univ_succ,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem one_lt_cosh_of_pos (a : ℝ) (ha : 0 < a) : 1 < Real.cosh a := by
  rw [Real.cosh_eq,Real.exp_neg]
  have he : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  have hp := Real.exp_pos a
  apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  have hs : 0 < (Real.exp a-1)^2 := sq_pos_of_pos (by linarith)
  have hi : Real.exp a*(Real.exp a)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  nlinarith

/-- Actual faithful normalized complex qubits with maximally mixed first
state, exact contrast width 2a, D=log(cosh a), and V=a². -/
theorem actual_zero_background_witness (a : ℝ) (ha : 0 < a) :
    ∃ ρ σ : C₂, PhysicalSharpness.AdmissiblePair ρ σ 0 (2*a) ∧
      Quantum.relativeEntropy ρ σ = Real.log (Real.cosh a) ∧
      Quantum.relativeVariance ρ σ = a^2 ∧
      0 < Quantum.relativeEntropy ρ σ ∧
      2*Quantum.relativeEntropy ρ σ ≤ Quantum.relativeVariance ρ σ := by
  let ρ := QubitNoGo.complexify (Qubit.state 0 1 0)
  let σ := QubitNoGo.complexify (Qubit.state (2*a) 1 0)
  have hρ : ρ.PosDef := QubitNoGo.complexify_posDef _ (Qubit.state_posDef 0 1 0)
  have hσ : σ.PosDef := QubitNoGo.complexify_posDef _ (Qubit.state_posDef (2*a) 1 0)
  have htρ : ρ.trace = 1 := by
    rw [QubitNoGo.complexify_trace,Qubit.state_trace 0 1 0 (by norm_num)]
    rfl
  have htσ : σ.trace = 1 := by
    rw [QubitNoGo.complexify_trace,Qubit.state_trace (2*a) 1 0 (by norm_num)]
    rfl
  have hlogρ : CFC.log ρ = algebraMap ℝ C₂ (-Real.log 2) := by
    rw [QubitNoGo.complexify_log _ (Qubit.state_posDef 0 1 0),Qubit.state_log]
    simp only [Qubit.logState,logCenter_zero,zero_div,zero_smul,add_zero]
    exact QubitNoGo.complexify_scalar _
  have hback : PhysicalSharpness.HasBackgroundBound ρ 0 := by
    refine ⟨-Real.log 2,?_,?_⟩ <;> simp only [hlogρ,add_zero,le_refl]
  have hspec : spectrum ℝ (CFC.log ρ-CFC.log σ) =
      {Real.log (Real.cosh a)+a,Real.log (Real.cosh a)-a} := by
    rw [QubitNoGo.complexify_log _ (Qubit.state_posDef 0 1 0),
      QubitNoGo.complexify_log _ (Qubit.state_posDef (2*a) 1 0),
      ← map_sub,QubitNoGo.complexify_spectrum,real_log_contrast,
      Qubit.affine_pauli_spectrum 1 0 _ _ (by norm_num)]
    simp only [sub_eq_add_neg,neg_neg]
  have hL : IsSelfAdjoint (CFC.log ρ-CFC.log σ) := IsSelfAdjoint.log.sub IsSelfAdjoint.log
  have hosc : Oscillation.HasLogOscillationBound ρ σ (2*a) := by
    refine ⟨Real.log (Real.cosh a)-a,?_,?_⟩
    · apply (algebraMap_le_iff_le_spectrum hL).mpr
      intro x hx
      rw [hspec] at hx
      rcases Set.mem_insert_iff.mp hx with hx | hx
      · rw [hx]; linarith
      · rw [Set.mem_singleton_iff.mp hx]
    · apply (le_algebraMap_iff_spectrum_le hL).mpr
      intro x hx
      rw [hspec] at hx
      rcases Set.mem_insert_iff.mp hx with hx | hx
      · rw [hx]; linarith
      · rw [Set.mem_singleton_iff.mp hx]; linarith
  have hD : Quantum.relativeEntropy ρ σ = Real.log (Real.cosh a) := by
    rw [QubitNoGo.complexify_relativeEntropy _ _ (Qubit.state_posDef 0 1 0)
      (Qubit.state_posDef (2*a) 1 0),real_entropy]
  have hV : Quantum.relativeVariance ρ σ = a^2 := by
    rw [QubitNoGo.complexify_relativeVariance _ _ (Qubit.state_posDef 0 1 0)
      (Qubit.state_posDef (2*a) 1 0) (Qubit.state_trace 0 1 0 (by norm_num)),real_variance]
  have hDpos : 0 < Quantum.relativeEntropy ρ σ := by
    rw [hD]
    exact Real.log_pos (one_lt_cosh_of_pos a ha)
  have hbound := Real.log_le_log (Real.cosh_pos a) (Real.cosh_le_exp_half_sq a)
  rw [Real.log_exp] at hbound
  refine ⟨ρ,σ,⟨hρ,hσ,htρ,htσ,hback,hosc⟩,hD,hV,hDpos,?_⟩
  rw [hD,hV]
  linarith

/-- Every uniform coefficient on a positive contrast neighborhood at zero
background width is at least two, witnessed by actual normalized states. -/
theorem zero_background_coefficient_necessary (δ K : ℝ) (hδ : 0 < δ)
    (hK : PhysicalSharpness.UniformVarianceCoefficient 0 δ K) : 2 ≤ K := by
  obtain ⟨ρ,σ,hp,_hD,_hV,hDpos,hbound⟩ := actual_zero_background_witness (δ/2) (by positivity)
  have he : 2*(δ/2) = δ := by ring
  rw [he] at hp
  have hh := hK 1 ρ σ hp
  nlinarith

/-- Exact local coefficient two for the maximally mixed endpoint. -/
theorem exact_zero_background_coefficient :
    (∀ ε > 0, ∃ δ > 0, PhysicalSharpness.UniformVarianceCoefficient 0 δ (2+ε)) ∧
    (∀ δ K : ℝ, 0 < δ → PhysicalSharpness.UniformVarianceCoefficient 0 δ K → 2 ≤ K) := by
  constructor
  · intro ε hε
    simpa only [Canonical.coherenceFactor_zero,div_one] using
      LocalCanonical.local_coefficient_sufficient 0 ε (by norm_num) hε
  · exact zero_background_coefficient_necessary

/-- The complete exact local coefficient theorem, including B=0. -/
theorem exact_local_coefficient_nonnegative (B : ℝ) (hB : 0 ≤ B) :
    (∀ ε > 0, ∃ δ > 0, PhysicalSharpness.UniformVarianceCoefficient B δ
      (2/Canonical.coherenceFactor B+ε)) ∧
    (∀ δ K : ℝ, 0 < δ → PhysicalSharpness.UniformVarianceCoefficient B δ K →
      2/Canonical.coherenceFactor B ≤ K) := by
  constructor
  · intro ε hε
    exact LocalCanonical.local_coefficient_sufficient B ε hB hε
  · intro δ K hδ hK
    rcases eq_or_lt_of_le hB with hb | hb
    · subst B
      simpa only [Canonical.coherenceFactor_zero,div_one] using
        zero_background_coefficient_necessary δ K hδ hK
    · rw [LocalCanonical.local_limit_coefficient B hb]
      exact PhysicalSharpness.local_coefficient_necessary B δ K hb hδ hK


/-- The exponential polarization used in the actual-state construction
has the standard hyperbolic-tangent form. -/
theorem polarization_eq_tanh (B : ℝ) :
    Qubit.polarization B = Real.tanh (B/2) := by
  have he : Real.exp B = Real.exp (B/2)^2 := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  unfold Qubit.polarization
  rw [Real.tanh_eq,he,Real.exp_neg]
  have hp := Real.exp_pos (B/2)
  have hn := hp.ne'
  have hden : 1+Real.exp (B/2)^2 ≠ 0 := by positivity
  have hsum : Real.exp (B/2)+(Real.exp (B/2))⁻¹ ≠ 0 := by positivity
  field_simp
  ring

/-- The complete sharp local coefficient in its usual closed form,
with the maximally mixed endpoint assigned its actual value two. -/
theorem local_coefficient_closed_form (B : ℝ) (hB : 0 ≤ B) :
    2/Canonical.coherenceFactor B = if B=0 then 2 else B/Real.tanh (B/2) := by
  by_cases hb : B=0
  · simp [hb,Canonical.coherenceFactor_zero]
  · rw [if_neg hb,LocalCanonical.local_limit_coefficient B (lt_of_le_of_ne hB (Ne.symm hb)),
      polarization_eq_tanh]

end
end InformationUnification.LocalEndpoint
