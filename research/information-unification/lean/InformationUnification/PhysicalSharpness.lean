import InformationUnification.QubitNoGo
import InformationUnification.Oscillation
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Actual-state sharpness of the background spectral resource

This module constructs normalized faithful complex qubits with prescribed
background and contrast spectra. It proves the exact witness ratio and its
two limiting regimes. The large-background upper comparison uses the
already verified arbitrary-matrix resource theorem, without BMV.
-/

namespace InformationUnification.PhysicalSharpness
open Matrix Finset Filter
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

local notation "C₂" => Matrix (Fin 2) (Fin 2) ℂ

def HasBackgroundBound {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (B : ℝ) : Prop :=
  ∃ a : ℝ, algebraMap ℝ (Matrix n n ℂ) a ≤ CFC.log ρ ∧
    CFC.log ρ ≤ algebraMap ℝ (Matrix n n ℂ) (a+B)

def AdmissiblePair {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (B Δ : ℝ) : Prop :=
  ρ.PosDef ∧ σ.PosDef ∧ ρ.trace = 1 ∧ σ.trace = 1 ∧
    HasBackgroundBound ρ B ∧ Oscillation.HasLogOscillationBound ρ σ Δ

def qubitRatio (B a : ℝ) : ℝ :=
  B / Qubit.polarization B - Qubit.polarization B * a^2 / B

theorem polarization_exp_neg (B : ℝ) :
    Qubit.polarization B = (1-Real.exp (-B)) / (1+Real.exp (-B)) := by
  rw [Real.exp_neg]
  unfold Qubit.polarization
  have he : Real.exp B ≠ 0 := Real.exp_ne_zero B
  have hd : 1 + Real.exp B ≠ 0 := by positivity
  have hd' : 1 + (Real.exp B)⁻¹ ≠ 0 := by positivity
  field_simp
  ring

theorem polarization_tendsto :
    Tendsto Qubit.polarization atTop (𝓝 1) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero
  have h : Tendsto (fun B : ℝ => (1-Real.exp (-B))/(1+Real.exp (-B)))
      atTop (𝓝 ((1-0)/(1+0))) :=
    (tendsto_const_nhds.sub he).div (tendsto_const_nhds.add he)
    (by norm_num : (1:ℝ)+0 ≠ 0)
  have heq : Qubit.polarization =
      (fun B : ℝ => (1-Real.exp (-B))/(1+Real.exp (-B))) := funext polarization_exp_neg
  rw [heq]
  simpa using h

/-- Exact faithful complex matrix witnesses. Both the background log spectrum
and contrast log spectrum are identified, not merely bounded. -/
theorem actual_qubit_witness (B a : ℝ) (hB : 0 < B) (ha : 0 < a) (haB : a ≤ B) :
    ∃ ρ σ : C₂, AdmissiblePair ρ σ B (2*a) ∧
      spectrum ℝ (CFC.log ρ) = {Qubit.logCenter B-B/2, Qubit.logCenter B+B/2} ∧
      spectrum ℝ (CFC.log ρ-CFC.log σ) = {-a,a} ∧
      Quantum.relativeEntropy ρ σ = Qubit.polarization B*a^2/B ∧
      Quantum.relativeVariance ρ σ = a^2-(Qubit.polarization B*a^2/B)^2 ∧
      0 < Quantum.relativeEntropy ρ σ ∧
      Quantum.relativeVariance ρ σ / Quantum.relativeEntropy ρ σ = qubitRatio B a := by
  let s := a/B
  let c := Real.sqrt (1-s^2)
  have hs : 0 < s := div_pos ha hB
  have hs1 : s ≤ 1 := (div_le_one hB).mpr haB
  have hs2 : s^2 ≤ 1 := by nlinarith
  have hc : c^2 = 1-s^2 := Real.sq_sqrt (sub_nonneg.mpr hs2)
  have hcircle : c^2+s^2 = 1 := by rw [hc]; ring
  have hcircle' : c^2+(-s)^2 = 1 := by simpa using hcircle
  let ρ := QubitNoGo.complexify (Qubit.state B c s)
  let σ := QubitNoGo.complexify (Qubit.state B c (-s))
  have hρ : ρ.PosDef := QubitNoGo.complexify_posDef _ (Qubit.state_posDef B c s)
  have hσ : σ.PosDef := QubitNoGo.complexify_posDef _ (Qubit.state_posDef B c (-s))
  have htρ : ρ.trace = 1 := by
    rw [QubitNoGo.complexify_trace, Qubit.state_trace B c s hcircle]
    rfl
  have htσ : σ.trace = 1 := by
    rw [QubitNoGo.complexify_trace, Qubit.state_trace B c (-s) hcircle']
    rfl
  have hspρ : spectrum ℝ (CFC.log ρ) =
      {Qubit.logCenter B-B/2, Qubit.logCenter B+B/2} := by
    rw [QubitNoGo.complexify_log _ (Qubit.state_posDef B c s),
      QubitNoGo.complexify_spectrum, Qubit.state_log_spectrum B c s hcircle]
  have hprod : B*s = a := by dsimp [s]; field_simp
  have hspL : spectrum ℝ (CFC.log ρ-CFC.log σ) = {-a,a} := by
    rw [QubitNoGo.complexify_log _ (Qubit.state_posDef B c s),
      QubitNoGo.complexify_log _ (Qubit.state_posDef B c (-s)),
      ← map_sub, QubitNoGo.complexify_spectrum, Qubit.log_difference_spectrum, hprod]
  have hb : HasBackgroundBound ρ B := by
    refine ⟨Qubit.logCenter B-B/2, ?_, ?_⟩
    · apply (algebraMap_le_iff_le_spectrum IsSelfAdjoint.log).mpr
      intro x hx
      rw [hspρ] at hx
      rcases Set.mem_insert_iff.mp hx with hx | hx
      · exact le_of_eq hx.symm
      · have hx' := Set.mem_singleton_iff.mp hx
        rw [hx']
        linarith
    · apply (le_algebraMap_iff_spectrum_le IsSelfAdjoint.log).mpr
      intro x hx
      rw [hspρ] at hx
      rcases Set.mem_insert_iff.mp hx with hx | hx
      · rw [hx]
        linarith
      · have hx' := Set.mem_singleton_iff.mp hx
        rw [hx']
        linarith
  have hosc : Oscillation.HasLogOscillationBound ρ σ (2*a) := by
    have hL : IsSelfAdjoint (CFC.log ρ-CFC.log σ) := IsSelfAdjoint.log.sub IsSelfAdjoint.log
    refine ⟨-a, ?_, ?_⟩
    · apply (algebraMap_le_iff_le_spectrum hL).mpr
      intro x hx
      rw [hspL] at hx
      rcases Set.mem_insert_iff.mp hx with hx | hx
      · exact le_of_eq hx.symm
      · have hx' := Set.mem_singleton_iff.mp hx
        rw [hx']
        linarith
    · apply (le_algebraMap_iff_spectrum_le hL).mpr
      intro x hx
      rw [hspL] at hx
      rcases Set.mem_insert_iff.mp hx with hx | hx
      · rw [hx]
        linarith
      · have hx' := Set.mem_singleton_iff.mp hx
        rw [hx']
        linarith
  have hD : Quantum.relativeEntropy ρ σ = Qubit.polarization B*a^2/B := by
    rw [QubitNoGo.complexify_relativeEntropy _ _ (Qubit.state_posDef B c s)
      (Qubit.state_posDef B c (-s)), Qubit.state_relativeEntropy B c s hcircle]
    dsimp [s]
    field_simp
  have hV : Quantum.relativeVariance ρ σ = a^2-(Qubit.polarization B*a^2/B)^2 := by
    rw [QubitNoGo.complexify_relativeVariance _ _ (Qubit.state_posDef B c s)
      (Qubit.state_posDef B c (-s)) (Qubit.state_trace B c s hcircle),
      Qubit.state_relativeVariance B c s hcircle, hprod]
    dsimp [s]
    field_simp
  have hr := QubitNoGo.polarization_positive B hB
  have hd : 0 < Quantum.relativeEntropy ρ σ := by
    rw [hD]
    exact div_pos (mul_pos hr (sq_pos_of_pos ha)) hB
  refine ⟨ρ,σ,⟨hρ,hσ,htρ,htσ,hb,hosc⟩,hspρ,hspL,hD,hV,hd,?_⟩
  rw [hD,hV]
  unfold qubitRatio
  field_simp

theorem qubit_ratio_small_contrast (B : ℝ) :
    Tendsto (qubitRatio B) (𝓝 0) (𝓝 (B/Qubit.polarization B)) := by
  have hc : Continuous (qubitRatio B) := by unfold qubitRatio; fun_prop
  simpa [qubitRatio] using hc.tendsto (0 : ℝ)

theorem qubit_ratio_growth (a : ℝ) :
    Tendsto (fun B => qubitRatio B a/B) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun B : ℝ => a/B) atTop (𝓝 0) := tendsto_id.const_div_atTop a
  have hr := polarization_tendsto
  have h : Tendsto (fun B : ℝ => 1/Qubit.polarization B-
      Qubit.polarization B*(a/B)^2) atTop (𝓝 (1/1-1*0^2)) :=
    (tendsto_const_nhds.div hr (by norm_num : (1:ℝ) ≠ 0)).sub (hr.mul (hdiv.pow 2))
  have heq : (fun B : ℝ => qubitRatio B a/B) =ᶠ[atTop]
      (fun B => 1/Qubit.polarization B-Qubit.polarization B*(a/B)^2) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    unfold qubitRatio
    have hrB := QubitNoGo.polarization_positive B hB
    field_simp
  apply Tendsto.congr' heq.symm
  simpa using h

theorem polarization_lt_one (B : ℝ) : Qubit.polarization B < 1 := by
  unfold Qubit.polarization
  apply (div_lt_one (by positivity : 0 < 1+Real.exp B)).mpr
  linarith

/-- A useful finite-parameter lower bound on the actual witness ratio. -/
theorem qubit_ratio_lower (B a : ℝ) (hB : 0 < B) :
    B-a^2/B < qubitRatio B a := by
  have hr := QubitNoGo.polarization_positive B hB
  have hr1 := polarization_lt_one B
  have hb : B < B/Qubit.polarization B := by
    apply (lt_div_iff₀ hr).mpr
    nlinarith
  have hc : Qubit.polarization B*a^2/B ≤ a^2/B := by
    apply div_le_div_of_nonneg_right _ hB.le
    nlinarith [sq_nonneg a]
  unfold qubitRatio
  linarith

/-- An elementary affine upper estimate on the verified exact coefficient.
Only the large-resource range is needed for asymptotic optimality. -/
theorem coefficient_le_add_two (x : ℝ) (hx : 2 ≤ x) :
    SharpScalar.coefficient x ≤ x+2 := by
  have hx0 : 0 < x := by linarith
  rw [SharpScalar.coefficient_formula x hx0.ne']
  have hd : 0 < Real.exp (-x)-1+x := by linarith [Real.exp_pos (-x)]
  apply (div_le_iff₀ hd).mpr
  have hp : 0 ≤ (x+2)*Real.exp (-x) := mul_nonneg (by linarith) (Real.exp_pos _).le
  nlinarith

/-- A coefficient valid in every nonzero finite dimension. -/
def UniformVarianceCoefficient (B Δ K : ℝ) : Prop :=
  ∀ (d : ℕ) (ρ σ : Matrix (Fin (d+1)) (Fin (d+1)) ℂ),
    AdmissiblePair ρ σ B Δ →
      Quantum.relativeVariance ρ σ ≤ K*Quantum.relativeEntropy ρ σ

theorem resource_coefficient_uniform (B Δ : ℝ) :
    UniformVarianceCoefficient B Δ (SharpScalar.coefficient (B+Δ)) := by
  intro d ρ σ h
  obtain ⟨hρ,hσ,htρ,htσ,⟨a,hlo,hhi⟩,hosc⟩ := h
  have hb := Oscillation.faithful_state_variance_bound hρ hσ a B Δ htρ htσ hlo hhi hosc
  nlinarith [sq_nonneg (Quantum.relativeEntropy ρ σ)]

theorem uniform_coefficient_mono (B Δ K K' : ℝ)
    (h : UniformVarianceCoefficient B Δ K) (hKK' : K ≤ K') :
    UniformVarianceCoefficient B Δ K' := by
  intro d ρ σ hp
  have hd := Oscillation.relativeEntropy_nonnegative hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
  exact (h d ρ σ hp).trans (mul_le_mul_of_nonneg_right hKK' hd)

theorem admissible_contrast_mono {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} {B Δ Δ' : ℝ} (h : AdmissiblePair ρ σ B Δ)
    (hΔ : Δ ≤ Δ') : AdmissiblePair ρ σ B Δ' := by
  obtain ⟨hρ,hσ,htρ,htσ,hb,b,hl,hu⟩ := h
  refine ⟨hρ,hσ,htρ,htσ,hb,b,hl,?_⟩
  exact hu.trans (algebraMap_mono (Matrix n n ℂ) (by linarith : b+Δ ≤ b+Δ'))

/-- Any uniform coefficient, even on an arbitrarily small positive contrast
neighborhood, is at least B/tanh(B/2). The lower obstruction is witnessed
by actual normalized faithful complex qubits. -/
theorem local_coefficient_necessary (B Δ K : ℝ) (hB : 0 < B) (hΔ : 0 < Δ)
    (hK : UniformVarianceCoefficient B Δ K) :
    B/Qubit.polarization B ≤ K := by
  by_contra hn
  have hk : K < B/Qubit.polarization B := lt_of_not_ge hn
  have he : ∀ᶠ a : ℝ in 𝓝 0, K < qubitRatio B a :=
    (qubit_ratio_small_contrast B).eventually (lt_mem_nhds hk)
  obtain ⟨η,hη,hball⟩ := Metric.eventually_nhds_iff.mp he
  let a := min (η/2) (min B (Δ/2))
  have ha : 0 < a := lt_min (by positivity) (lt_min hB (by positivity))
  have haη : a < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have haB : a ≤ B := (min_le_right _ _).trans (min_le_left _ _)
  have haΔ : 2*a ≤ Δ := by
    have hh : a ≤ Δ/2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hra : K < qubitRatio B a := hball (by simpa [Real.dist_eq, abs_of_pos ha] using haη)
  obtain ⟨ρ,σ,hp,_hspρ,_hspL,_hD,_hV,hd,hr⟩ := actual_qubit_witness B a hB ha haB
  have hbound := hK 1 ρ σ (admissible_contrast_mono hp haΔ)
  have hratio : Quantum.relativeVariance ρ σ / Quantum.relativeEntropy ρ σ ≤ K :=
    (div_le_iff₀ hd).mpr hbound
  rw [hr] at hratio
  linarith

/-- Quantified asymptotic optimality, simultaneously over all finite
dimensions and with actual complex qubit lower witnesses at exactly the
prescribed nonzero contrast. No supremum or existence of an optimizer is
assumed. -/
theorem asymptotically_sharp_resource_growth (Δ ε : ℝ) (hΔ : 0 < Δ) (hε : 0 < ε) :
    ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B →
      UniformVarianceCoefficient B Δ ((1+ε)*B) ∧
      ∃ ρ σ : C₂, AdmissiblePair ρ σ B Δ ∧
        spectrum ℝ (CFC.log ρ-CFC.log σ) = {-Δ/2,Δ/2} ∧
        0 < Quantum.relativeEntropy ρ σ ∧
        (1-ε)*B*Quantum.relativeEntropy ρ σ < Quantum.relativeVariance ρ σ := by
  let a := Δ/2
  let B₀ := max 2 (max a (max ((Δ+2)/ε) (a^2/ε)))
  refine ⟨B₀,?_⟩
  intro B hB₀
  have hB2 : 2 ≤ B := (le_max_left _ _).trans hB₀
  have hB : 0 < B := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have haB : a ≤ B := (le_max_left a _).trans ((le_max_right 2 _).trans hB₀)
  have hupper : (Δ+2)/ε ≤ B :=
    (le_max_left _ _).trans ((le_max_right a _).trans ((le_max_right 2 _).trans hB₀))
  have hlower : a^2/ε ≤ B :=
    (le_max_right _ _).trans ((le_max_right a _).trans ((le_max_right 2 _).trans hB₀))
  have hup : Δ+2 ≤ ε*B := by simpa [mul_comm] using (div_le_iff₀ hε).mp hupper
  have hlo : a^2 ≤ ε*B := by simpa [mul_comm] using (div_le_iff₀ hε).mp hlower
  have hlo2 : a^2 ≤ ε*B^2 := by
    have hm : ε*B ≤ ε*B^2 := by
      nlinarith [mul_nonneg hε.le (mul_nonneg hB.le (show 0 ≤ B-1 by linarith))]
    exact hlo.trans hm
  constructor
  · apply uniform_coefficient_mono B Δ (SharpScalar.coefficient (B+Δ)) ((1+ε)*B)
      (resource_coefficient_uniform B Δ)
    have hc := coefficient_le_add_two (B+Δ) (by linarith)
    nlinarith
  · obtain ⟨ρ,σ,hp,_hspρ,hspL,_hD,_hV,hd,hr⟩ := actual_qubit_witness B a hB ha haB
    have hΔeq : 2*a = Δ := by dsimp [a]; ring
    rw [hΔeq] at hp
    refine ⟨ρ,σ,hp,?_,hd,?_⟩
    · simpa [a, neg_div] using hspL
    · have hsmall : a^2/B ≤ ε*B := (div_le_iff₀ hB).mpr (by nlinarith [hlo2])
      have hratio : (1-ε)*B < Quantum.relativeVariance ρ σ / Quantum.relativeEntropy ρ σ := by
        rw [hr]
        have hq := qubit_ratio_lower B a hB
        nlinarith
      exact (lt_div_iff₀ hd).mp hratio

end
end InformationUnification.PhysicalSharpness
