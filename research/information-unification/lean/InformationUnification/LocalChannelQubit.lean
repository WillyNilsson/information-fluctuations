import InformationUnification.PhysicalSharpness
import InformationUnification.LocalChannel
import InformationUnification.QuantumFourier
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Symmetric faithful binary qubit channels

The average output, its CFC logarithm, the Holevo information and the joint
information variance are computed from the actual complex density matrices.
The equally weighted prior is certified to maximize Holevo information over
all binary input priors.
-/

namespace InformationUnification.LocalChannelQubit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix Finset Real Filter
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

local notation "C₂" => Matrix (Fin 2) (Fin 2) ℂ

def prior : Fin 2 → ℝ := fun _ => 1/2

def output (B c s : ℝ) : Fin 2 → C₂ :=
  ![QubitNoGo.complexify (Qubit.state B c s),
    QubitNoGo.complexify (Qubit.state B c (-s))]

def probabilities (B c : ℝ) : Fin 2 → ℝ :=
  ![(1+Qubit.polarization B*c)/2,(1-Qubit.polarization B*c)/2]

def average (B c : ℝ) : C₂ := diagonal (fun j => (probabilities B c j : ℂ))

def logPlus (B c : ℝ) : ℝ := log ((1+Qubit.polarization B*c)/2)
def logMinus (B c : ℝ) : ℝ := log ((1-Qubit.polarization B*c)/2)
def center (B c : ℝ) : ℝ := (logPlus B c+logMinus B c)/2
def gap (B c : ℝ) : ℝ := (logPlus B c-logMinus B c)/2
def drift (B c : ℝ) : ℝ := B/2-c*gap B c

def information (B c : ℝ) : ℝ :=
  Qubit.logCenter B-center B c+Qubit.polarization B*drift B c

def variance (B c : ℝ) : ℝ :=
  (B/2)^2+(gap B c)^2-B*c*gap B c-(Qubit.polarization B*drift B c)^2

theorem prior_nonnegative (x : Fin 2) : 0 ≤ prior x := by norm_num [prior]
theorem prior_sum : ∑ x, prior x=1 := by norm_num [prior,Fin.sum_univ_succ]

theorem output_posDef (B c s : ℝ) (x : Fin 2) : (output B c s x).PosDef := by
  fin_cases x <;>
    exact QubitNoGo.complexify_posDef _ (Qubit.state_posDef _ _ _)

theorem output_trace (B c s : ℝ) (hcircle : c^2+s^2=1) (x : Fin 2) :
    (output B c s x).trace=1 := by
  have hcircle' : c^2+(-s)^2=1 := by simpa using hcircle
  fin_cases x
  · change (QubitNoGo.complexify (Qubit.state B c s)).trace=1
    rw [QubitNoGo.complexify_trace,Qubit.state_trace B c s hcircle]
    rfl
  · change (QubitNoGo.complexify (Qubit.state B c (-s))).trace=1
    rw [QubitNoGo.complexify_trace,Qubit.state_trace B c (-s) hcircle']
    rfl

theorem averageState_eq (B c s : ℝ) (hcircle : c^2+s^2=1) :
    Channel.averageState prior (output B c s)=average B c := by
  have hcircle' : c^2+(-s)^2=1 := by simpa using hcircle
  unfold Channel.averageState
  rw [Fin.sum_univ_two]
  change (1/2:ℝ) • QubitNoGo.complexify (Qubit.state B c s)+
    (1/2:ℝ) • QubitNoGo.complexify (Qubit.state B c (-s))=average B c
  rw [Qubit.state_entries B c s hcircle,Qubit.state_entries B c (-s) hcircle']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QubitNoGo.complexify,average,probabilities,Matrix.smul_apply,
      Complex.real_smul] <;> ring

theorem average_log (B c : ℝ) : CFC.log (average B c)=
    diagonal ![(logPlus B c:ℂ),(logMinus B c:ℂ)] := by
  unfold average CFC.log
  rw [QuantumFourier.cfc_diagonal_real]
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem actual_row_information (B c s : ℝ) (hcircle : c^2+s^2=1) :
    Quantum.relativeEntropy (QubitNoGo.complexify (Qubit.state B c s)) (average B c)=
      information B c := by
  unfold Quantum.relativeEntropy
  rw [QubitNoGo.complexify_log _ (Qubit.state_posDef B c s),Qubit.state_log,
    average_log,Qubit.state_entries B c s hcircle]
  simp [QubitNoGo.complexify,Qubit.logState,Qubit.pauli,Matrix.trace,Matrix.diag,
    Matrix.mul_apply,Fin.sum_univ_succ,Matrix.algebraMap_matrix_apply,
    Matrix.smul_apply,information,center,gap,drift]
  linear_combination (Qubit.polarization B*B/2)*hcircle

private theorem actual_row_variance (B c s : ℝ) (hcircle : c^2+s^2=1) :
    Quantum.relativeVariance (QubitNoGo.complexify (Qubit.state B c s)) (average B c)=
      variance B c := by
  unfold Quantum.relativeVariance
  rw [actual_row_information B c s hcircle,
    QubitNoGo.complexify_log _ (Qubit.state_posDef B c s),Qubit.state_log,
    average_log,Qubit.state_entries B c s hcircle]
  simp [QubitNoGo.complexify,Qubit.logState,Qubit.pauli,Matrix.trace,Matrix.diag,
    Matrix.mul_apply,Fin.sum_univ_succ,Matrix.algebraMap_matrix_apply,
    Matrix.smul_apply,pow_two,information,center,gap,drift,variance]
  linear_combination ((B/2)^2+Qubit.polarization B*B*
    (Qubit.logCenter B-(logPlus B c+logMinus B c)/2))*hcircle

theorem row_information (B c s : ℝ) (hcircle : c^2+s^2=1) (x : Fin 2) :
    Quantum.relativeEntropy (output B c s x) (Channel.averageState prior (output B c s))=
      information B c := by
  rw [averageState_eq B c s hcircle]
  fin_cases x
  · exact actual_row_information B c s hcircle
  · exact actual_row_information B c (-s) (by simpa using hcircle)

theorem row_variance (B c s : ℝ) (hcircle : c^2+s^2=1) (x : Fin 2) :
    Quantum.relativeVariance (output B c s x) (Channel.averageState prior (output B c s))=
      variance B c := by
  rw [averageState_eq B c s hcircle]
  fin_cases x
  · exact actual_row_variance B c s hcircle
  · exact actual_row_variance B c (-s) (by simpa using hcircle)

theorem channel_information (B c s : ℝ) (hcircle : c^2+s^2=1) :
    Channel.information prior (output B c s)=information B c := by
  simp only [Channel.information,row_information B c s hcircle,← sum_mul,prior_sum,one_mul]

theorem channel_variance (B c s : ℝ) (hcircle : c^2+s^2=1) :
    Channel.informationVariance prior (output B c s)=variance B c := by
  simp only [Channel.informationVariance,row_information B c s hcircle,
    row_variance B c s hcircle,channel_information B c s hcircle,← sum_mul,prior_sum,one_mul]
  ring

/-- The symmetric prior achieves the actual Holevo capacity of this
binary channel, rather than only defining a convenient input average. -/
theorem capacity_attained (B c s : ℝ) (hcircle : c^2+s^2=1) :
    Channel.information prior (output B c s)=information B c ∧
      ∀ p : Fin 2 → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x=1) →
        Channel.information p (output B c s) ≤ information B c := by
  have hh := QuantumBudgetPSD.balanced_maximizes_information prior (output B c s)
    (information B c) prior_nonnegative prior_sum
    (fun x => (output_posDef B c s x).posSemidef) (output_trace B c s hcircle)
    (Channel.averageState_posDef prior (output B c s) prior_nonnegative prior_sum
      (output_posDef B c s)) (row_information B c s hcircle)
  exact ⟨hh.1,by simpa only [hh.1] using hh.2⟩

theorem logPlus_one (B : ℝ) : logPlus B 1=Qubit.logCenter B+B/2 := by
  have hd : 1+exp B ≠ 0 := by positivity
  have he : (1+Qubit.polarization B*1)/2=exp B/(1+exp B) := by
    unfold Qubit.polarization
    field_simp
    ring
  unfold logPlus
  rw [he,log_div (exp_ne_zero B) hd,log_exp]
  unfold Qubit.logCenter
  ring

theorem logMinus_one (B : ℝ) : logMinus B 1=Qubit.logCenter B-B/2 := by
  have hd : 1+exp B ≠ 0 := by positivity
  have he : (1-Qubit.polarization B*1)/2=1/(1+exp B) := by
    unfold Qubit.polarization
    field_simp
    ring
  unfold logMinus
  rw [he,log_div one_ne_zero hd,log_one]
  unfold Qubit.logCenter
  ring

theorem center_one (B : ℝ) : center B 1=Qubit.logCenter B := by
  rw [center,logPlus_one,logMinus_one]
  ring

theorem gap_one (B : ℝ) : gap B 1=B/2 := by
  rw [gap,logPlus_one,logMinus_one]
  ring

theorem information_one (B : ℝ) : information B 1=0 := by
  simp [information,center_one,drift,gap_one]

theorem variance_one (B : ℝ) : variance B 1=0 := by
  rw [variance,drift,gap_one]
  ring

/-- Moving the two rows apart from their common value has nonzero first
information derivative when parameterized by `c=1-h`. -/
theorem information_derivative_zero (B : ℝ) (hB : 0 < B) :
    HasDerivAt (fun h : ℝ => information B (1-h)) (Qubit.polarization B*B/2) 0 := by
  let r := Qubit.polarization B
  have hr : 0 < r := QubitNoGo.polarization_positive B hB
  have hr1 : r < 1 := PhysicalSharpness.polarization_lt_one B
  have hp : (1+r) ≠ 0 := by positivity
  have hm : (1-r) ≠ 0 := by linarith
  have hd : HasDerivAt (fun h : ℝ => 1-h) (-1) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_sub 1
  have hlp : HasDerivAt (fun h : ℝ => logPlus B (1-h)) (-r/(1+r)) 0 := by
    have hh := (((hd.const_mul r).const_add 1).div_const 2).log
      (by dsimp; exact div_ne_zero (by simpa using hp) (by norm_num))
    convert! hh using 1
    simp only [sub_zero,mul_one,mul_neg_one]
    field_simp
  have hlm : HasDerivAt (fun h : ℝ => logMinus B (1-h)) (r/(1-r)) 0 := by
    have hh := (((hd.const_mul r).const_sub 1).div_const 2).log
      (by dsimp; exact div_ne_zero (by simpa using hm) (by norm_num))
    convert! hh using 1
    simp only [sub_zero,mul_one,mul_neg_one,neg_neg]
    field_simp
  have hcenter := (hlp.add hlm).div_const 2
  have hgap := (hlp.sub hlm).div_const 2
  have hdrift := (hd.mul hgap).const_sub (B/2)
  have hh := (hcenter.const_sub (Qubit.logCenter B)).add (hdrift.const_mul r)
  convert! hh using 1
  simp only [Pi.sub_apply,sub_zero,logPlus_one,logMinus_one]
  change r*B/2=_
  field_simp
  ring

theorem variance_derivative_zero (B : ℝ) (hB : 0 < B) :
    HasDerivAt (fun h : ℝ => variance B (1-h)) (B^2/2) 0 := by
  let r := Qubit.polarization B
  have hr : 0 < r := QubitNoGo.polarization_positive B hB
  have hr1 : r < 1 := PhysicalSharpness.polarization_lt_one B
  have hp : (1+r) ≠ 0 := by positivity
  have hm : (1-r) ≠ 0 := by linarith
  have hd : HasDerivAt (fun h : ℝ => 1-h) (-1) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_sub 1
  have hlp : HasDerivAt (fun h : ℝ => logPlus B (1-h)) (-r/(1+r)) 0 := by
    have hh := (((hd.const_mul r).const_add 1).div_const 2).log
      (by dsimp; exact div_ne_zero (by simpa using hp) (by norm_num))
    convert! hh using 1
    simp only [sub_zero,mul_one,mul_neg_one]
    field_simp
  have hlm : HasDerivAt (fun h : ℝ => logMinus B (1-h)) (r/(1-r)) 0 := by
    have hh := (((hd.const_mul r).const_sub 1).div_const 2).log
      (by dsimp; exact div_ne_zero (by simpa using hm) (by norm_num))
    convert! hh using 1
    simp only [sub_zero,mul_one,mul_neg_one,neg_neg]
    field_simp
  have hg : HasDerivAt (fun h : ℝ => gap B (1-h))
      ((-r/(1+r)-r/(1-r))/2) 0 := (hlp.sub hlm).div_const 2
  have hdrift := (hd.mul hg).const_sub (B/2)
  have hh := (((hg.pow 2).const_add ((B/2)^2)).sub
    ((hd.mul hg).const_mul B)).sub ((hdrift.const_mul r).pow 2)
  convert! hh using 1
  · funext h
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
    dsimp only [variance,drift,r]
    ring
  · simp only [Pi.mul_apply,sub_zero,gap_one]
    ring

/-- The actual channel formulas have the same sharp local ratio as the
state-pair problem. A right-hand limit supplies nonzero nearby channels. -/
theorem ratio_tendsto_zero (B : ℝ) (hB : 0 < B) :
    Tendsto (fun h : ℝ => variance B (1-h)/information B (1-h))
      (𝓝[>] 0) (𝓝 (B/Qubit.polarization B)) := by
  have hd := (information_derivative_zero B hB).tendsto_slope_zero_right
  have hv := (variance_derivative_zero B hB).tendsto_slope_zero_right
  have hr := QubitNoGo.polarization_positive B hB
  simp only [zero_add,sub_zero,information_one,variance_one,smul_eq_mul] at hd hv
  have hh := hv.div hd (by positivity : Qubit.polarization B*B/2 ≠ 0)
  have he : (B^2/2)/(Qubit.polarization B*B/2)=B/Qubit.polarization B := by field_simp
  rw [he] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := ne_of_gt hh
  change (h⁻¹*variance B (1-h))/(h⁻¹*information B (1-h)) = _
  exact mul_div_mul_left _ _ (inv_ne_zero hh0)

theorem information_positive_eventually (B : ℝ) (hB : 0 < B) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < information B (1-h) := by
  have hd := (information_derivative_zero B hB).tendsto_slope_zero_right
  simp only [zero_add,sub_zero,information_one,smul_eq_mul] at hd
  have hr := QubitNoGo.polarization_positive B hB
  have hp : 0 < Qubit.polarization B*B/2 := by positivity
  filter_upwards [hd.eventually (lt_mem_nhds hp),self_mem_nhdsWithin] with h hh hpos
  exact ((mul_pos_iff.mp hh).resolve_right
    (fun hn => (not_lt_of_ge (inv_nonneg.mpr hpos.le)) hn.1)).2

private theorem qubit_background (B c s : ℝ) (hB : 0 ≤ B) (hcircle : c^2+s^2=1) :
    PhysicalSharpness.HasBackgroundBound
      (QubitNoGo.complexify (Qubit.state B c s)) B := by
  have hsp : spectrum ℝ (CFC.log (QubitNoGo.complexify (Qubit.state B c s))) =
      {Qubit.logCenter B-B/2,Qubit.logCenter B+B/2} := by
    rw [QubitNoGo.complexify_log _ (Qubit.state_posDef B c s),
      QubitNoGo.complexify_spectrum,Qubit.state_log_spectrum B c s hcircle]
  refine ⟨Qubit.logCenter B-B/2,?_,?_⟩
  · apply (algebraMap_le_iff_le_spectrum IsSelfAdjoint.log).mpr
    intro x hx
    rw [hsp] at hx
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · exact le_of_eq hx.symm
    · have hx' := Set.mem_singleton_iff.mp hx
      rw [hx']
      linarith
  · apply (le_algebraMap_iff_spectrum_le IsSelfAdjoint.log).mpr
    intro x hx
    rw [hsp] at hx
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · rw [hx]
      linarith
    · have hx' := Set.mem_singleton_iff.mp hx
      rw [hx']
      linarith

private theorem qubit_contrast (B c s Δ : ℝ) (hBs : 0 ≤ B*s) (hΔ : 2*B*s ≤ Δ) :
    Oscillation.HasLogOscillationBound (QubitNoGo.complexify (Qubit.state B c s))
      (QubitNoGo.complexify (Qubit.state B c (-s))) Δ := by
  have hsp : spectrum ℝ
      (CFC.log (QubitNoGo.complexify (Qubit.state B c s))-
        CFC.log (QubitNoGo.complexify (Qubit.state B c (-s)))) = {-(B*s),B*s} := by
    rw [QubitNoGo.complexify_log _ (Qubit.state_posDef B c s),
      QubitNoGo.complexify_log _ (Qubit.state_posDef B c (-s)),
      ← map_sub,QubitNoGo.complexify_spectrum,Qubit.log_difference_spectrum]
  have hL : IsSelfAdjoint (CFC.log (QubitNoGo.complexify (Qubit.state B c s))-
        CFC.log (QubitNoGo.complexify (Qubit.state B c (-s)))) :=
    IsSelfAdjoint.log.sub IsSelfAdjoint.log
  refine ⟨-(B*s),?_,?_⟩
  · apply (algebraMap_le_iff_le_spectrum hL).mpr
    intro x hx
    rw [hsp] at hx
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · exact le_of_eq hx.symm
    · have hx' := Set.mem_singleton_iff.mp hx
      rw [hx']
      linarith
  · apply (le_algebraMap_iff_spectrum_le hL).mpr
    intro x hx
    rw [hsp] at hx
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · rw [hx]
      linarith
    · have hx' := Set.mem_singleton_iff.mp hx
      rw [hx']
      linarith

private theorem oscillation_symm {ρ σ : C₂} {Δ : ℝ}
    (h : Oscillation.HasLogOscillationBound ρ σ Δ) :
    Oscillation.HasLogOscillationBound σ ρ Δ := by
  obtain ⟨b,hlo,hhi⟩ := h
  refine ⟨-(b+Δ),?_,?_⟩
  · simpa only [map_neg,neg_sub] using neg_le_neg hhi
  · have he : -(b+Δ)+Δ= -b := by ring
    rw [he,map_neg]
    simpa only [neg_sub] using neg_le_neg hlo

/-- The two actual channel rows obey the required physical resource
bounds; the allowed contrast may include slack. -/
theorem admissible (B c s Δ : ℝ) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hcircle : c^2+s^2=1) (hΔ : 2*B*s ≤ Δ) :
    LocalChannel.AdmissibleEnsemble prior (output B c s) B Δ := by
  have hBs : 0 ≤ B*s := mul_nonneg hB hs
  have hΔ0 : 0 ≤ Δ := le_trans (by positivity) hΔ
  have hcross := qubit_contrast B c s Δ hBs hΔ
  refine ⟨prior_nonnegative,prior_sum,output_posDef B c s,output_trace B c s hcircle,?_,?_⟩
  · intro x
    fin_cases x
    · exact qubit_background B c s hB hcircle
    · exact qubit_background B c (-s) hB (by simpa using hcircle)
  · intro x y
    fin_cases x <;> fin_cases y
    · refine ⟨0,?_,?_⟩
      · simp
      · simpa only [sub_self,map_zero,zero_add] using
          algebraMap_mono C₂ hΔ0
    · exact hcross
    · exact oscillation_symm hcross
    · refine ⟨0,?_,?_⟩
      · simp
      · simpa only [sub_self,map_zero,zero_add] using
          algebraMap_mono C₂ hΔ0

/-- A fully physical sharpness witness: a faithful binary qubit channel,
arbitrarily small prescribed pairwise contrast, positive capacity, and a
variance-to-capacity ratio above any smaller candidate coefficient. -/
theorem actual_sharp_channel_witness (B Δ K : ℝ)
    (hB : 0 < B) (hΔ : 0 < Δ) (hK : K < B/Qubit.polarization B) :
    ∃ c s : ℝ,
      LocalChannel.AdmissibleEnsemble prior (output B c s) B Δ ∧
      0 < Channel.information prior (output B c s) ∧
      K*Channel.information prior (output B c s) <
        Channel.informationVariance prior (output B c s) ∧
      (∀ p : Fin 2 → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x=1) →
        Channel.information p (output B c s) ≤ Channel.information prior (output B c s)) := by
  have hratio : ∀ᶠ h : ℝ in 𝓝[>] 0,
      K < variance B (1-h)/information B (1-h) :=
    (ratio_tendsto_zero B hB).eventually (lt_mem_nhds hK)
  have hc : Continuous (fun h : ℝ => 2*B*sqrt (1-(1-h)^2)) := by fun_prop
  have ht : Tendsto (fun h : ℝ => 2*B*sqrt (1-(1-h)^2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcontrast : ∀ᶠ h : ℝ in 𝓝[>] 0, 2*B*sqrt (1-(1-h)^2) < Δ :=
    ht.eventually (gt_mem_nhds hΔ)
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨h,hh⟩ := (hratio.and ((information_positive_eventually B hB).and
    (hcontrast.and (hsmall.and self_mem_nhdsWithin)))).exists
  obtain ⟨hr,hi,hc,hhi,hlo⟩ := hh
  let c := 1-h
  let s := sqrt (1-c^2)
  have hrad : 0 ≤ 1-c^2 := by dsimp [c]; nlinarith [hlo]
  have hcircle : c^2+s^2=1 := by rw [Real.sq_sqrt hrad]; ring
  refine ⟨c,s,admissible B c s Δ hB.le (sqrt_nonneg _) hcircle hc.le,?_,?_,?_⟩
  · simpa only [channel_information B c s hcircle] using hi
  · rw [channel_information B c s hcircle,channel_variance B c s hcircle]
    exact (lt_div_iff₀ hi).mp hr
  · have hh := (capacity_attained B c s hcircle).2
    simpa only [channel_information B c s hcircle] using hh

theorem local_coefficient_necessary (B Δ K : ℝ) (hB : 0 < B) (hΔ : 0 < Δ)
    (hK : LocalChannel.UniformChannelCoefficient B Δ K) :
    B/Qubit.polarization B ≤ K := by
  by_contra hn
  obtain ⟨c,s,ha,_hi,hv,_hcap⟩ := actual_sharp_channel_witness B Δ K hB hΔ (lt_of_not_ge hn)
  exact (not_lt_of_ge (hK 2 2 prior (output B c s) ha)) hv

/-- Exact local channel coefficient at every positive background width.
The lower examples have a prior that achieves the actual Holevo capacity. -/
theorem exact_local_channel_coefficient (B : ℝ) (hB : 0 < B) :
    (∀ ε > 0, ∃ Δ > 0, LocalChannel.UniformChannelCoefficient B Δ
      (B/Qubit.polarization B+ε)) ∧
    (∀ Δ K : ℝ, 0 < Δ → LocalChannel.UniformChannelCoefficient B Δ K →
      B/Qubit.polarization B ≤ K) := by
  constructor
  · intro ε hε
    simpa only [LocalCanonical.local_limit_coefficient B hB] using
      LocalChannel.local_coefficient_sufficient B ε hB.le hε
  · intro Δ K hΔ hK
    exact local_coefficient_necessary B Δ K hB hΔ hK

/-- Restriction to actual priors attaining the maximum Holevo information
over the complete input simplex. This definition contains no existence or
coding-theorem assumption. -/
def UniformCapacityCoefficient (B Δ K : ℝ) : Prop :=
  ∀ (m d : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix (Fin d) (Fin d) ℂ),
    LocalChannel.AdmissibleEnsemble p ρ B Δ →
    (∀ p' : Fin m → ℝ, (∀ x, 0 ≤ p' x) → (∑ x, p' x=1) →
      Channel.information p' ρ ≤ Channel.information p ρ) →
    Channel.informationVariance p ρ ≤ K*Channel.information p ρ

theorem capacity_coefficient_sufficient (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ Δ > 0, UniformCapacityCoefficient B Δ (B/Qubit.polarization B+ε) := by
  obtain ⟨Δ,hΔ,h⟩ := (exact_local_channel_coefficient B hB).1 ε hε
  exact ⟨Δ,hΔ,fun m d p ρ ha _ => h m d p ρ ha⟩

theorem capacity_coefficient_necessary (B Δ K : ℝ) (hB : 0 < B) (hΔ : 0 < Δ)
    (hK : UniformCapacityCoefficient B Δ K) : B/Qubit.polarization B ≤ K := by
  by_contra hn
  obtain ⟨c,s,ha,_hi,hv,hcap⟩ := actual_sharp_channel_witness B Δ K hB hΔ (lt_of_not_ge hn)
  exact (not_lt_of_ge (hK 2 2 prior (output B c s) ha hcap)) hv

/-- The same optimal local coefficient holds after restricting to
capacity-achieving priors. Both sides use actual finite quantum channels. -/
theorem exact_local_capacity_coefficient (B : ℝ) (hB : 0 < B) :
    (∀ ε > 0, ∃ Δ > 0, UniformCapacityCoefficient B Δ
      (B/Qubit.polarization B+ε)) ∧
    (∀ Δ K : ℝ, 0 < Δ → UniformCapacityCoefficient B Δ K →
      B/Qubit.polarization B ≤ K) := by
  exact ⟨fun ε hε => capacity_coefficient_sufficient B ε hB hε,
    fun Δ K hΔ hK => capacity_coefficient_necessary B Δ K hB hΔ hK⟩

end
end InformationUnification.LocalChannelQubit
