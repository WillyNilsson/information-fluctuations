import InformationUnification.QuantumSupport
import InformationUnification.QuantumFourier
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace InformationUnification.QuantumAsymptotics
open Real Filter
open scoped Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

def cutoff (t L : ℝ) : ℝ := L - (2/t) * log L
def normalizedEnvelope (C t L : ℝ) : ℝ :=
  L^(-1-t) / C^(1-t) + (L / (cutoff t L - 1))^(1-t)

theorem cutoff_ratio_tendsto (t : ℝ) :
    Tendsto (fun L : ℝ => (cutoff t L - 1)/L) atTop (𝓝 1) := by
  have hl : Tendsto (fun L : ℝ => log L / L) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hi : Tendsto (fun L : ℝ => 1/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).sub (hl.const_mul (2/t))).sub hi
  simp only [mul_zero, sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  unfold cutoff
  field_simp [hL.ne']

theorem normalizedEnvelope_tendsto (C t : ℝ) (ht : 0 < t) :
    Tendsto (fun L : ℝ => normalizedEnvelope C t L) atTop (𝓝 1) := by
  have ha : Tendsto (fun L : ℝ => L^(-1-t) / C^(1-t)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (by linarith : 0 < 1+t)).div_const (C^(1-t))
    simpa only [neg_add, sub_eq_add_neg, zero_div] using hh
  have hb : Tendsto (fun L : ℝ => (L/(cutoff t L-1))^(1-t)) atTop (𝓝 1) := by
    have hh := (cutoff_ratio_tendsto t).inv₀ (by norm_num : (1:ℝ) ≠ 0)
    simp only [inv_one, inv_div] at hh
    simpa using hh.rpow_const (Or.inl (by norm_num : (1:ℝ) ≠ 0))
  simpa only [normalizedEnvelope, zero_add] using ha.add hb

theorem cutoff_eventually_gt_one (t : ℝ) : ∀ᶠ L : ℝ in atTop, 1 < cutoff t L := by
  have hh := (cutoff_ratio_tendsto t).eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hh,eventually_gt_atTop (0 : ℝ)] with L hr hL
  have hp := (div_pos_iff.mp hr).resolve_right (by intro h; linarith)
  linarith [hp.1]

theorem head_identity (t L : ℝ) (ht : 0 < t) (hL : 0 < L) :
    (exp (cutoff t L))^t = (exp L)^t * L^(-2 : ℝ) := by
  rw [← exp_mul, ← exp_mul, Real.rpow_def_of_pos hL, ← exp_add]
  congr 1
  unfold cutoff
  field_simp [ht.ne']
  ring

/-- The finite head/tail bound has an explicit normalization tending to one. -/
theorem normalized_bound_identity (C t L : ℝ) (hC : 0 < C) (ht : 0 < t)
    (hL : 0 < L) (hk : 1 < cutoff t L) :
    (((exp (cutoff t L))^t + (C/(cutoff t L-1))^(1-t) * (exp L)^t) * L^(1-t)) /
      ((exp L)^t * C^(1-t)) = normalizedEnvelope C t L := by
  have hK : 0 < cutoff t L-1 := by linarith
  have hE : (exp L)^t ≠ 0 := (Real.rpow_pos_of_pos (exp_pos _) _).ne'
  have hCp : C^(1-t) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
  have hKp : (cutoff t L-1)^(1-t) ≠ 0 := (Real.rpow_pos_of_pos hK _).ne'
  have he : L^(-2 : ℝ) * L^(1-t) = L^(-1-t) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  rw [head_identity t L ht hL, Real.div_rpow hC.le hK.le]
  unfold normalizedEnvelope
  rw [Real.div_rpow hL.le hK.le]
  have hh : (((exp L)^t * L^(-2 : ℝ) + C^(1-t)/(cutoff t L-1)^(1-t) * (exp L)^t) * L^(1-t)) /
      ((exp L)^t * C^(1-t)) =
      (L^(-2 : ℝ)*L^(1-t))/C^(1-t) + L^(1-t)/(cutoff t L-1)^(1-t) := by
    field_simp [hE,hCp,hKp]
  rw [hh,he]

theorem normalized_likelihood_bound {I : Type*} [Fintype I] {q r : I → ℝ}
    (hlaw : InformationBudget.LikelihoodLaw q r) {C t d : ℝ}
    (hC : 0 < C) (ht : 0 < t) (ht1 : t ≤ 1) (hd : 1 < d)
    (hD : InformationBudget.information q r = C)
    (hsecond : InformationBudget.orderTwo q r ≤ d)
    (hk : 1 < cutoff t (log d)) :
    InformationBudget.moment q r t * (log d)^(1-t) / (d^t * C^(1-t)) ≤
      normalizedEnvelope C t (log d) := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd
  have hL : 0 < log d := log_pos hd
  have hraw := InformationBudget.fractional_moment_bound hlaw ht ht1 hk hsecond
  rw [hD] at hraw
  have hid := normalized_bound_identity C t (log d) hC ht hL hk
  rw [exp_log hd0] at hid
  rw [← hid]
  apply div_le_div_of_nonneg_right
  · exact mul_le_mul_of_nonneg_right hraw (Real.rpow_nonneg hL.le _)
  · exact mul_nonneg (Real.rpow_nonneg hd0.le _) (Real.rpow_nonneg hC.le _)

/-- A single explicit asymptotic envelope controls every finite likelihood
law with information C and a second-moment budget d. -/
theorem eventual_likelihood_upper_bound (C t ε : ℝ)
    (hC : 0 < C) (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) :
    ∃ d₀ : ℝ, ∀ d : ℝ, d₀ ≤ d →
      ∀ {I : Type*} [Fintype I] (q r : I → ℝ),
        InformationBudget.LikelihoodLaw q r → InformationBudget.information q r = C →
        InformationBudget.orderTwo q r ≤ d →
        InformationBudget.moment q r t * (log d)^(1-t) / (d^t*C^(1-t)) ≤ 1+ε := by
  have hlim := (normalizedEnvelope_tendsto C t ht).comp Real.tendsto_log_atTop
  have he : ∀ᶠ d : ℝ in atTop, normalizedEnvelope C t (log d) < 1+ε :=
    hlim.eventually (Iio_mem_nhds (by linarith : (1:ℝ) < 1+ε))
  have hk : ∀ᶠ d : ℝ in atTop, 1 < cutoff t (log d) :=
    Real.tendsto_log_atTop.eventually (cutoff_eventually_gt_one t)
  have hall : ∀ᶠ d : ℝ in atTop,
      1 < d ∧ 1 < cutoff t (log d) ∧ normalizedEnvelope C t (log d) < 1+ε := by
    filter_upwards [eventually_gt_atTop (1:ℝ),hk,he] with d hd hdk hde
    exact ⟨hd,hdk,hde⟩
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.mp hall
  refine ⟨d₀,?_⟩
  intro d hd I _ q r hlaw hD hsecond
  obtain ⟨hd1,hdk,hde⟩ := hd₀ d hd
  exact (normalized_likelihood_bound hlaw hC ht ht1 hd1 hD hsecond hdk).trans hde.le

/-- The leading upper constant is one for actual quantum ensembles at
fixed positive information. Pure states, zero priors, and singular average
states are included. No capacity-optimality assumption is needed. -/
theorem eventual_quantum_upper_bound (C t ε : ℝ)
    (hC : 0 < C) (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) :
    ∃ d₀ : ℝ, ∀ {n X : Type*} [Fintype n] [DecidableEq n] [Fintype X],
      d₀ ≤ (Fintype.card n : ℝ) →
      ∀ (p : X → ℝ) (ρ : X → Matrix n n ℂ),
        (∀ x, 0 ≤ p x) → (∑ x, p x = 1) →
        (∀ x, (ρ x).PosSemidef) → (∀ x, (ρ x).trace = 1) →
        Channel.information p ρ = C →
        Channel.petzMoment p ρ t * (log (Fintype.card n))^(1-t) /
          ((Fintype.card n : ℝ)^t*C^(1-t)) ≤ 1+ε := by
  obtain ⟨d₀,hd₀⟩ := eventual_likelihood_upper_bound C t ε hC ht ht1 hε
  refine ⟨d₀,?_⟩
  intro n X _ _ _ hd p ρ hp hunit hρ htrace hCeq
  obtain ⟨q,r,hlaw,hD,hM,hsecond⟩ :=
    QuantumSupport.ensemble_likelihood_representation p ρ hp hunit hρ htrace
  have hh := hd₀ (Fintype.card n) hd q r hlaw (hD.trans hCeq) hsecond
  rwa [hM t ht.le] at hh

/-- At every prescribed positive capacity up to log N, the quantum
order-two maximum equals N: a globally capacity-achieving pure-state
ensemble attains N, and every normalized PSD ensemble in that dimension
has moment at most N. The universal upper statement allows any input
alphabet and any prior, including singular average states. -/
theorem exact_fixed_capacity_orderTwo (N : ℕ) [NeZero N] (C : ℝ)
    (hC : 0 < C) (hupper : C ≤ log N) :
    (∀ {X : Type*} [Fintype X] (p : X → ℝ)
      (ρ : X → Matrix (ZMod N) (ZMod N) ℂ),
      (∀ x, 0 ≤ p x) → (∀ x, (ρ x).PosSemidef) →
      (∀ x, (ρ x).trace = 1) → Channel.petzMoment p ρ 1 ≤ N) ∧
    ∃ q : ZMod N → ℝ, (∀ j, 0 < q j) ∧ (∑ j, q j = 1) ∧
      Channel.information QuantumFourier.prior (QuantumFourier.state q) = C ∧
      (∀ p : ZMod N → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x = 1) →
        Channel.information p (QuantumFourier.state q) ≤ C) ∧
      Channel.petzMoment QuantumFourier.prior (QuantumFourier.state q) 1 = N := by
  refine ⟨?_,QuantumFourier.exists_capacity_attaining_ensemble C hC hupper⟩
  intro X _ p ρ hp hρ htrace
  simpa only [ZMod.card] using
    QuantumDimension.ensemble_orderTwo_le_dimension p ρ hp hρ htrace

/-- Zero information forces every likelihood moment to equal one. This
also records the discontinuous endpoint excluded from the positive-capacity
order-two saturation theorem. -/
theorem likelihood_moment_at_zero_information {I : Type*} [Fintype I]
    {q r : I → ℝ} (hlaw : InformationBudget.LikelihoodLaw q r)
    (hD : InformationBudget.information q r = 0) (t : ℝ) :
    InformationBudget.moment q r t = 1 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ (Finset.univ : Finset I)) => mul_nonneg (hlaw.reference_nonneg i)
      (Extensions.Dispersion.phi_nonneg _ (hlaw.ratio_nonneg i)))).mp hD
  unfold InformationBudget.moment
  rw [← hlaw.reference_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hq : q i = 0
  · simp [hq]
  · have hphi := (mul_eq_zero.mp (hz i hi)).resolve_left hq
    have hr := (Capacity.phi_eq_zero_iff (hlaw.ratio_nonneg i)).mp hphi
    simp [hr]

theorem quantum_moment_at_zero_information {n X : Type*}
    [Fintype n] [DecidableEq n] [Fintype X]
    (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosSemidef) (htrace : ∀ x, (ρ x).trace = 1)
    (hD : Channel.information p ρ = 0) {t : ℝ} (ht : 0 ≤ t) :
    Channel.petzMoment p ρ t = 1 := by
  obtain ⟨q,r,hlaw,hinfo,hM,_⟩ :=
    QuantumSupport.ensemble_likelihood_representation p ρ hp hunit hρ htrace
  rw [← hM t ht]
  exact likelihood_moment_at_zero_information hlaw (hinfo.trans hD) t

end
end InformationUnification.QuantumAsymptotics
