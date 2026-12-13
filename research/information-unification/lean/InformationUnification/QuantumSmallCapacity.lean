import InformationUnification.SmallCapacity
import InformationUnification.QuantumLower

/-!
# Sharp quantum excess in the small-capacity regime

The finite likelihood bound subtracts the compulsory unit second moment
from the dimension budget. With information exp(-L), its normalized upper
envelope tends to one as L tends to infinity. All quantum states and the
Petz moments below are the original matrix definitions.
-/

namespace InformationUnification.QuantumSmallCapacity
open Real Filter Finset Extensions.Dispersion
open scoped Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open InformationUnification.CapacityFractional InformationUnification.SmallCapacity
noncomputable section

def budget (d L : ℝ) : ℝ := tailSecondBudget d (exp (-L)) L (exp (-L/2))
def envelope (d t L : ℝ) : ℝ :=
  exp (-L)*coefficient t (exp L)+(exp (-L)/(L-1))^(1-t)*(budget d L)^t+
    t*(exp (-L)/(L-1)/exp L)
def normalizedEnvelope (d t L : ℝ) : ℝ :=
  envelope d t L*L^(1-t)/((d-1)^t*(exp (-L))^(1-t))

theorem budget_identity (d L : ℝ) :
    budget d L=d-1+2*exp (-L/2)+exp (-L)/(L-1) := by
  have he : exp (-L)/exp (-L/2)=exp (-L/2) := by
    rw [← exp_sub]
    congr 1
    ring
  unfold budget tailSecondBudget
  rw [he]
  ring

theorem budget_tendsto (d : ℝ) : Tendsto (budget d) atTop (𝓝 (d-1)) := by
  have hhalf : Tendsto (fun L : ℝ => exp (-L/2)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_div_const_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_id)
    simpa only [Function.comp_def,neg_div,id_eq] using hh
  have hlast : Tendsto (fun L : ℝ => exp (-L)/(L-1)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.div_atTop QuantumLower.dimension_sub_one_tendsto
  have hh : Tendsto (fun L : ℝ => d-1+2*exp (-L/2)+exp (-L)/(L-1)) atTop (𝓝 (d-1)) := by
    simpa using ((tendsto_const_nhds (x := d-1)).add (hhalf.const_mul 2)).add hlast
  exact hh.congr (fun L => (budget_identity d L).symm)

theorem budget_pos {d L : ℝ} (hd : 1 < d) (hL : 1 < L) : 0 < budget d L := by
  rw [budget_identity]
  have h1 : 0 < d-1 := sub_pos.mpr hd
  have h2 : 0 < exp (-L)/(L-1) := div_pos (exp_pos _) (sub_pos.mpr hL)
  linarith [exp_pos (-L/2)]

theorem coefficient_normalized_tendsto (t : ℝ) (ht : 0 < t) :
    Tendsto (fun d : ℝ => coefficient t d*log d/d^t) atTop (𝓝 1) := by
  have hl : Tendsto (fun d : ℝ => log d/d^t) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop ht).tendsto_div_nhds_zero
  have hh := (ClassicalAsymptotics.normalizedEnvelope_tendsto 1 t (by norm_num) ht).sub hl
  simp only [sub_zero] at hh
  apply hh.congr
  intro d
  unfold ClassicalAsymptotics.normalizedEnvelope
  ring

theorem exp_scaling_identity (L t : ℝ) :
    exp (-L)*(exp L)^t=(exp (-L))^(1-t) := by
  rw [← exp_mul,← exp_mul,← exp_add]
  congr 1
  ring

theorem normalized_head_identity (d t L : ℝ) (hd : 1 < d) (hL : 1 < L) :
    (exp (-L)*coefficient t (exp L))*L^(1-t)/((d-1)^t*(exp (-L))^(1-t)) =
      (coefficient t (exp L)*L/(exp L)^t)*L^(-t)/(d-1)^t := by
  have hL0 := zero_lt_one.trans hL
  have hd0 := sub_pos.mpr hd
  have hp : L^(1-t)=L*L^(-t) := by
    rw [show 1-t=1+(-t) by ring,Real.rpow_add hL0,Real.rpow_one]
  rw [← exp_scaling_identity,hp]
  field_simp [(Real.rpow_pos_of_pos hd0 t).ne',(Real.rpow_pos_of_pos (exp_pos L) t).ne',
    exp_ne_zero (-L)]

theorem normalized_tail_identity (d t L : ℝ) (hd : 1 < d) (hL : 1 < L) :
    ((exp (-L)/(L-1))^(1-t)*(budget d L)^t)*L^(1-t)/
      ((d-1)^t*(exp (-L))^(1-t)) =
      (L/(L-1))^(1-t)*(budget d L/(d-1))^t := by
  have hL0 := zero_lt_one.trans hL
  have hd0 := sub_pos.mpr hd
  have hk := sub_pos.mpr hL
  rw [Real.div_rpow (exp_pos _).le hk.le,Real.div_rpow hL0.le hk.le,
    Real.div_rpow (budget_pos hd hL).le hd0.le]
  field_simp [(Real.rpow_pos_of_pos (exp_pos (-L)) (1-t)).ne',
    (Real.rpow_pos_of_pos hd0 t).ne',(Real.rpow_pos_of_pos hk (1-t)).ne']

theorem normalized_last_identity (d t L : ℝ) (hd : 1 < d) (hL : 1 < L) :
    (t*(exp (-L)/(L-1)/exp L))*L^(1-t)/((d-1)^t*(exp (-L))^(1-t)) =
      (t/(d-1)^t)*(L^(1-t)*exp (-(1+t)*L)/(L-1)) := by
  have hd0 := sub_pos.mpr hd
  have hk := sub_pos.mpr hL
  have he : exp (-(1+t)*L)=1/(exp L*(exp L)^t) := by
    rw [← exp_mul,← exp_add,one_div,← exp_neg]
    congr 1
    ring
  rw [he,← exp_scaling_identity]
  field_simp [(Real.rpow_pos_of_pos hd0 t).ne',exp_ne_zero (-L),exp_ne_zero L,
    (Real.rpow_pos_of_pos (exp_pos L) t).ne',hk.ne']

/-- The complete small-information upper envelope has sharp leading
constant one for every positive fixed order and every d>1. -/
theorem normalizedEnvelope_tendsto (d t : ℝ) (hd : 1 < d) (ht : 0 < t) :
    Tendsto (normalizedEnvelope d t) atTop (𝓝 1) := by
  have hd0 := sub_pos.mpr hd
  have hc : Tendsto (fun L : ℝ => coefficient t (exp L)*L/(exp L)^t) atTop (𝓝 1) := by
    simpa only [Function.comp_def,log_exp] using
      (coefficient_normalized_tendsto t ht).comp Real.tendsto_exp_atTop
  have hhead : Tendsto (fun L : ℝ =>
      (coefficient t (exp L)*L/(exp L)^t)*L^(-t)/(d-1)^t) atTop (𝓝 0) := by
    simpa using (hc.mul (tendsto_rpow_neg_atTop ht)).div_const ((d-1)^t)
  have hbudget : Tendsto (fun L : ℝ => budget d L/(d-1)) atTop (𝓝 1) := by
    simpa [hd0.ne'] using (budget_tendsto d).div_const (d-1)
  have htail : Tendsto (fun L : ℝ =>
      (L/(L-1))^(1-t)*(budget d L/(d-1))^t) atTop (𝓝 1) := by
    simpa using (QuantumLower.dimension_ratio_tendsto.rpow_const
      (p := 1-t) (Or.inl (by norm_num : (1:ℝ)≠0))).mul
        (hbudget.rpow_const (p := t) (Or.inl (by norm_num : (1:ℝ)≠0)))
  have hlast : Tendsto (fun L : ℝ =>
      (t/(d-1)^t)*(L^(1-t)*exp (-(1+t)*L)/(L-1))) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1-t) (1+t)
      (by linarith : 0 < 1+t)).div_atTop QuantumLower.dimension_sub_one_tendsto
    simpa using hh.const_mul (t/(d-1)^t)
  have hh := (hhead.add htail).add hlast
  simp only [zero_add,add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
  unfold normalizedEnvelope envelope
  rw [add_mul,add_mul,add_div,add_div,
    normalized_head_identity d t L hd hL,normalized_tail_identity d t L hd hL,
    normalized_last_identity d t L hd hL]

/-- Uniform upper bound for every finite likelihood law at information
exp(-L), with fixed order-two resource d. -/
theorem eventual_likelihood_upper_bound (d t ε : ℝ)
    (hd : 1 < d) (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      ∀ {I : Type*} [Fintype I] (q r : I → ℝ),
        InformationBudget.LikelihoodLaw q r → InformationBudget.information q r=exp (-L) →
        InformationBudget.orderTwo q r ≤ d →
        (InformationBudget.moment q r t-1)*L^(1-t)/
          ((d-1)^t*(exp (-L))^(1-t)) ≤ 1+ε := by
  have he := (normalizedEnvelope_tendsto d t hd ht).eventually
    (Iio_mem_nhds (show (1:ℝ)<1+ε by linarith))
  have hall : ∀ᶠ L : ℝ in atTop, 1 < L ∧ normalizedEnvelope d t L < 1+ε := by
    filter_upwards [eventually_gt_atTop (1:ℝ),he] with L hL he
    exact ⟨hL,he⟩
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hall
  refine ⟨L₀,?_⟩
  intro L hL I _ q r hlaw hinfo hsecond
  obtain ⟨hL1,hupper⟩ := hL₀ L hL
  have hh := finite_excess_bound hlaw ht ht1 hL1 (exp_pos (-L/2)) hsecond
  rw [hinfo] at hh
  change InformationBudget.moment q r t-1 ≤ envelope d t L at hh
  have hscale : 0 ≤ L^(1-t)/((d-1)^t*(exp (-L))^(1-t)) := by
    exact div_nonneg (Real.rpow_pos_of_pos (zero_lt_one.trans hL1) _).le
      (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hd) _)
        (Real.rpow_pos_of_pos (exp_pos _) _)).le
  have hscaled := mul_le_mul_of_nonneg_right hh hscale
  have hb : (InformationBudget.moment q r t-1)*L^(1-t)/
      ((d-1)^t*(exp (-L))^(1-t)) ≤ normalizedEnvelope d t L := by
    simpa only [normalizedEnvelope,← mul_div_assoc] using hscaled
  exact hb.trans hupper.le

/-- The sharp small-information upper constant applies to actual PSD
quantum outputs and arbitrary priors, including singular average states.
No Holevo-capacity optimality assumption is needed for this upper bound. -/
theorem eventual_quantum_upper_bound {n : Type*} [Fintype n] [DecidableEq n]
    (t ε : ℝ) (hd : (1:ℝ)<Fintype.card n) (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      ∀ {X : Type*} [Fintype X] (p : X → ℝ) (ρ : X → Matrix n n ℂ),
        (∀ x, 0 ≤ p x) → (∑ x, p x=1) →
        (∀ x, (ρ x).PosSemidef) → (∀ x, (ρ x).trace=1) →
        Channel.information p ρ=exp (-L) →
        (Channel.petzMoment p ρ t-1)*L^(1-t)/
          (((Fintype.card n:ℝ)-1)^t*(exp (-L))^(1-t)) ≤ 1+ε := by
  obtain ⟨L₀,hL₀⟩ := eventual_likelihood_upper_bound (Fintype.card n) t ε hd ht ht1 hε
  refine ⟨L₀,?_⟩
  intro L hL X _ p ρ hp hp1 hρ htrace hinfo
  obtain ⟨q,r,hlaw,hD,hM,hsecond⟩ :=
    QuantumSupport.ensemble_likelihood_representation p ρ hp hp1 hρ htrace
  have hh := hL₀ L hL q r hlaw (hD.trans hinfo) hsecond
  rwa [hM t ht.le] at hh

end
end InformationUnification.QuantumSmallCapacity
