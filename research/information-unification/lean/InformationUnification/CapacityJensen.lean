import InformationUnification.CapacityStrict
import Mathlib.Analysis.Calculus.LHopital

/-!
# The classical relative-entropy cost-mean refinement

The scalar coefficient is extended through its removable value at one.
The real Stieltjes supporting-line argument applies to positive cost means
on both sides of one, including cost means below the alphabet count.
-/

namespace InformationUnification.CapacityJensen

set_option backward.isDefEq.respectTransparency false

open Finset Real Filter Set MeasureTheory
open scoped Topology
open InformationUnification.CapacityFractional InformationUnification.CapacityIntegral
open InformationUnification.Capacity Extensions.Dispersion

noncomputable section

/-- The continuous value of the power-remainder / entropy-remainder ratio. -/
def extendedCoefficient (t r : ℝ) : ℝ :=
  if r=1 then t*(1+t) else coefficient t r

/-- The removable value at one is derived from the actual scalar functions. -/
theorem coefficient_tendsto_one (t : ℝ) :
    Tendsto (coefficient t) (𝓝[≠] (1:ℝ)) (𝓝 (t*(1+t))) := by
  let f : ℝ → ℝ := fun r => r^(1+t)-(1+t)*r+t
  let f' : ℝ → ℝ := fun r => (1+t)*(r^t-1)
  let f'' : ℝ → ℝ := fun r => (1+t)*t*r^(t-1)
  let g : ℝ → ℝ := fun r => r*log r-r+1
  have hpos : ∀ᶠ r : ℝ in 𝓝[≠] (1:ℝ), 0 < r :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hne : ∀ᶠ r : ℝ in 𝓝[≠] (1:ℝ), r≠1 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using hr
  have hff' : ∀ᶠ r : ℝ in 𝓝[≠] (1:ℝ), HasDerivAt f (f' r) r := by
    filter_upwards [hpos] with r hr
    have hh := ((Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := 1+t)).sub
      ((hasDerivAt_id r).const_mul (1+t))).add_const t
    convert! hh using 1
    dsimp [f']
    rw [show 1+t-1=t by ring]
    ring
  have hf'f'' : ∀ᶠ r : ℝ in 𝓝[≠] (1:ℝ), HasDerivAt f' (f'' r) r := by
    filter_upwards [hpos] with r hr
    convert! ((Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := t)).sub_const 1).const_mul
      (1+t) using 1
    dsimp [f'']
    ring
  have hgg' : ∀ᶠ r : ℝ in 𝓝[≠] (1:ℝ), HasDerivAt g (log r) r := by
    filter_upwards [hpos] with r hr
    convert! ((Real.hasDerivAt_mul_log hr.ne').sub (hasDerivAt_id r)).add_const 1 using 1
    ring
  have hlog : ∀ᶠ r : ℝ in 𝓝[≠] (1:ℝ), HasDerivAt log (r⁻¹) r := by
    filter_upwards [hpos] with r hr
    exact Real.hasDerivAt_log hr.ne'
  have hlogne : ∀ᶠ r : ℝ in 𝓝[≠] (1:ℝ), log r≠0 := by
    filter_upwards [hpos,hne] with r hr hn
    exact Real.log_ne_zero_of_pos_of_ne_one hr hn
  have hinvne : ∀ᶠ r : ℝ in 𝓝[≠] (1:ℝ), r⁻¹≠0 := by
    filter_upwards [hpos] with r hr
    exact inv_ne_zero hr.ne'
  have hf0 : Tendsto f (𝓝[≠] (1:ℝ)) (𝓝 0) := by
    have hc : ContinuousAt f 1 := by
      dsimp [f]
      fun_prop (disch := norm_num)
    simpa [f] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hg0 : Tendsto g (𝓝[≠] (1:ℝ)) (𝓝 0) := by
    have hc : ContinuousAt g 1 := by
      dsimp [g]
      fun_prop (disch := norm_num)
    simpa [g] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hf'0 : Tendsto f' (𝓝[≠] (1:ℝ)) (𝓝 0) := by
    have hc : ContinuousAt f' 1 := by
      dsimp [f']
      fun_prop (disch := norm_num)
    simpa [f'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlog0 : Tendsto log (𝓝[≠] (1:ℝ)) (𝓝 0) := by
    simpa using (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  have hsecond : Tendsto (fun r => f'' r/r⁻¹) (𝓝[≠] (1:ℝ)) (𝓝 (t*(1+t))) := by
    have hc : ContinuousAt (fun r => f'' r/r⁻¹) 1 := by
      dsimp [f'']
      fun_prop (disch := norm_num)
    simpa [f'',mul_comm] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hfirst := HasDerivAt.lhopital_zero_nhdsNE hf'f'' hlog hinvne hf'0 hlog0 hsecond
  have hh := HasDerivAt.lhopital_zero_nhdsNE hff' hgg' hlogne hf0 hg0 hfirst
  exact hh

theorem extendedCoefficient_continuousAt {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    ContinuousAt (extendedCoefficient t) r := by
  by_cases hr1 : r=1
  · subst r
    apply continuousAt_iff_punctured_nhds.mpr
    have he : extendedCoefficient t =ᶠ[𝓝[≠] (1:ℝ)] coefficient t := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hne : r≠1 := by simpa using hr
      simp [extendedCoefficient,hne]
    simpa [extendedCoefficient] using (coefficient_tendsto_one t).congr' he.symm
  · have hφ : phi r≠0 := by
      intro hz
      exact hr1 ((phi_eq_zero_iff hr).mp hz)
    have hc : ContinuousAt (coefficient t) r := by
      unfold coefficient powerRemainder phi
      apply ContinuousAt.div _ _ hφ
      · exact (((Real.continuous_rpow_const (by linarith : 0 ≤ 1+t)).continuousAt.sub
          (continuousAt_const.mul continuousAt_id)).add continuousAt_const)
      · exact (Real.continuous_mul_log.continuousAt.sub continuousAt_id).add continuousAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hr1] with s hs
    simp [extendedCoefficient,hs]

/-- The proved Stieltjes tangent gives a supporting affine bound at every
positive center other than the removable point one, including centers below one. -/
theorem power_remainder_majorant_away_one (t d : ℝ)
    (ht : t ∈ Set.Ioo 0 1) (hd0 : 0 < d) (hd1 : d≠1) :
    ∃ α β : ℝ, 0 ≤ β ∧
      α+β*d = (d^(1+t)-(1+t)*d+t)/(d*log d-d+1) ∧
      ∀ r : ℝ, 0 ≤ r → r^(1+t)-(1+t)*r+t ≤
        (α+β*r)*(r*log r-r+1) := by
  let M := stieltjesTransform 0 d
  let A := stieltjesTransform t d
  let J := powerConstant t
  let T := A*(∫ s in Set.Ioi (0:ℝ), stieltjesKernel 0 d s*(d+s)⁻¹) -
    M*(∫ s in Set.Ioi (0:ℝ), stieltjesKernel t d s*(d+s)⁻¹)
  have hMrep : (d-1)^2*M = d*log d-d+1 := entropy_remainder_representation hd0
  have hArep : (d-1)^2*A = J*(d^(1+t)-(1+t)*d+t) :=
    power_remainder_representation ht hd0
  have hphi : 0 < d*log d-d+1 := by
    linarith [Real.self_sub_one_lt_mul_log hd0.le hd1]
  have hM : 0 < M := pos_of_mul_pos_right (by rwa [hMrep]) (sq_nonneg (d-1))
  have hJ : 0 < J := powerConstant_pos ht
  have hden : 0 < J*M^2 := mul_pos hJ (sq_pos_of_pos hM)
  have hT : 0 ≤ T := (stieltjes_tangent ht hd0).1
  let α := (A*M-d*T)/(J*M^2)
  let β := T/(J*M^2)
  have hβ : 0 ≤ β := div_nonneg hT hden.le
  have htouch : α+β*d = (d^(1+t)-(1+t)*d+t)/(d*log d-d+1) := by
    calc
      α+β*d = A/(J*M) := by
        dsimp [α, β]
        field_simp [hJ.ne', hM.ne']
        ring
      _ = (d^(1+t)-(1+t)*d+t)/(d*log d-d+1) := by
        apply (div_eq_div_iff (mul_ne_zero hJ.ne' hM.ne') hphi.ne').mpr
        rw [← hMrep]
        calc
          A*((d-1)^2*M) = ((d-1)^2*A)*M := by ring
          _ = (J*(d^(1+t)-(1+t)*d+t))*M := by rw [hArep]
          _ = _ := by ring
  have hpos (r : ℝ) (hr : 0 < r) :
      r^(1+t)-(1+t)*r+t ≤ (α+β*r)*(r*log r-r+1) := by
    have hin := (stieltjes_tangent ht hd0).2 r hr
    change stieltjesTransform t r*M^2 ≤ (A*M+(r-d)*T)*stieltjesTransform 0 r at hin
    have hfr := power_remainder_representation ht hr
    have hgr := entropy_remainder_representation hr
    have hbound : (r^(1+t)-(1+t)*r+t)*(J*M^2) ≤
        (A*M+(r-d)*T)*(r*log r-r+1) := by
      calc
        (r^(1+t)-(1+t)*r+t)*(J*M^2) =
            (J*(r^(1+t)-(1+t)*r+t))*M^2 := by ring
        _ = ((r-1)^2*stieltjesTransform t r)*M^2 := by rw [← hfr]
        _ = (r-1)^2*(stieltjesTransform t r*M^2) := by ring
        _ ≤ (r-1)^2*((A*M+(r-d)*T)*stieltjesTransform 0 r) :=
          mul_le_mul_of_nonneg_left hin (sq_nonneg (r-1))
        _ = (A*M+(r-d)*T)*((r-1)^2*stieltjesTransform 0 r) := by ring
        _ = _ := by rw [hgr]
    have he : (α+β*r)*(r*log r-r+1) =
        ((A*M+(r-d)*T)*(r*log r-r+1))/(J*M^2) := by
      dsimp [α, β]
      ring
    rw [he]
    exact (le_div_iff₀ hden).mpr hbound
  refine ⟨α, β, hβ, htouch, ?_⟩
  intro r hr
  by_cases hz : r = 0
  · subst r
    let f : ℝ → ℝ := fun r => r^(1+t)-(1+t)*r+t
    let g : ℝ → ℝ := fun r => (α+β*r)*(r*log r-r+1)
    have hf : Continuous f :=
      ((Real.continuous_rpow_const (by linarith [ht.1] : 0 ≤ 1+t)).sub
        (continuous_const.mul continuous_id)).add continuous_const
    have hg : Continuous g :=
      (continuous_const.add (continuous_const.mul continuous_id)).mul
        ((Real.continuous_mul_log.sub continuous_id).add continuous_const)
    have hflim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hglim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
      hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hflim hglim
      (eventually_nhdsWithin_of_forall (fun r hr => hpos r hr))
  · exact hpos r (lt_of_le_of_ne hr (Ne.symm hz))


theorem extendedCoefficient_order_continuousAt (r : ℝ) :
    ContinuousAt (fun t => extendedCoefficient t r) 1 := by
  by_cases hr : r=1
  · subst r
    simp only [extendedCoefficient,ite_true]
    fun_prop (disch := norm_num)
  · simp only [extendedCoefficient,if_neg hr,coefficient,powerRemainder]
    have hpow : ContinuousAt (fun t : ℝ => r^(1+t)) 1 :=
      (Real.continuousAt_const_rpow' (a := r) (by norm_num : (1:ℝ)+1≠0)).comp
        (continuousAt_const.add continuousAt_id)
    exact ((hpow.sub ((continuousAt_const.add continuousAt_id).mul continuousAt_const)).add
      continuousAt_id).div_const (phi r)

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {W : X → Y → ℝ} {q : Y → ℝ} {C : ℝ}

/-- The first likelihood moment weighted by relative-entropy cost.
This joint-law expression also handles unused original output letters. -/
def costMoment (p : X → ℝ) (W : X → Y → ℝ) (q : Y → ℝ) : ℝ :=
  ∑ i, ∑ j, p i*W i j*phi (W i j/q j)

theorem costMoment_nonneg (h : Balanced p W q C) : 0 ≤ costMoment p W q := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (h.pn i) (h.wn i j))
    (phi_nonneg _ (div_nonneg (h.wn i j) (h.qp j).le))

theorem costMoment_eq_charge (h : Balanced p W q C) :
    costMoment p W q = ∑ i, ∑ j, (p i*charge q W i j)*(W i j/q j) := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold charge
  field_simp [(h.qp j).ne']

/-- At an actual output marginal, the joint-law expression is exactly the
original KL-cost likelihood moment, even on unused output letters. -/
theorem costMoment_eq_charge_at_output (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hW : ∀ i j, 0 ≤ W i j) :
    costMoment p W (outputLaw p W) =
      ∑ i, ∑ j, (p i*charge (outputLaw p W) W i j)*(W i j/outputLaw p W j) := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hq : outputLaw p W j=0
  · have hle : p i*W i j ≤ outputLaw p W j :=
      single_le_sum (fun z _ => mul_nonneg (hp z) (hW z j)) (mem_univ i)
    rw [hq] at hle
    have hz : p i*W i j=0 := le_antisymm hle (mul_nonneg (hp i) (hW i j))
    simp [charge,hq,hz]
  · unfold charge
    field_simp [hq]

/-- A fractional moment bound from any positive cost-mean budget other
than one. The budget need not be an alphabet size and may be below one. -/
theorem fractional_bound_at_budget (h : Balanced p W q C) {t d : ℝ}
    (ht : t ∈ Set.Ioo 0 1) (hd : 0 < d) (hd1 : d≠1)
    (hcost : costMoment p W q ≤ d*C) :
    moment p W q t ≤ 1+C*coefficient t d := by
  obtain ⟨a,b,hb,hab,hs⟩ := power_remainder_majorant_away_one t d ht hd hd1
  apply moment_bound_from_affine h ht.1.le hb hab hs
  rw [← costMoment_eq_charge h]
  exact hcost

/-- The cost-mean Jensen refinement for the full fractional interval.
The removable value at cost mean one is included, as is cost mean zero. -/
theorem cost_mean_bound_fractional (h : Balanced p W q C) (hC : 0 < C)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    moment p W q t ≤ 1+C*extendedCoefficient t (costMoment p W q/C) := by
  let m := costMoment p W q/C
  have hm : 0 ≤ m := div_nonneg (costMoment_nonneg h) hC.le
  have hlim : Tendsto (fun d => 1+C*extendedCoefficient t d) (𝓝[>] m)
      (𝓝 (1+C*extendedCoefficient t m)) :=
    ((extendedCoefficient_continuousAt ht.1 hm).tendsto.const_mul C).const_add 1
      |>.mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ d : ℝ in 𝓝[>] m, d≠1 := by
    by_cases hm1 : m=1
    · rw [hm1]
      filter_upwards [self_mem_nhdsWithin] with d hd
      exact ne_of_gt hd
    · exact (eventually_ne_nhds hm1).filter_mono nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [self_mem_nhdsWithin,hne] with d hd hd1
  have hmd : m < d := hd
  have hcost : costMoment p W q ≤ d*C := by
    calc
      costMoment p W q = m*C := (div_mul_cancel₀ _ hC.ne').symm
      _ ≤ d*C := mul_le_mul_of_nonneg_right hmd.le hC.le
  simpa only [extendedCoefficient,if_neg hd1] using
    fractional_bound_at_budget h ht (hm.trans_lt hmd) hd1 hcost

theorem moment_order_continuousAt_one (p : X → ℝ) (W : X → Y → ℝ) (q : Y → ℝ) :
    ContinuousAt (moment p W q) 1 := by
  unfold ContinuousAt moment
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact ((Real.continuousAt_const_rpow' (a := W i j/q j) one_ne_zero).const_mul
    (p i*W i j)).tendsto

/-- The Jensen cost-mean refinement, including order two, is proved from
the actual scalar integrals and a continuous passage to the endpoint. -/
theorem cost_mean_bound (h : Balanced p W q C) (hC : 0 < C)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    moment p W q t ≤ 1+C*extendedCoefficient t (costMoment p W q/C) := by
  rcases lt_or_eq_of_le ht1 with hlt | rfl
  · exact cost_mean_bound_fractional h hC ⟨ht,hlt⟩
  have hleft := (moment_order_continuousAt_one p W q).tendsto.mono_left
    (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have hright := (((extendedCoefficient_order_continuousAt (costMoment p W q/C)).tendsto.const_mul
    C).const_add 1).mono_left
      (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds zero_lt_one).filter_mono
      (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)] with s hs hpos
  exact cost_mean_bound_fractional h hC ⟨hpos,hs⟩

open InformationUnification.CapacitySupport

theorem costMoment_restriction (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, 0 ≤ W i j) :
    costMoment (restrictedPrior p) (restrictedChannel p W)
      (outputLaw (restrictedPrior p) (restrictedChannel p W)) =
        costMoment p W (outputLaw p W) := by
  unfold costMoment
  simp_rw [restricted_output_extended]
  have hh := restricted_joint_sum p W hp hw (restrictedPrior p)
    (fun i j => phi (W i j/outputLaw (extendedPrior p (restrictedPrior p)) W j))
  rw [extended_restricted_prior p hp] at hh ⊢
  exact hh

/-- End-to-end cost-mean refinement at every actual positive-capacity
maximizing prior. Inactive inputs and unused outputs are permitted. -/
theorem cost_mean_bound_of_optimizer (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hunit : ∑ i, p i=1)
    (hW : ∀ i j, 0 ≤ W i j) (hrows : ∀ i, ∑ j, W i j=1)
    (hopt : ∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i=1) →
      mutualInformation r W ≤ mutualInformation p W)
    (hC : 0 < mutualInformation p W) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    moment p W (outputLaw p W) t ≤ 1+mutualInformation p W*
      extendedCoefficient t (costMoment p W (outputLaw p W)/mutualInformation p W) := by
  have hbal := balanced_restriction_of_optimizer p W hp hunit hW hrows hopt
  have hh := cost_mean_bound hbal hC ht ht1
  rwa [moment_restriction p W hp hW,costMoment_restriction p W hp hW] at hh

/-- A remainder majorant also majorizes the continuous coefficient,
including its removable value at one. -/
theorem extendedCoefficient_le_affine {t a b : ℝ} (ht : 0 < t)
    (hs : ∀ r : ℝ, 0 ≤ r → powerRemainder t r ≤ (a+b*r)*phi r)
    {r : ℝ} (hr : 0 ≤ r) : extendedCoefficient t r ≤ a+b*r := by
  have haway {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s≠1) :
      extendedCoefficient t s ≤ a+b*s := by
    have hφ : 0 < phi s := lt_of_le_of_ne (phi_nonneg s hs0)
      (Ne.symm (fun hz => hs1 ((phi_eq_zero_iff hs0).mp hz)))
    rw [extendedCoefficient,if_neg hs1,coefficient]
    exact (div_le_iff₀ hφ).mpr (hs s hs0)
  by_cases hr1 : r=1
  · subst r
    have hf := (extendedCoefficient_continuousAt ht (show (0:ℝ)≤1 by norm_num)).tendsto.mono_left
      (show 𝓝[>] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    have hg : Tendsto (fun s : ℝ => a+b*s) (𝓝[>] 1) (𝓝 (a+b*1)) :=
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).tendsto).mono_left
        nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto hf hg
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact haway (zero_le_one.trans (le_of_lt hs)) (ne_of_gt hs)
  · exact haway hr hr1

/-- Every cost mean strictly below a budget `d>1` gives a strictly
smaller scalar coefficient, throughout the full interval `0<t<=1`. -/
theorem extendedCoefficient_lt_at_budget {t d r : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hd : 1 < d) (hr : 0 ≤ r) (hrd : r < d) :
    extendedCoefficient t r < coefficient t d := by
  obtain ⟨a,b,hb,hab,hs⟩ := CapacityStrict.exists_positive_scalar_majorant ht ht1 hd
  calc
    extendedCoefficient t r ≤ a+b*r := extendedCoefficient_le_affine ht hs hr
    _ < a+b*d := by
      simpa only [add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left hrd hb) a
    _ = _ := hab

/-- The complete refined chain at every actual capacity-achieving prior:
the measured cost mean gives the first bound, and it lies strictly below
the alphabet envelope. -/
theorem cost_mean_refinement_of_optimizer (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hunit : ∑ i, p i=1)
    (hW : ∀ i j, 0 ≤ W i j) (hrows : ∀ i, ∑ j, W i j=1)
    (hopt : ∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i=1) →
      mutualInformation r W ≤ mutualInformation p W)
    (hC : 0 < mutualInformation p W) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    moment p W (outputLaw p W) t ≤ 1+mutualInformation p W*
      extendedCoefficient t (costMoment p W (outputLaw p W)/mutualInformation p W) ∧
    1+mutualInformation p W*
      extendedCoefficient t (costMoment p W (outputLaw p W)/mutualInformation p W) <
      1+mutualInformation p W*coefficient t
        (min (Fintype.card X) (Fintype.card Y) : ℕ) := by
  refine ⟨cost_mean_bound_of_optimizer p W hp hunit hW hrows hopt hC ht ht1,?_⟩
  have hbal := balanced_restriction_of_optimizer p W hp hunit hW hrows hopt
  have hsizes := positive_capacity_alphabets hbal hC
  have hcard : min (Fintype.card (Active p)) (Fintype.card (Used p W)) ≤
      min (Fintype.card X) (Fintype.card Y) :=
    min_le_min (Fintype.card_subtype_le _) (Fintype.card_subtype_le _)
  have hd : (1:ℝ) < (min (Fintype.card X) (Fintype.card Y) : ℕ) := by
    exact_mod_cast (lt_min hsizes.1 hsizes.2).trans_le hcard
  have hcard' : ((min (Fintype.card (Active p)) (Fintype.card (Used p W)) : ℕ):ℝ) ≤
      ((min (Fintype.card X) (Fintype.card Y) : ℕ):ℝ) := by exact_mod_cast hcard
  have hcost := (CapacityStrict.cost_moment_lt_min_alphabet hbal hC).trans_le
    (mul_le_mul_of_nonneg_right hcard' hC.le)
  rw [← costMoment_eq_charge hbal,costMoment_restriction p W hp hW] at hcost
  have hnonneg := costMoment_nonneg hbal
  rw [costMoment_restriction p W hp hW] at hnonneg
  have hcoeff := extendedCoefficient_lt_at_budget ht ht1 hd
    (div_nonneg hnonneg hC.le) ((div_lt_iff₀ hC).mpr hcost)
  simpa only [add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left hcoeff hC) 1

end
end InformationUnification.CapacityJensen
