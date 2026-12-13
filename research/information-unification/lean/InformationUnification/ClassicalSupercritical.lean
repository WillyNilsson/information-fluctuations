import InformationUnification.ClassicalSymmetric

/-!
# Fixed-alphabet unbounded moments above order two

A rare input has prior exp(-k). Its success probability is chosen by the
intermediate value theorem so that its row divergence equals the fixed
capacity C. A symmetric common-output channel is tuned to the same row
divergence. The rare cell alone has an exponentially diverging moment.
-/

namespace InformationUnification.ClassicalSupercritical
open Finset Real Filter Extensions.Dispersion
open scoped Topology
open InformationUnification.Capacity InformationUnification.CapacityFractional
noncomputable section

def rareCost (η e : ℝ) : ℝ :=
  (1-e)*log (1-e)-(1-e)*log (1-η*e)-e*log η

@[simp] theorem rareCost_zero (η : ℝ) : rareCost η 0=0 := by simp [rareCost]
@[simp] theorem rareCost_one (η : ℝ) : rareCost η 1= -log η := by simp [rareCost]

theorem rareCost_continuousOn {η : ℝ} (hη : η ∈ Set.Ioo 0 1) :
    ContinuousOn (rareCost η) (Set.Icc 0 1) := by
  have ha : Continuous (fun e : ℝ => 1-e) := continuous_const.sub continuous_id
  have hb : Continuous (fun e : ℝ => 1-η*e) := continuous_const.sub
    (continuous_const.mul continuous_id)
  have hn (e : ℝ) (he : e ∈ Set.Icc 0 1) : 1-η*e≠0 := by
    have hh := mul_le_mul_of_nonneg_left he.2 hη.1.le
    nlinarith [hη.2]
  have hlog := hb.continuousOn.log hn
  have hlast : Continuous (fun e : ℝ => e*log η) := continuous_id.mul continuous_const
  exact ((continuous_mul_log.comp ha).continuousOn.sub
    (ha.continuousOn.mul hlog)).sub hlast.continuousOn

theorem exists_success (C k : ℝ) (hC : 0 < C) (hk : C < k) :
    ∃ e : ℝ, e ∈ Set.Ioo 0 1 ∧ rareCost (exp (-k)) e=C := by
  have hk0 : 0 < k := hC.trans hk
  have hη : exp (-k) ∈ Set.Ioo 0 1 :=
    ⟨exp_pos _, exp_lt_one_iff.mpr (neg_neg_of_pos hk0)⟩
  obtain ⟨e,he,hcost⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    (rareCost_continuousOn hη)
    (show C ∈ Set.Icc (rareCost (exp (-k)) 0) (rareCost (exp (-k)) 1) by
      simp only [rareCost_zero,rareCost_one,log_exp,neg_neg]
      exact ⟨hC.le,hk.le⟩)
  have he0 : 0 < e := by
    by_contra hn
    have hz : e=0 := le_antisymm (not_lt.mp hn) he.1
    subst e
    rw [rareCost_zero] at hcost
    linarith
  have he1 : e < 1 := by
    by_contra hn
    have hz : e=1 := le_antisymm he.2 (not_lt.mp hn)
    subst e
    rw [rareCost_one,log_exp,neg_neg] at hcost
    linarith
  exact ⟨e,⟨he0,he1⟩,hcost⟩

def success (C k : ℝ) : ℝ :=
  if h : 0 < C ∧ C < k then Classical.choose (exists_success C k h.1 h.2) else 1/2

theorem success_mem (C k : ℝ) : success C k ∈ Set.Ioo 0 1 := by
  unfold success
  split_ifs with h
  · exact (Classical.choose_spec (exists_success C k h.1 h.2)).1
  · constructor <;> norm_num

theorem success_cost {C k : ℝ} (hC : 0 < C) (hk : C < k) :
    rareCost (exp (-k)) (success C k)=C := by
  unfold success
  rw [dif_pos ⟨hC,hk⟩]
  exact (Classical.choose_spec (exists_success C k hC hk)).2

/-- Fixing the rare prior first reverses the entropy-solving step: its
success mass is at least C/k, which is sufficient for divergence. -/
theorem success_lower {C k : ℝ} (hC : 0 < C) (hk : C < k) : C/k ≤ success C k := by
  have hk0 := hC.trans hk
  have he := success_mem C k
  have hη0 : 0 < exp (-k) := exp_pos _
  have hη1 : exp (-k) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hk0)
  have hle : 1-success C k ≤ 1-exp (-k)*success C k := by
    nlinarith [mul_le_mul_of_nonneg_right hη1.le he.1.le]
  have hlog := log_le_log (sub_pos.mpr he.2) hle
  have hnegative := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr he.2).le
    (sub_nonpos.mpr hlog)
  have hcost := success_cost hC hk
  unfold rareCost at hcost
  rw [log_exp] at hcost
  apply (div_le_iff₀ hk0).mpr
  nlinarith

def commonCapacity (C k : ℝ) : ℝ := C+log (1-exp (-k)*success C k)

theorem rare_output_tendsto_zero (C : ℝ) :
    Tendsto (fun k : ℝ => exp (-k)*success C k) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun k =>
    mul_nonneg (exp_pos _).le (success_mem C k).1.le)) ?_
      Real.tendsto_exp_neg_atTop_nhds_zero
  exact Eventually.of_forall (fun k => mul_le_of_le_one_right (exp_pos _).le (success_mem C k).2.le)

theorem commonCapacity_tendsto (C : ℝ) : Tendsto (commonCapacity C) atTop (𝓝 C) := by
  have hh : Tendsto (fun k : ℝ => 1-exp (-k)*success C k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (rare_output_tendsto_zero C)
  have hl : Tendsto (fun k : ℝ => log (1-exp (-k)*success C k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,log_one] using
      (continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hh
  change Tendsto (fun k : ℝ => C+log (1-exp (-k)*success C k)) atTop (𝓝 C)
  simpa only [add_zero] using (tendsto_const_nhds (x := C)).add hl

theorem rare_lower_tendsto (C t : ℝ) (hC : 0 < C) (ht : 1 < t) :
    Tendsto (fun k : ℝ => C/k*exp ((t-1)*k)) atTop atTop := by
  have hh := Tendsto.const_mul_atTop hC
    (tendsto_exp_mul_div_rpow_atTop 1 (t-1) (sub_pos.mpr ht))
  simp only [Real.rpow_one] at hh
  apply hh.congr'
  exact Eventually.of_forall (fun k => by ring)

variable {N : ℕ} [NeZero N]

def blockPrior (η : ℝ) : Option (Fin N) → ℝ
  | none => η
  | some _ => (1-η)/N

def blockChannel (W : Fin N → Fin N → ℝ) (e : ℝ) :
    Option (Fin N) → Option (Fin N) → ℝ
  | none, none => e
  | none, some _ => (1-e)/N
  | some _, none => 0
  | some i, some j => W i j

def blockOutput (η e : ℝ) : Option (Fin N) → ℝ
  | none => η*e
  | some _ => (1-η*e)/N

theorem common_mass_pos {η e : ℝ} (hη : η ∈ Set.Ioo 0 1) (he : e ∈ Set.Ioo 0 1) :
    0 < 1-η*e := by
  have hh := mul_lt_mul_of_pos_left he.2 hη.1
  nlinarith [hη.2]

theorem block_new_row (W : Fin N → Fin N → ℝ) {η e : ℝ}
    (hη : η ∈ Set.Ioo 0 1) (he : e ∈ Set.Ioo 0 1) :
    (∑ j, blockChannel W e none j*log (blockChannel W e none j/blockOutput η e j)) =
      rareCost η e := by
  have hN : (N:ℝ)≠0 := NeZero.ne _
  have hu := common_mass_pos hη he
  have hnew : e/(η*e)=1/η := by field_simp [hη.1.ne',he.1.ne']
  have hcommon : ((1-e)/N)/((1-η*e)/N)=(1-e)/(1-η*e) := by
    field_simp [hN,hu.ne']
  rw [Fintype.sum_option]
  simp only [blockChannel,blockOutput,hnew,hcommon,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [one_div,log_inv,log_div (sub_pos.mpr he.2).ne' hu.ne']
  unfold rareCost
  field_simp [hN]
  ring

theorem block_old_row (W : Fin N → Fin N → ℝ) {η e C₀ : ℝ}
    (hW : Balanced (ClassicalErasure.prior (N := N)) W (fun _ => 1/N) C₀)
    (hη : η ∈ Set.Ioo 0 1) (he : e ∈ Set.Ioo 0 1) (i : Fin N) :
    (∑ j, blockChannel W e (some i) j*
      log (blockChannel W e (some i) j/blockOutput η e j))=C₀-log (1-η*e) := by
  have hN : (N:ℝ)≠0 := NeZero.ne _
  have hu := common_mass_pos hη he
  have hc (j : Fin N) :
      W i j*log (W i j/((1-η*e)/N)) =
        W i j*log (W i j/(1/N))-W i j*log (1-η*e) := by
    by_cases hw : W i j=0
    · simp [hw]
    · rw [log_div hw (div_ne_zero hu.ne' hN),log_div hu.ne' hN,
        log_div hw (one_div_ne_zero hN),log_div one_ne_zero hN,log_one]
      ring
  rw [Fintype.sum_option]
  simp only [blockChannel,blockOutput,zero_mul,zero_add]
  simp_rw [hc]
  rw [sum_sub_distrib,← sum_mul,hW.row i,hW.ws i,one_mul]

/-- The rare row and the common symmetric component are assembled into
one actual square stochastic channel. Equal row divergences certify its
global Shannon optimum. -/
theorem block_balanced {W : Fin N → Fin N → ℝ} {η e C C₀ : ℝ}
    (hW : Balanced (ClassicalErasure.prior (N := N)) W (fun _ => 1/N) C₀)
    (hη : η ∈ Set.Ioo 0 1) (he : e ∈ Set.Ioo 0 1)
    (hnew : rareCost η e=C) (hcommon : C₀=C+log (1-η*e)) :
    Balanced (blockPrior η) (blockChannel W e) (blockOutput η e) C := by
  classical
  have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  have hu := common_mass_pos hη he
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    cases i with
    | none => exact hη.1.le
    | some i => exact (div_pos (sub_pos.mpr hη.2) hN).le
  · simp [Fintype.sum_option,blockPrior]
    field_simp [hN.ne']
    ring
  · intro i j
    cases i with
    | none =>
        cases j with
        | none => exact he.1.le
        | some j => exact (div_pos (sub_pos.mpr he.2) hN).le
    | some i =>
        cases j with
        | none => exact le_rfl
        | some j => exact hW.wn i j
  · intro i
    cases i with
    | none =>
        simp [Fintype.sum_option,blockChannel]
        field_simp [hN.ne']
        ring
    | some i => simpa [Fintype.sum_option,blockChannel] using hW.ws i
  · intro j
    cases j with
    | none => exact mul_pos hη.1 he.1
    | some j => exact div_pos hu hN
  · simp [Fintype.sum_option,blockOutput]
    field_simp [hN.ne']
    ring
  · intro j
    cases j with
    | none => simp [Fintype.sum_option,blockPrior,blockChannel,blockOutput]
    | some j =>
        have hsum : (∑ i : Fin N, (1-η)/N*W i j)=(1-η)/N := by
          calc
            _ = (1-η)*(∑ i : Fin N, ClassicalErasure.prior i*W i j) := by
              rw [mul_sum]
              apply sum_congr rfl
              intro i _
              unfold ClassicalErasure.prior
              ring
            _ = _ := by rw [hW.output]; ring
        simp only [Fintype.sum_option,blockPrior,blockChannel,blockOutput,hsum]
        field_simp [hN.ne']
        ring
  · intro i
    cases i with
    | none => exact (block_new_row W hη he).trans hnew
    | some i => rw [block_old_row W hW hη he i,hcommon]; ring

omit [NeZero N] in
theorem rare_cell_bound {W : Fin N → Fin N → ℝ} {η e C : ℝ}
    (hb : Balanced (blockPrior η) (blockChannel W e) (blockOutput η e) C)
    (hη : 0 < η) (he : 0 < e) (t : ℝ) :
    η*e*(1/η)^t ≤ moment (blockPrior η) (blockChannel W e)
      (outputLaw (blockPrior η) (blockChannel W e)) t := by
  have ho : outputLaw (blockPrior η) (blockChannel W e)=blockOutput η e := funext hb.output
  rw [ho]
  have hn (i j : Option (Fin N)) : 0 ≤ blockPrior η i*blockChannel W e i j*
      (blockChannel W e i j/blockOutput η e j)^t :=
    mul_nonneg (mul_nonneg (hb.pn i) (hb.wn i j))
      (Real.rpow_nonneg (div_nonneg (hb.wn i j) (hb.qp j).le) t)
  have hratio : e/(η*e)=1/η := by field_simp [hη.ne',he.ne']
  unfold moment
  calc
    η*e*(1/η)^t = blockPrior η none*blockChannel W e none none*
        (blockChannel W e none none/blockOutput η e none)^t := by
      simp only [blockPrior,blockChannel,blockOutput,hratio]
    _ ≤ ∑ j : Option (Fin N), blockPrior η none*blockChannel W e none j*
        (blockChannel W e none j/blockOutput η e j)^t :=
      single_le_sum (fun j _ => hn none j) (mem_univ none)
    _ ≤ _ := single_le_sum (fun i _ => sum_nonneg (fun j _ => hn i j)) (mem_univ none)

theorem exponential_rare_cell (k e t : ℝ) :
    exp (-k)*e*(1/exp (-k))^t=e*exp ((t-1)*k) := by
  have hi : 1/exp (-k)=exp k := by simp [one_div,← exp_neg]
  rw [hi,← exp_mul]
  calc
    exp (-k)*e*exp (k*t)=e*(exp (-k)*exp (k*t)) := by ring
    _ = _ := by rw [← exp_add]; congr 2; ring

/-- For each fixed alphabet size N+1 with C<log N, moments above order
two are unbounded at actual global Shannon-capacity-achieving priors.
Both alphabets stay exactly `Option (Fin N)` throughout the construction. -/
theorem fixed_alphabet_unbounded (C t : ℝ) (hC : 0 < C)
    (hupper : C < log N) (ht : 1 < t) (R : ℝ) :
    ∃ (p : Option (Fin N) → ℝ) (W : Option (Fin N) → Option (Fin N) → ℝ),
      (∀ i, 0 < p i) ∧ (∑ i, p i=1) ∧
      (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j, W i j=1) ∧
      (∀ j, 0 < outputLaw p W j) ∧ mutualInformation p W=C ∧
      (∀ r : Option (Fin N) → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i=1) →
        mutualInformation r W ≤ C) ∧ R < moment p W (outputLaw p W) t := by
  have hc := (commonCapacity_tendsto C).eventually (Ioo_mem_nhds hC hupper)
  have hr := (rare_lower_tendsto C t hC ht).eventually (eventually_gt_atTop R)
  have hall : ∀ᶠ k : ℝ in atTop,
      C < k ∧ commonCapacity C k ∈ Set.Ioo 0 (log N) ∧
        R < C/k*exp ((t-1)*k) := by
    filter_upwards [eventually_gt_atTop C,hc,hr] with k hk hc hr
    exact ⟨hk,hc,hr⟩
  obtain ⟨k,hk,hcommon,hlarge⟩ := hall.exists
  let η := exp (-k)
  let e := success C k
  have hη : η ∈ Set.Ioo 0 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos (hC.trans hk))⟩
  have he : e ∈ Set.Ioo 0 1 := success_mem C k
  obtain ⟨s,_hs,hW⟩ := ClassicalSymmetric.exists_balanced_capacity
    (commonCapacity C k) hcommon.1.le hcommon.2.le
  have hb := block_balanced hW hη he (success_cost hC hk) rfl
  let p := blockPrior (N := N) η
  let W := blockChannel (ClassicalSymmetric.channel (N := N) s) e
  have ho : outputLaw p W=blockOutput η e := funext hb.output
  refine ⟨p,W,?_,hb.ps,hb.wn,hb.ws,?_,balanced_mutualInformation hb,
    balanced_maximizes_mutualInformation hb,?_⟩
  · intro i
    cases i with
    | none => exact hη.1
    | some i => exact div_pos (sub_pos.mpr hη.2) (by exact_mod_cast NeZero.pos N)
  · intro j
    rw [ho]
    exact hb.qp j
  · have hm := rare_cell_bound hb hη.1 he.1 t
    rw [exponential_rare_cell] at hm
    have hmass := mul_le_mul_of_nonneg_right (success_lower hC hk) (exp_pos ((t-1)*k)).le
    exact hlarge.trans_le (hmass.trans hm)

end
end InformationUnification.ClassicalSupercritical
