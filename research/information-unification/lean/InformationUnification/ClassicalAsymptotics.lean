import InformationUnification.ClassicalErasure

/-!
# Uniform sharp classical leading envelope

The exact finite-capacity bound has normalized limit one, uniformly over
actual globally maximizing finite-channel priors. The separately proved
erasure construction supplies the matching lower constant.
-/

namespace InformationUnification.ClassicalAsymptotics
open Real Filter Finset Extensions.Dispersion
open scoped Topology
open InformationUnification.Capacity InformationUnification.CapacityFractional
noncomputable section

theorem powerRemainder_normalized_tendsto (t : ℝ) (ht : 0 < t) :
    Tendsto (fun d : ℝ => powerRemainder t d/d^(1+t)) atTop (𝓝 1) := by
  have hi : Tendsto (fun d : ℝ => 1/d^t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop ht)
  have hj : Tendsto (fun d : ℝ => 1/d^(1+t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))
  have hh : Tendsto (fun d : ℝ => 1-(1+t)*(1/d^t)+t*(1/d^(1+t))) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (hi.const_mul (1+t))).add
      (hj.const_mul t)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  unfold powerRemainder
  rw [Real.rpow_add hd, Real.rpow_one]
  field_simp [hd.ne',(Real.rpow_pos_of_pos hd t).ne']

theorem phi_normalized_tendsto :
    Tendsto (fun d : ℝ => phi d/(d*log d)) atTop (𝓝 1) := by
  have hi : Tendsto (fun d : ℝ => 1/d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl : Tendsto (fun d : ℝ => 1/log d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hh : Tendsto (fun d : ℝ => 1-1/log d+(1/d)*(1/log d)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hl).add (hi.mul hl)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with d hd
  unfold phi
  field_simp [(zero_lt_one.trans hd).ne',(log_pos hd).ne']

def normalizedEnvelope (C t d : ℝ) : ℝ :=
  (1+C*coefficient t d)*log d/(C*d^t)

theorem normalizedEnvelope_tendsto (C t : ℝ) (hC : 0 < C) (ht : 0 < t) :
    Tendsto (normalizedEnvelope C t) atTop (𝓝 1) := by
  have hl : Tendsto (fun d : ℝ => log d/d^t) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop ht).tendsto_div_nhds_zero
  have hh := (hl.div_const C).add
    ((powerRemainder_normalized_tendsto t ht).div phi_normalized_tendsto
      (by norm_num : (1:ℝ)≠0))
  simp only [zero_div, div_one, zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with d hd
  have hd0 := zero_lt_one.trans hd
  have hphi : phi d ≠ 0 := by
    intro he
    exact hd.ne' ((phi_eq_zero_iff hd0.le).mp he)
  unfold normalizedEnvelope coefficient
  dsimp only [Pi.div_apply]
  rw [Real.rpow_add hd0, Real.rpow_one]
  field_simp [hC.ne',hd0.ne',(Real.rpow_pos_of_pos hd0 t).ne',
    (log_pos hd).ne',hphi]

/-- A single threshold controls every actual capacity-achieving finite
channel of the prescribed positive capacity, including zero prior weights
and unused outputs. Its dimension parameter is the smaller alphabet. -/
theorem eventual_classical_upper_bound (C t ε : ℝ)
    (hC : 0 < C) (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) :
    ∃ d₀ : ℝ, ∀ {X Y : Type*} [Fintype X] [Fintype Y],
      d₀ ≤ ((min (Fintype.card X) (Fintype.card Y) : ℕ):ℝ) →
      ∀ (p : X → ℝ) (W : X → Y → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i=1) →
        (∀ i j, 0 ≤ W i j) → (∀ i, ∑ j, W i j=1) →
        (∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i=1) →
          mutualInformation r W ≤ mutualInformation p W) →
        mutualInformation p W=C →
        moment p W (outputLaw p W) t*
          log (min (Fintype.card X) (Fintype.card Y) : ℕ)/
          (C*((min (Fintype.card X) (Fintype.card Y) : ℕ):ℝ)^t) ≤ 1+ε := by
  have hlim := (normalizedEnvelope_tendsto C t hC ht).eventually
    (Iio_mem_nhds (show (1:ℝ)<1+ε by linarith))
  have hall : ∀ᶠ d : ℝ in atTop, 1 < d ∧ normalizedEnvelope C t d < 1+ε := by
    filter_upwards [eventually_gt_atTop (1:ℝ),hlim] with d hd hh
    exact ⟨hd,hh⟩
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.mp hall
  refine ⟨d₀,?_⟩
  intro X Y _ _ hd p W hp hunit hW hrows hopt hinfo
  let d : ℝ := (min (Fintype.card X) (Fintype.card Y) : ℕ)
  obtain ⟨hd1,hbound⟩ := hd₀ d hd
  have hh := CapacityFractional.capacity_envelope_of_optimizer p W hp hunit hW hrows hopt ht ht1
  rw [hinfo] at hh
  have hscale : 0 ≤ log d/(C*d^t) := div_nonneg (log_pos hd1).le
    (mul_pos hC (Real.rpow_pos_of_pos (zero_lt_one.trans hd1) t)).le
  have hscaled := mul_le_mul_of_nonneg_right hh hscale
  have he : moment p W (outputLaw p W) t*log d/(C*d^t) ≤ normalizedEnvelope C t d := by
    simpa only [normalizedEnvelope, ← mul_div_assoc] using hscaled
  exact he.trans hbound.le

/-- The same uniform upper theorem accepts any larger alphabet budget.
In particular it applies when both input and output sizes are at most d. -/
theorem eventual_classical_upper_bound_with_budget (C t ε : ℝ)
    (hC : 0 < C) (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) :
    ∃ d₀ : ℝ, ∀ d : ℝ, d₀ ≤ d →
      ∀ {X Y : Type*} [Fintype X] [Fintype Y],
        ((min (Fintype.card X) (Fintype.card Y) : ℕ):ℝ) ≤ d →
        ∀ (p : X → ℝ) (W : X → Y → ℝ),
          (∀ i, 0 ≤ p i) → (∑ i, p i=1) →
          (∀ i j, 0 ≤ W i j) → (∀ i, ∑ j, W i j=1) →
          (∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i=1) →
            mutualInformation r W ≤ mutualInformation p W) →
          mutualInformation p W=C →
          moment p W (outputLaw p W) t*log d/(C*d^t) ≤ 1+ε := by
  have hlim := (normalizedEnvelope_tendsto C t hC ht).eventually
    (Iio_mem_nhds (show (1:ℝ)<1+ε by linarith))
  have hall : ∀ᶠ d : ℝ in atTop, 1 < d ∧ normalizedEnvelope C t d < 1+ε := by
    filter_upwards [eventually_gt_atTop (1:ℝ),hlim] with d hd hh
    exact ⟨hd,hh⟩
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.mp hall
  refine ⟨d₀,?_⟩
  intro d hd X Y _ _ hsize p W hp hunit hW hrows hopt hinfo
  obtain ⟨hd1,hbound⟩ := hd₀ d hd
  obtain ⟨a,b,hb,hab,hs⟩ := exists_scalar_majorant ht ht1 hd1
  have hh := optimizer_bound_from_affine p W hp hunit hW hrows hopt ht.le hsize hb hab hs
  rw [hinfo] at hh
  have hscale : 0 ≤ log d/(C*d^t) := div_nonneg (log_pos hd1).le
    (mul_pos hC (Real.rpow_pos_of_pos (zero_lt_one.trans hd1) t)).le
  have hscaled := mul_le_mul_of_nonneg_right hh hscale
  have he : moment p W (outputLaw p W) t*log d/(C*d^t) ≤ normalizedEnvelope C t d := by
    simpa only [normalizedEnvelope, ← mul_div_assoc] using hscaled
  exact he.trans hbound.le

def normalizedLowerOutput (C t d : ℝ) : ℝ :=
  (1-C/log d+C/log d*d^t)*log (d+1)/(C*(d+1)^t)

theorem dimension_succ_ratio_tendsto :
    Tendsto (fun d : ℝ => (d+1)/d) atTop (𝓝 1) := by
  have hi : Tendsto (fun d : ℝ => 1/d) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hh : Tendsto (fun d : ℝ => 1+1/d) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add hi
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  field_simp [hd.ne']

theorem log_dimension_succ_ratio_tendsto :
    Tendsto (fun d : ℝ => log (d+1)/log d) atTop (𝓝 1) := by
  have hl : Tendsto (fun d : ℝ => log ((d+1)/d)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,log_one] using
      (continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp dimension_succ_ratio_tendsto
  have he := hl.div_atTop Real.tendsto_log_atTop
  have hh : Tendsto (fun d : ℝ => 1+log ((d+1)/d)/log d) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add he
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with d hd
  rw [log_div (by linarith : d+1≠0) (by linarith : d≠0)]
  field_simp [(log_pos hd).ne']
  ring

/-- The one-symbol erasure overhead disappears in the formal normalized
limit: this normalizes by the larger alphabet size d+1, not by d. -/
theorem normalizedLowerOutput_tendsto (C t : ℝ) (hC : 0 < C) (ht : 0 < t) :
    Tendsto (normalizedLowerOutput C t) atTop (𝓝 1) := by
  have hd : Tendsto (fun d : ℝ => d/(d+1)) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using
      dimension_succ_ratio_tendsto.inv₀ (by norm_num : (1:ℝ)≠0)
  have hpow : Tendsto (fun d : ℝ => (d/(d+1))^t) atTop (𝓝 1) := by
    simpa using hd.rpow_const (p := t) (Or.inl (by norm_num : (1:ℝ)≠0))
  have hh := ((ClassicalErasure.normalizedMoment_tendsto C t hC ht).mul
    log_dimension_succ_ratio_tendsto).mul hpow
  simp only [one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with d hd
  have hd0 := zero_lt_one.trans hd
  have hdp : 0 < d+1 := by linarith
  unfold normalizedLowerOutput ClassicalErasure.normalizedMoment
  rw [Real.div_rpow hd0.le hdp.le]
  field_simp [hC.ne',(log_pos hd).ne',(Real.rpow_pos_of_pos hd0 t).ne',
    (Real.rpow_pos_of_pos hdp t).ne']

/-- Matching lower bound with the actual larger alphabet N+1 in the
normalization. Both alphabets are bounded by that same budget. -/
theorem eventual_classical_lower_bound_output_size (C t ε : ℝ)
    (hC : 0 < C) (ht : 0 < t) (hε : 0 < ε) :
    ∃ d₀ : ℝ, ∀ (N : ℕ) [NeZero N], d₀ ≤ (N:ℝ) →
      ∃ W : Fin N → Option (Fin N) → ℝ,
        (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j, W i j=1) ∧
        mutualInformation ClassicalErasure.prior W=C ∧
        (∀ p : Fin N → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i=1) →
          mutualInformation p W ≤ C) ∧
        1-ε ≤ moment ClassicalErasure.prior W (outputLaw ClassicalErasure.prior W) t*
          log ((N:ℝ)+1)/(C*((N:ℝ)+1)^t) := by
  have hlim := (normalizedLowerOutput_tendsto C t hC ht).eventually
    (Ioi_mem_nhds (show 1-ε < (1:ℝ) by linarith))
  have hall : ∀ᶠ d : ℝ in atTop,
      1 < d ∧ C < log d ∧ 1-ε < normalizedLowerOutput C t d := by
    filter_upwards [eventually_gt_atTop (1:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_gt_atTop C),hlim] with d hd hc hm
    exact ⟨hd,hc,hm⟩
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.mp hall
  refine ⟨d₀,?_⟩
  intro N _ hN
  obtain ⟨_hd,hupper,hm⟩ := hd₀ N hN
  have hlog : 0 < log N := hC.trans hupper
  have he : 0 < C/log N := div_pos hC hlog
  have he1 : C/log N < 1 := (div_lt_one hlog).mpr hupper
  have hb := ClassicalErasure.balanced (N := N) he he1
  have hcap := ClassicalErasure.capacity (N := N) he he1
  have heq : C/log N*log N=C := div_mul_cancel₀ _ hlog.ne'
  rw [heq] at hcap
  refine ⟨ClassicalErasure.channel (C/log N),hb.wn,hb.ws,hcap.1,hcap.2,?_⟩
  rw [ClassicalErasure.moment_formula he he1]
  exact hm.le

end
end InformationUnification.ClassicalAsymptotics
