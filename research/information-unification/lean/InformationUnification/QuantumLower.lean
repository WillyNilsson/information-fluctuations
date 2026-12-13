import InformationUnification.QuantumAsymptotics

/-!
# Matching quantum fractional asymptotics at an actual capacity optimum

A spectrum with one large coordinate and equal positive small coordinates
has prescribed Shannon entropy. Its actual Fourier pure-state ensemble
globally attains that capacity. The tail mass obeys `p log d → C`, which
gives the sharp leading lower constant for every `0 < t ≤ 1`.
-/

namespace InformationUnification.QuantumLower
open Real Filter Finset
open scoped Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

def binaryCost (p : ℝ) : ℝ := negMulLog p+negMulLog (1-p)

theorem binaryCost_continuous : Continuous binaryCost := by
  unfold binaryCost
  exact continuous_negMulLog.add
    (continuous_negMulLog.comp (continuous_const.sub continuous_id))

@[simp] theorem binaryCost_zero : binaryCost 0=0 := by simp [binaryCost]
@[simp] theorem binaryCost_one : binaryCost 1=0 := by simp [binaryCost]

theorem binaryCost_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) : 0 ≤ binaryCost p :=
  add_nonneg (negMulLog_nonneg hp.1 hp.2)
    (negMulLog_nonneg (by linarith [hp.2]) (by linarith [hp.1]))

theorem exists_tail_mass (C d : ℝ) (hC : 0 < C) (hupper : C < log (d-1)) :
    ∃ p : ℝ, p ∈ Set.Ioo 0 1 ∧ binaryCost p+p*log (d-1)=C := by
  have hcont : Continuous (fun p : ℝ => binaryCost p+p*log (d-1)) :=
    binaryCost_continuous.add (continuous_id.mul continuous_const)
  obtain ⟨p,hp,he⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    hcont.continuousOn (show C ∈ Set.Icc (binaryCost 0+0*log (d-1))
      (binaryCost 1+1*log (d-1)) by simpa using And.intro hC.le hupper.le)
  have hp0 : 0 < p := by
    by_contra hn
    have hz : p=0 := le_antisymm (not_lt.mp hn) hp.1
    subst p
    simp only [binaryCost_zero, zero_mul, zero_add] at he
    linarith
  have hp1 : p < 1 := by
    by_contra hn
    have hz : p=1 := le_antisymm hp.2 (not_lt.mp hn)
    subst p
    simp only [binaryCost_one, one_mul, zero_add] at he
    linarith
  exact ⟨p,⟨hp0,hp1⟩,he⟩

/-- A fixed choice of entropy-solving tail mass. Its fallback affects
only a bounded set of dimensions at every positive target capacity. -/
def tailMass (C d : ℝ) : ℝ :=
  if h : 0 < C ∧ C < log (d-1) then
    Classical.choose (exists_tail_mass C d h.1 h.2) else 1/2

theorem tailMass_mem (C d : ℝ) : tailMass C d ∈ Set.Ioo 0 1 := by
  unfold tailMass
  split_ifs with h
  · exact (Classical.choose_spec (exists_tail_mass C d h.1 h.2)).1
  · constructor <;> norm_num

theorem tailMass_entropy {C d : ℝ} (hC : 0 < C) (hupper : C < log (d-1)) :
    binaryCost (tailMass C d)+tailMass C d*log (d-1)=C := by
  unfold tailMass
  rw [dif_pos ⟨hC,hupper⟩]
  exact (Classical.choose_spec (exists_tail_mass C d hC hupper)).2

theorem dimension_sub_one_tendsto : Tendsto (fun d : ℝ => d-1) atTop atTop := by
  simpa only [sub_eq_add_neg, id_eq] using
    (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1:ℝ))))

theorem log_dimension_sub_one_tendsto :
    Tendsto (fun d : ℝ => log (d-1)) atTop atTop :=
  Real.tendsto_log_atTop.comp dimension_sub_one_tendsto

theorem tailMass_tendsto_zero (C : ℝ) (hC : 0 < C) :
    Tendsto (tailMass C) atTop (𝓝 0) := by
  have hu : Tendsto (fun d : ℝ => C/log (d-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_dimension_sub_one_tendsto
  apply squeeze_zero' (Eventually.of_forall (fun d => (tailMass_mem C d).1.le)) ?_ hu
  filter_upwards [log_dimension_sub_one_tendsto.eventually (eventually_gt_atTop C)] with d hd
  have hlog : 0 < log (d-1) := hC.trans hd
  apply (le_div_iff₀ hlog).mpr
  have hn := binaryCost_nonneg (show tailMass C d ∈ Set.Icc 0 1 from
    ⟨(tailMass_mem C d).1.le,(tailMass_mem C d).2.le⟩)
  linarith [tailMass_entropy hC hd]

theorem tailMass_times_log_sub_one (C : ℝ) (hC : 0 < C) :
    Tendsto (fun d : ℝ => tailMass C d*log (d-1)) atTop (𝓝 C) := by
  have hh : Tendsto (fun d : ℝ => binaryCost (tailMass C d)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, binaryCost_zero] using
      binaryCost_continuous.continuousAt.tendsto.comp (tailMass_tendsto_zero C hC)
  have hs : Tendsto (fun d : ℝ => C-binaryCost (tailMass C d)) atTop (𝓝 C) := by
    simpa using (tendsto_const_nhds (x := C)).sub hh
  apply hs.congr'
  filter_upwards [log_dimension_sub_one_tendsto.eventually (eventually_gt_atTop C)] with d hd
  linarith [tailMass_entropy hC hd]

theorem dimension_ratio_tendsto : Tendsto (fun d : ℝ => d/(d-1)) atTop (𝓝 1) := by
  have hi : Tendsto (fun d : ℝ => 1/(d-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop dimension_sub_one_tendsto
  have hh : Tendsto (fun d : ℝ => 1+1/(d-1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add hi
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with d hd
  field_simp [show d-1 ≠ 0 by linarith]
  ring

theorem tailMass_times_log (C : ℝ) (hC : 0 < C) :
    Tendsto (fun d : ℝ => tailMass C d*log d) atTop (𝓝 C) := by
  have hl : Tendsto (fun d : ℝ => log (d/(d-1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, log_one] using
      (continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp dimension_ratio_tendsto
  have hb : Tendsto (fun d : ℝ => tailMass C d*log (d/(d-1))) atTop (𝓝 0) := by
    simpa using (tailMass_tendsto_zero C hC).mul hl
  have hh := (tailMass_times_log_sub_one C hC).add hb
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with d hd
  rw [log_div (by linarith : d≠0) (by linarith : d-1≠0)]
  ring

def spikeMoment (C t d : ℝ) : ℝ :=
  (1-tailMass C d)^(1-t)+(d-1)^t*(tailMass C d)^(1-t)

def normalizedMoment (C t d : ℝ) : ℝ :=
  spikeMoment C t d*(log d)^(1-t)/(d^t*C^(1-t))

/-- The explicit entropy-solving profile attains leading constant one.
The actual complex-matrix realization is proved below. -/
theorem normalizedMoment_tendsto (C t : ℝ) (hC : 0 < C) (ht : 0 < t) :
    Tendsto (normalizedMoment C t) atTop (𝓝 1) := by
  have hp := tailMass_tendsto_zero C hC
  have hlarge : Tendsto (fun d : ℝ => (1-tailMass C d)^(1-t)) atTop (𝓝 1) := by
    have hh : Tendsto (fun d : ℝ => 1-tailMass C d) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hp
    simpa using hh.rpow_const (Or.inl (by norm_num : (1:ℝ)≠0))
  have hsmall : Tendsto (fun d : ℝ => (log d)^(1-t)/d^t) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (1-t) ht).tendsto_div_nhds_zero
  have hhead : Tendsto (fun d : ℝ => (1-tailMass C d)^(1-t)*
      ((log d)^(1-t)/d^t)/C^(1-t)) atTop (𝓝 0) := by
    simpa using (hlarge.mul hsmall).div_const (C^(1-t))
  have hd : Tendsto (fun d : ℝ => (d-1)/d) atTop (𝓝 1) := by
    have hi : Tendsto (fun d : ℝ => 1/d) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hh : Tendsto (fun d : ℝ => 1-1/d) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hi
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
    field_simp [hd.ne']
  have hmass : Tendsto (fun d : ℝ => tailMass C d*log d/C) atTop (𝓝 1) := by
    simpa [hC.ne'] using (tailMass_times_log C hC).div_const C
  have htail : Tendsto (fun d : ℝ => ((d-1)/d)^t*
      (tailMass C d*log d/C)^(1-t)) atTop (𝓝 1) := by
    simpa using (hd.rpow_const (Or.inl (by norm_num : (1:ℝ)≠0))).mul
      (hmass.rpow_const (Or.inl (by norm_num : (1:ℝ)≠0)))
  have hh := hhead.add htail
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with d hd
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hm : 0 < d-1 := sub_pos.mpr hd
  have hlog : 0 < log d := log_pos hd
  have hp0 := (tailMass_mem C d).1
  unfold normalizedMoment spikeMoment
  rw [Real.div_rpow hm.le hd0.le,
    Real.div_rpow (mul_pos hp0 hlog).le hC.le, Real.mul_rpow hp0.le hlog.le]
  ring

variable {N : ℕ} [NeZero N]

/-- A probability spectrum with one large coordinate and equal tails. -/
def spikeSpectrum (p : ℝ) (j : ZMod N) : ℝ :=
  if j=0 then 1-p else p/((N:ℝ)-1)

theorem sum_spikeSpectrum (f : ℝ → ℝ) (p : ℝ) :
    (∑ j : ZMod N, f (spikeSpectrum p j)) =
      f (1-p)+((N:ℝ)-1)*f (p/((N:ℝ)-1)) := by
  classical
  calc
    _ = ∑ j : ZMod N, ((if j=0 then f (1-p)-f (p/((N:ℝ)-1)) else 0)+
        f (p/((N:ℝ)-1))) := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j=0 <;> simp [spikeSpectrum, hj]
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const,
        card_univ, ZMod.card, nsmul_eq_mul]
      ring

theorem spikeSpectrum_sum (p : ℝ) (hN : (1:ℝ)<N) :
    ∑ j : ZMod N, spikeSpectrum p j=1 := by
  have hh := sum_spikeSpectrum (N := N) (fun x => x) p
  rw [hh]
  field_simp [show (N:ℝ)-1≠0 by linarith]
  ring

omit [NeZero N] in
theorem spikeSpectrum_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hN : (1:ℝ)<N) :
    ∀ j : ZMod N, 0 < spikeSpectrum p j := by
  intro j
  unfold spikeSpectrum
  split_ifs
  · linarith [hp.2]
  · exact div_pos hp.1 (sub_pos.mpr hN)

theorem spikeSpectrum_entropy {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hN : (1:ℝ)<N) :
    QuantumFourier.entropy (spikeSpectrum (N := N) p) =
      binaryCost p+p*log ((N:ℝ)-1) := by
  unfold QuantumFourier.entropy
  rw [sum_spikeSpectrum (fun x => x*log x) p]
  rw [log_div hp.1.ne' (show (N:ℝ)-1≠0 by linarith)]
  unfold binaryCost negMulLog
  field_simp [show (N:ℝ)-1≠0 by linarith]
  ring

theorem spikeSpectrum_power_sum {p : ℝ} (hp : 0 < p) (hN : (1:ℝ)<N) (t : ℝ) :
    (∑ j : ZMod N, (spikeSpectrum p j)^(1-t)) =
      (1-p)^(1-t)+((N:ℝ)-1)^t*p^(1-t) := by
  rw [sum_spikeSpectrum (fun x => x^(1-t)) p]
  have hm : 0 < (N:ℝ)-1 := sub_pos.mpr hN
  rw [Real.div_rpow hp.le hm.le]
  congr 1
  have he : ((N:ℝ)-1)^t*((N:ℝ)-1)^(1-t)=(N:ℝ)-1 := by
    rw [← Real.rpow_add hm, show t+(1-t)=1 by ring, Real.rpow_one]
  calc
    ((N:ℝ)-1)*(p^(1-t)/((N:ℝ)-1)^(1-t)) =
        (((N:ℝ)-1)/((N:ℝ)-1)^(1-t))*p^(1-t) := by ring
    _ = _ := by
      congr 1
      exact (div_eq_iff (Real.rpow_pos_of_pos hm _).ne').mpr he.symm

/-- Actual Fourier states with exactly the target capacity and the
explicit entropy-solving fractional profile. All competing priors are
included in the capacity statement. -/
theorem actual_capacity_and_profile (C : ℝ) (hC : 0 < C) (hN : (1:ℝ)<N)
    (hupper : C < log ((N:ℝ)-1)) :
    let q := spikeSpectrum (N := N) (tailMass C N)
    (∀ j, 0 < q j) ∧ (∑ j, q j=1) ∧
      Channel.information QuantumFourier.prior (QuantumFourier.state q)=C ∧
      (∀ p : ZMod N → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x=1) →
        Channel.information p (QuantumFourier.state q) ≤ C) ∧
      (∀ t : ℝ, 0 ≤ t → Channel.petzMoment QuantumFourier.prior
        (QuantumFourier.state q) t=spikeMoment C t N) := by
  let q := spikeSpectrum (N := N) (tailMass C N)
  have hq : ∀ j, 0 < q j := spikeSpectrum_pos (tailMass_mem C N) hN
  have hu : ∑ j, q j=1 := spikeSpectrum_sum _ hN
  have hentropy : QuantumFourier.entropy q=C :=
    (spikeSpectrum_entropy (tailMass_mem C N) hN).trans (tailMass_entropy hC hupper)
  have hcap := QuantumFourier.capacity_attained q hq hu
  have hi := hcap.1.trans hentropy
  refine ⟨hq,hu,hi,?_,?_⟩
  · intro p hp hp1
    exact (hcap.2 p hp hp1).trans_eq hi
  · intro t ht
    rw [QuantumFourier.petzMoment_formula q hq hu t ht]
    exact spikeSpectrum_power_sum (tailMass_mem C N).1 hN t

/-- The quantum lower asymptotic is realized by normalized complex
pure states, with a globally capacity-achieving uniform prior. -/
theorem eventual_quantum_lower_bound (C t ε : ℝ)
    (hC : 0 < C) (ht : 0 < t) (hε : 0 < ε) :
    ∃ d₀ : ℝ, ∀ (N : ℕ) [NeZero N], d₀ ≤ (N:ℝ) →
      ∃ q : ZMod N → ℝ, (∀ j, 0 < q j) ∧ (∑ j, q j=1) ∧
        (∀ x, (QuantumFourier.state q x).PosSemidef) ∧
        (∀ x, (QuantumFourier.state q x).trace=1) ∧
        Channel.information QuantumFourier.prior (QuantumFourier.state q)=C ∧
        (∀ p : ZMod N → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x=1) →
          Channel.information p (QuantumFourier.state q) ≤ C) ∧
        1-ε ≤ Channel.petzMoment QuantumFourier.prior (QuantumFourier.state q) t*
          (log N)^(1-t)/((N:ℝ)^t*C^(1-t)) := by
  have hlim := (normalizedMoment_tendsto C t hC ht).eventually
    (Ioi_mem_nhds (show 1-ε < (1:ℝ) by linarith))
  have hall : ∀ᶠ d : ℝ in atTop,
      1 < d ∧ C < log (d-1) ∧ 1-ε < normalizedMoment C t d := by
    filter_upwards [eventually_gt_atTop (1:ℝ),
      log_dimension_sub_one_tendsto.eventually (eventually_gt_atTop C),hlim] with d hd hc hm
    exact ⟨hd,hc,hm⟩
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.mp hall
  refine ⟨d₀,?_⟩
  intro N _ hN
  obtain ⟨hd,hupper,hm⟩ := hd₀ N hN
  let q := spikeSpectrum (N := N) (tailMass C N)
  obtain ⟨hq,hu,hinfo,hopt,hM⟩ := actual_capacity_and_profile C hC hd hupper
  refine ⟨q,hq,hu,QuantumFourier.state_posSemidef q,
    QuantumFourier.state_trace q (fun j => (hq j).le) hu,hinfo,hopt,?_⟩
  rw [hM t ht.le]
  exact hm.le

end
end InformationUnification.QuantumLower
