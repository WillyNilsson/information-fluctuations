import InformationUnification.QuantumSmallCapacity

/-!
# Actual Fourier lower bound at fixed dimension and vanishing capacity

An entropy solution restricted to (0,1/2) is available in every dimension
at least two. Elementary entropy bounds prove the inverse-entropy scaling
instead of assuming it. The resulting matrices globally attain exactly
the prescribed small Holevo capacity.
-/

namespace InformationUnification.QuantumSmallLower
open Real Filter Finset
open scoped Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open InformationUnification.QuantumLower
noncomputable section

def smallEntropy (d p : ℝ) : ℝ := binaryCost p+p*log (d-1)
def halfEntropy (d : ℝ) : ℝ := log 2+log (d-1)/2

theorem binaryCost_half : binaryCost (1/2)=log 2 := by
  norm_num [binaryCost,negMulLog,log_div]
  ring

theorem halfEntropy_pos {d : ℝ} (hd : 2 ≤ d) : 0 < halfEntropy d := by
  have hl : 0 ≤ log (d-1) := log_nonneg (by linarith)
  have h2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  unfold halfEntropy
  linarith

theorem exists_small_mass (d C : ℝ) (hC : 0 < C) (hupper : C < halfEntropy d) :
    ∃ p : ℝ, p ∈ Set.Ioo 0 (1/2) ∧ smallEntropy d p=C := by
  have hc : Continuous (smallEntropy d) :=
    binaryCost_continuous.add (continuous_id.mul continuous_const)
  obtain ⟨p,hp,he⟩ := intermediate_value_Icc (show (0:ℝ)≤1/2 by norm_num) hc.continuousOn
    (show C ∈ Set.Icc (smallEntropy d 0) (smallEntropy d (1/2)) by
      simp only [smallEntropy,binaryCost_zero,binaryCost_half,zero_mul,zero_add]
      change 0 ≤ C ∧ C ≤ log 2+(1/2)*log (d-1)
      constructor
      · exact hC.le
      · simpa only [halfEntropy,div_eq_mul_inv,mul_comm,one_mul] using hupper.le)
  have hp0 : 0 < p := by
    by_contra hn
    have hz : p=0 := le_antisymm (not_lt.mp hn) hp.1
    subst p
    simp only [smallEntropy,binaryCost_zero,zero_mul,zero_add] at he
    linarith
  have hp1 : p < 1/2 := by
    by_contra hn
    have hz : p=1/2 := le_antisymm hp.2 (not_lt.mp hn)
    subst p
    have hh : smallEntropy d (1/2)=halfEntropy d := by
      rw [smallEntropy,binaryCost_half]
      unfold halfEntropy
      ring
    rw [hh] at he
    linarith
  exact ⟨p,⟨hp0,hp1⟩,he⟩

def mass (d C : ℝ) : ℝ :=
  if h : 0 < C ∧ C < halfEntropy d then
    Classical.choose (exists_small_mass d C h.1 h.2) else 1/4

theorem mass_mem (d C : ℝ) : mass d C ∈ Set.Ioo 0 (1/2) := by
  unfold mass
  split_ifs with h
  · exact (Classical.choose_spec (exists_small_mass d C h.1 h.2)).1
  · constructor <;> norm_num

theorem mass_entropy {d C : ℝ} (hC : 0 < C) (hupper : C < halfEntropy d) :
    smallEntropy d (mass d C)=C := by
  unfold mass
  rw [dif_pos ⟨hC,hupper⟩]
  exact (Classical.choose_spec (exists_small_mass d C hC hupper)).2

theorem mass_entropy_eventually (d : ℝ) (hd : 2 ≤ d) :
    ∀ᶠ L : ℝ in atTop, smallEntropy d (mass d (exp (-L)))=exp (-L) := by
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (Iio_mem_nhds (halfEntropy_pos hd))] with L hL
  exact mass_entropy (exp_pos _) hL

theorem negMulLog_one_sub_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 ≤ negMulLog (1-p) ∧ negMulLog (1-p) ≤ p := by
  have hs : 0 < 1-p := sub_pos.mpr hp1
  refine ⟨negMulLog_nonneg hs.le (by linarith),?_⟩
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv] at hh
  have hm := mul_le_mul_of_nonneg_left hh hs.le
  rw [mul_sub,mul_inv_cancel₀ hs.ne',mul_one] at hm
  unfold negMulLog
  nlinarith

theorem entropy_bounds {d p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Ioo 0 (1/2)) :
    p*log (1/p) ≤ smallEntropy d p ∧
      smallEntropy d p ≤ p*(log (1/p)+(1+log (d-1))) := by
  have hrest := negMulLog_one_sub_bounds hp.1 (by linarith [hp.2])
  have hl : 0 ≤ log (d-1) := log_nonneg (by linarith)
  have hpl := mul_nonneg hp.1.le hl
  unfold smallEntropy binaryCost
  rw [one_div,log_inv]
  unfold negMulLog at *
  constructor <;> nlinarith

theorem entropy_lower_log_two {d p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Ioo 0 (1/2)) :
    p*log 2 ≤ smallEntropy d p := by
  have hl := log_le_log hp.1 hp.2.le
  have hhalf : log ((1:ℝ)/2)= -log 2 := by rw [log_div one_ne_zero (by norm_num),log_one]; ring
  rw [hhalf] at hl
  have hm := mul_le_mul_of_nonneg_left hl hp.1.le
  have hbound := (entropy_bounds hd hp).1
  rw [one_div,log_inv] at hbound
  nlinarith

theorem mass_tendsto_zero (d : ℝ) (hd : 2 ≤ d) :
    Tendsto (fun L : ℝ => mass d (exp (-L))) atTop (𝓝 0) := by
  have hu : Tendsto (fun L : ℝ => exp (-L)/log 2) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.div_const (log 2)
  apply squeeze_zero' (Eventually.of_forall (fun L => (mass_mem d (exp (-L))).1.le)) ?_ hu
  filter_upwards [mass_entropy_eventually d hd] with L he
  apply (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
  exact (entropy_lower_log_two hd (mass_mem d (exp (-L)))).trans_eq he

def logMass (d L : ℝ) : ℝ := log (1/mass d (exp (-L)))

theorem logMass_tendsto (d : ℝ) (hd : 2 ≤ d) : Tendsto (logMass d) atTop atTop := by
  have hlin : Tendsto (fun L : ℝ => L+log (log 2)) atTop atTop := by
    simpa only [id_eq] using tendsto_id.atTop_add (tendsto_const_nhds (x := log (log 2)))
  apply tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [mass_entropy_eventually d hd] with L he
  have h2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hmass := (mass_mem d (exp (-L))).1
  have hb : mass d (exp (-L)) ≤ exp (-L)/log 2 :=
    (le_div_iff₀ h2).mpr ((entropy_lower_log_two hd (mass_mem d (exp (-L)))).trans_eq he)
  have hl := log_le_log hmass hb
  rw [log_div (exp_ne_zero _) h2.ne',log_exp] at hl
  unfold logMass
  rw [one_div,log_inv]
  linarith

def informationRatio (d L : ℝ) : ℝ :=
  exp (-L)/(mass d (exp (-L))*logMass d L)

theorem informationRatio_tendsto (d : ℝ) (hd : 2 ≤ d) :
    Tendsto (informationRatio d) atTop (𝓝 1) := by
  let K := 1+log (d-1)
  have hu : Tendsto (fun L : ℝ => 1+K/logMass d L) atTop (𝓝 1) := by
    have hh : Tendsto (fun L : ℝ => K/logMass d L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (logMass_tendsto d hd)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [mass_entropy_eventually d hd,
      (logMass_tendsto d hd).eventually (eventually_gt_atTop (1:ℝ))] with L he hL
    have hp := (mass_mem d (exp (-L))).1
    unfold informationRatio
    apply (le_div_iff₀ (mul_pos hp (zero_lt_one.trans hL))).mpr
    have hb := (entropy_bounds hd (mass_mem d (exp (-L)))).1
    rw [he] at hb
    simpa only [one_mul,logMass] using hb
  · filter_upwards [mass_entropy_eventually d hd,
      (logMass_tendsto d hd).eventually (eventually_gt_atTop (1:ℝ))] with L he hL
    have hp := (mass_mem d (exp (-L))).1
    unfold informationRatio
    apply (div_le_iff₀ (mul_pos hp (zero_lt_one.trans hL))).mpr
    have hb := (entropy_bounds hd (mass_mem d (exp (-L)))).2
    rw [he] at hb
    have heq : (1+K/logMass d L)*(mass d (exp (-L))*logMass d L)=
        mass d (exp (-L))*(logMass d L+K) := by
      field_simp [(zero_lt_one.trans hL).ne']
    rw [heq]
    exact hb

theorem log_shift_div_tendsto (K : ℝ) :
    Tendsto (fun u : ℝ => log (u+K)/u) atTop (𝓝 0) := by
  have hshift : Tendsto (fun u : ℝ => u+K) atTop atTop := by
    simpa only [id_eq] using tendsto_id.atTop_add (tendsto_const_nhds (x := K))
  have hl : Tendsto (fun u : ℝ => log (u+K)/(u+K)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hshift
  have hr : Tendsto (fun u : ℝ => (u+K)/u) atTop (𝓝 1) := by
    have hi : Tendsto (fun u : ℝ => K/u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hh : Tendsto (fun u : ℝ => 1+K/u) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add hi
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    field_simp [hu.ne']
  have hh := hl.mul hr
  simp only [zero_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (max 0 (-K))] with u hu
  have hu0 : 0 < u := (le_max_left _ _).trans_lt hu
  have huk : 0 < u+K := by have hh := (le_max_right 0 (-K)).trans_lt hu; linarith
  field_simp [hu0.ne',huk.ne']

theorem log_information_per_mass_tendsto (d : ℝ) (hd : 2 ≤ d) :
    Tendsto (fun L : ℝ => log (exp (-L)/mass d (exp (-L)))/logMass d L) atTop (𝓝 0) := by
  let K := 1+log (d-1)
  have hupper : Tendsto (fun L : ℝ => log (logMass d L+K)/logMass d L) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using (log_shift_div_tendsto K).comp (logMass_tendsto d hd)
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [mass_entropy_eventually d hd,
      (logMass_tendsto d hd).eventually (eventually_gt_atTop (1:ℝ))] with L he hL
    have hp := (mass_mem d (exp (-L))).1
    have hb := (entropy_bounds hd (mass_mem d (exp (-L)))).1
    rw [he] at hb
    have hratio : logMass d L ≤ exp (-L)/mass d (exp (-L)) :=
      (le_div_iff₀ hp).mpr (by simpa only [logMass,mul_comm] using hb)
    exact div_nonneg (log_nonneg (hL.le.trans hratio)) (zero_lt_one.trans hL).le
  · filter_upwards [mass_entropy_eventually d hd,
      (logMass_tendsto d hd).eventually (eventually_gt_atTop (1:ℝ))] with L he hL
    have hp := (mass_mem d (exp (-L))).1
    have hb := (entropy_bounds hd (mass_mem d (exp (-L)))).2
    rw [he] at hb
    have hratio : exp (-L)/mass d (exp (-L)) ≤ logMass d L+K :=
      (div_le_iff₀ hp).mpr (by simpa only [logMass,K,mul_comm] using hb)
    exact div_le_div_of_nonneg_right (log_le_log (div_pos (exp_pos _) hp) hratio)
      (zero_lt_one.trans hL).le

theorem capacity_log_ratio_tendsto (d : ℝ) (hd : 2 ≤ d) :
    Tendsto (fun L : ℝ => L/logMass d L) atTop (𝓝 1) := by
  have hh : Tendsto (fun L : ℝ => 1-log (exp (-L)/mass d (exp (-L)))/logMass d L)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (log_information_per_mass_tendsto d hd)
  apply hh.congr'
  filter_upwards [(logMass_tendsto d hd).eventually (eventually_gt_atTop (1:ℝ))] with L hL
  rw [log_div (exp_ne_zero _) (mass_mem d (exp (-L))).1.ne',log_exp]
  have hu : logMass d L= -log (mass d (exp (-L))) := by rw [logMass,one_div,log_inv]
  have hne := (zero_lt_one.trans hL).ne'
  rw [hu] at hne ⊢
  field_simp [neg_ne_zero.mp hne]
  ring

/-- The inverse-entropy scaling is proved for the chosen exact entropy
solution, including dimension two. -/
theorem mass_capacity_ratio_tendsto (d : ℝ) (hd : 2 ≤ d) :
    Tendsto (fun L : ℝ => mass d (exp (-L))*L/exp (-L)) atTop (𝓝 1) := by
  have hh := (capacity_log_ratio_tendsto d hd).div (informationRatio_tendsto d hd)
    (by norm_num : (1:ℝ)≠0)
  simp only [div_one] at hh
  apply hh.congr'
  filter_upwards [(logMass_tendsto d hd).eventually (eventually_gt_atTop (1:ℝ))] with L hL
  dsimp only [Pi.div_apply,informationRatio]
  field_simp [(zero_lt_one.trans hL).ne',(mass_mem d (exp (-L))).1.ne',exp_ne_zero (-L)]

def normalizedLower (d t L : ℝ) : ℝ :=
  (1-(mass d (exp (-L))/(d-1))^t)*(mass d (exp (-L))*L/exp (-L))^(1-t)

theorem normalizedLower_tendsto (d t : ℝ) (hd : 2 ≤ d) (ht : 0 < t) :
    Tendsto (normalizedLower d t) atTop (𝓝 1) := by
  have hp : Tendsto (fun L : ℝ => (mass d (exp (-L))/(d-1))^t) atTop (𝓝 0) := by
    simpa only [zero_div,zero_rpow ht.ne'] using
      ((mass_tendsto_zero d hd).div_const (d-1)).rpow_const (p := t) (Or.inr ht.le)
  have hf : Tendsto (fun L : ℝ => 1-(mass d (exp (-L))/(d-1))^t) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hp
  have hg : Tendsto (fun L : ℝ => (mass d (exp (-L))*L/exp (-L))^(1-t)) atTop (𝓝 1) := by
    simpa using (mass_capacity_ratio_tendsto d hd).rpow_const
      (p := 1-t) (Or.inl (by norm_num : (1:ℝ)≠0))
  change Tendsto (fun L : ℝ =>
    (1-(mass d (exp (-L))/(d-1))^t)*(mass d (exp (-L))*L/exp (-L))^(1-t)) atTop (𝓝 1)
  simpa using hf.mul hg

theorem normalized_profile_lower (d t L p : ℝ) (hd : 2 ≤ d) (ht : 0 < t)
    (hL : 0 < L) (hp : p ∈ Set.Ioo 0 1) :
    (1-(p/(d-1))^t)*(p*L/exp (-L))^(1-t) ≤
      ((1-p)^(1-t)+(d-1)^t*p^(1-t)-1)*L^(1-t)/
        ((d-1)^t*(exp (-L))^(1-t)) := by
  have hd0 : 0 < d-1 := by linarith
  have hbase : 1-p ≤ (1-p)^(1-t) :=
    Real.self_le_rpow_of_le_one (sub_pos.mpr hp.2).le (by linarith [hp.1]) (by linarith)
  have hscale : 0 ≤ L^(1-t)/((d-1)^t*(exp (-L))^(1-t)) :=
    div_nonneg (Real.rpow_pos_of_pos hL _).le
      (mul_pos (Real.rpow_pos_of_pos hd0 _) (Real.rpow_pos_of_pos (exp_pos _) _)).le
  have hraw : (d-1)^t*p^(1-t)-p ≤ (1-p)^(1-t)+(d-1)^t*p^(1-t)-1 := by linarith
  have hbound := mul_le_mul_of_nonneg_right hraw hscale
  have he : (1-(p/(d-1))^t)*(p*L/exp (-L))^(1-t) =
      ((d-1)^t*p^(1-t)-p)*L^(1-t)/((d-1)^t*(exp (-L))^(1-t)) := by
    rw [Real.div_rpow hp.1.le hd0.le,Real.div_rpow (mul_pos hp.1 hL).le (exp_pos _).le,
      Real.mul_rpow hp.1.le hL.le]
    have hpp : p^t*p^(1-t)=p := by
      rw [← Real.rpow_add hp.1,show t+(1-t)=1 by ring,Real.rpow_one]
    calc
      _ = ((d-1)^t*p^(1-t)-p^t*p^(1-t))*L^(1-t)/
          ((d-1)^t*(exp (-L))^(1-t)) := by
        field_simp [(Real.rpow_pos_of_pos hd0 t).ne',
          (Real.rpow_pos_of_pos (exp_pos (-L)) (1-t)).ne']
      _ = _ := by rw [hpp]
  rw [he]
  simpa only [← mul_div_assoc] using hbound

/-- In every fixed dimension at least two, actual capacity-achieving
Fourier ensembles realize the sharp small-capacity lower constant one.
The parameterization C=exp(-L) ranges over every sufficiently small
positive capacity, not merely a subsequence. -/
theorem eventual_quantum_lower_bound (N : ℕ) [NeZero N] (t ε : ℝ)
    (hd : (2:ℝ)≤N) (ht : 0 < t) (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      ∃ q : ZMod N → ℝ, (∀ j, 0 < q j) ∧ (∑ j, q j=1) ∧
        (∀ x, (QuantumFourier.state q x).PosSemidef) ∧
        (∀ x, (QuantumFourier.state q x).trace=1) ∧
        Channel.information QuantumFourier.prior (QuantumFourier.state q)=exp (-L) ∧
        (∀ p : ZMod N → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x=1) →
          Channel.information p (QuantumFourier.state q) ≤ exp (-L)) ∧
        1-ε ≤ (Channel.petzMoment QuantumFourier.prior (QuantumFourier.state q) t-1)*
          L^(1-t)/(((N:ℝ)-1)^t*(exp (-L))^(1-t)) := by
  have hlim := (normalizedLower_tendsto N t hd ht).eventually
    (Ioi_mem_nhds (show 1-ε < (1:ℝ) by linarith))
  have hall : ∀ᶠ L : ℝ in atTop,
      1 < L ∧ smallEntropy N (mass N (exp (-L)))=exp (-L) ∧
        1-ε < normalizedLower N t L := by
    filter_upwards [eventually_gt_atTop (1:ℝ),mass_entropy_eventually N hd,hlim] with L hL he hh
    exact ⟨hL,he,hh⟩
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hall
  refine ⟨L₀,?_⟩
  intro L hL
  obtain ⟨hL1,hentropy,hlower⟩ := hL₀ L hL
  let a := mass N (exp (-L))
  let q := QuantumLower.spikeSpectrum (N := N) a
  have ha : a ∈ Set.Ioo 0 1 :=
    ⟨(mass_mem N (exp (-L))).1,by have hh := (mass_mem N (exp (-L))).2; dsimp [a]; linarith⟩
  have hN : (1:ℝ)<N := by linarith
  have hq : ∀ j, 0 < q j := QuantumLower.spikeSpectrum_pos ha hN
  have hu : ∑ j, q j=1 := QuantumLower.spikeSpectrum_sum a hN
  have hqEntropy : QuantumFourier.entropy q=exp (-L) :=
    (QuantumLower.spikeSpectrum_entropy ha hN).trans hentropy
  have hcap := QuantumFourier.capacity_attained q hq hu
  have hinfo := hcap.1.trans hqEntropy
  have hM : Channel.petzMoment QuantumFourier.prior (QuantumFourier.state q) t=
      (1-a)^(1-t)+((N:ℝ)-1)^t*a^(1-t) := by
    rw [QuantumFourier.petzMoment_formula q hq hu t ht.le]
    exact QuantumLower.spikeSpectrum_power_sum ha.1 hN t
  refine ⟨q,hq,hu,QuantumFourier.state_posSemidef q,
    QuantumFourier.state_trace q (fun j => (hq j).le) hu,hinfo,?_,?_⟩
  · intro p hp hp1
    exact (hcap.2 p hp hp1).trans_eq hinfo
  · have hh := normalized_profile_lower N t L a hd ht (zero_lt_one.trans hL1) ha
    rw [← hM] at hh
    exact hlower.le.trans hh

end
end InformationUnification.QuantumSmallLower
