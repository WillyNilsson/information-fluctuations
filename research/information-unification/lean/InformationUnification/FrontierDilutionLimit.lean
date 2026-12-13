import InformationUnification.FrontierDilution

/-!
# The varying-dimension dilution limit for actual states

The scalar limits below are transferred to the explicit normalized matrix
pairs constructed in FrontierDilution. The final resource theorem retains
the background width and a common contrast interval with strict slack at
zero.
-/

namespace InformationUnification.FrontierDilution

open Matrix Finset Real Filter
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

@[simp] theorem bulkContrast_zero (T : ℝ) : bulkContrast T 0=0 := by
  simp [bulkContrast]

theorem bulkContrast_derivative (T : ℝ) : HasDerivAt (bulkContrast T) (T-1) 0 := by
  have h₁ := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id (0:ℝ))).log
    (by norm_num : (1:ℝ)-0 ≠ 0)
  have h₂ := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub
    ((hasDerivAt_id (0:ℝ)).mul_const T)).log (by simp : (1:ℝ)-0*T ≠ 0)
  convert h₁.sub h₂ using 1 <;> first | rfl | (dsimp; ring)

theorem weight_tendsto_zero (d : ℕ) :
    Tendsto (fun n : ℕ => weight d (n+1)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => (d:ℝ)+(n+1)) atTop atTop := by
    simpa only [add_assoc,add_comm,add_left_comm] using
      (tendsto_atTop_add_const_left atTop ((d:ℝ)+1)
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop))
  simpa only [weight,Nat.cast_add,Nat.cast_one] using
    (tendsto_const_nhds (x := (d:ℝ))).div_atTop hd

theorem weight_tendsto_right (d : ℕ) [NeZero d] :
    Tendsto (fun n : ℕ => weight d (n+1)) atTop (𝓝[>] 0) := by
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (weight_tendsto_zero d)
    (Eventually.of_forall (fun n => weight_positive d (n+1)))

theorem bulkContrast_tendsto_zero (T : ℝ) (d : ℕ) :
    Tendsto (fun n : ℕ => bulkContrast T (weight d (n+1))) atTop (𝓝 0) := by
  simpa only [bulkContrast_zero,Function.comp_def] using
    (bulkContrast_derivative T).continuousAt.tendsto.comp (weight_tendsto_zero d)

theorem bulkContrast_scaled_tendsto (T : ℝ) (d : ℕ) [NeZero d] :
    Tendsto (fun n : ℕ => bulkContrast T (weight d (n+1))/weight d (n+1))
      atTop (𝓝 (T-1)) := by
  have hh := (bulkContrast_derivative T).tendsto_slope_zero_right.comp (weight_tendsto_right d)
  simpa only [Function.comp_def,zero_add,bulkContrast_zero,sub_zero,
    smul_eq_mul,div_eq_mul_inv,mul_comm] using hh

def scalarMean (T μ w : ℝ) : ℝ := w*μ+(1-w)*bulkContrast T w

def scalarVariance (T μ ν w : ℝ) : ℝ :=
  w*ν+(1-w)*(bulkContrast T w)^2-(scalarMean T μ w)^2

theorem scalarMean_scaled_eq (T μ w : ℝ) (hw : w ≠ 0) :
    scalarMean T μ w/w = μ+(1-w)*(bulkContrast T w/w) := by
  unfold scalarMean
  field_simp

theorem scalarVariance_scaled_eq (T μ ν w : ℝ) (hw : w ≠ 0) :
    scalarVariance T μ ν w/w =
      ν+(1-w)*bulkContrast T w*(bulkContrast T w/w)-w*(scalarMean T μ w/w)^2 := by
  unfold scalarVariance
  field_simp

theorem scalarMean_scaled_tendsto (T μ : ℝ) (d : ℕ) [NeZero d] :
    Tendsto (fun n : ℕ => scalarMean T μ (weight d (n+1))/weight d (n+1))
      atTop (𝓝 (μ+T-1)) := by
  have hh := (tendsto_const_nhds (x := μ)).add
    (((tendsto_const_nhds (x := (1:ℝ))).sub (weight_tendsto_zero d)).mul
      (bulkContrast_scaled_tendsto T d))
  simp only [sub_zero,one_mul] at hh
  convert hh using 1
  · funext n
    exact scalarMean_scaled_eq T μ _ (weight_positive d (n+1)).ne'
  · congr 1
    ring

theorem scalarVariance_scaled_tendsto (T μ ν : ℝ) (d : ℕ) [NeZero d] :
    Tendsto (fun n : ℕ => scalarVariance T μ ν (weight d (n+1))/weight d (n+1))
      atTop (𝓝 ν) := by
  have hh := ((tendsto_const_nhds (x := ν)).add
    ((((tendsto_const_nhds (x := (1:ℝ))).sub (weight_tendsto_zero d)).mul
      (bulkContrast_tendsto_zero T d)).mul (bulkContrast_scaled_tendsto T d))).sub
        ((weight_tendsto_zero d).mul ((scalarMean_scaled_tendsto T μ d).pow 2))
  simp only [sub_zero,mul_zero,zero_mul,add_zero] at hh
  convert hh using 1
  funext n
  exact scalarVariance_scaled_eq T μ ν _ (weight_positive d (n+1)).ne'

theorem scalarRatio_tendsto (T μ ν : ℝ) (d : ℕ) [NeZero d]
    (hden : μ+T-1 ≠ 0) :
    Tendsto (fun n : ℕ => scalarVariance T μ ν (weight d (n+1))/
      scalarMean T μ (weight d (n+1))) atTop (𝓝 (ν/(μ+T-1))) := by
  have hh := (scalarVariance_scaled_tendsto T μ ν d).div
    (scalarMean_scaled_tendsto T μ d) hden
  convert hh using 1
  funext n
  change scalarVariance T μ ν (weight d (n+1))/scalarMean T μ (weight d (n+1)) =
    (scalarVariance T μ ν (weight d (n+1))/weight d (n+1))/
      (scalarMean T μ (weight d (n+1))/weight d (n+1))
  rw [div_div_div_cancel_right₀ (weight_positive d (n+1)).ne']

def dilutedFirst {d : ℕ} (ω : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :=
  firstState ω (weight d (n+1)) (n+1)

def dilutedSecond {d : ℕ} (ω L : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :=
  secondState ω L (weight d (n+1)) (n+1)

theorem eventual_weight_admissible (T : ℝ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, weight d (n+1)*T < 1 := by
  have hh : Tendsto (fun n : ℕ => weight d (n+1)*T) atTop (𝓝 0) := by
    simpa using (weight_tendsto_zero d).mul_const T
  exact hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))

/-- The scaled entropy of the actual varying-dimensional normalized
pairs converges to the strictly positive exceptional-block remainder. -/
theorem relativeEntropy_scaled_tendsto {d : ℕ} [NeZero d]
    {ω L : Matrix (Fin d) (Fin d) ℂ} (hω : ω.PosDef) (ht : ω.trace=1)
    (hL : L.IsHermitian) :
    Tendsto (fun n : ℕ => Quantum.relativeEntropy (dilutedFirst ω n) (dilutedSecond ω L n)/
      weight d (n+1)) atTop (𝓝 (FrontierBlocks.denominator ω L)) := by
  have he : FrontierBlocks.denominator ω L = (ω*L).trace.re+tiltedTrace ω L-1 := by
    simp only [FrontierBlocks.denominator_normalized L ht,tiltedTrace,tilted]
  rw [he]
  apply (scalarMean_scaled_tendsto (tiltedTrace ω L) (ω*L).trace.re d).congr'
  filter_upwards [eventual_weight_admissible (tiltedTrace ω L) d] with n hn
  simp only [dilutedFirst,dilutedSecond,
    relativeEntropy_formula hω hL (weight_positive d (n+1)) (weight_lt_one d (n+1)) hn,
    scalarMean]

/-- The actual ordinary variance-to-entropy ratio approaches the
exceptional quotient. Its state dimensions grow with the auxiliary bulk. -/
theorem relativeRatio_tendsto {d : ℕ} [NeZero d]
    {ω L : Matrix (Fin d) (Fin d) ℂ} (hω : ω.PosDef) (ht : ω.trace=1)
    (hL : L.IsHermitian) (hne : L ≠ 0) :
    Tendsto (fun n : ℕ => Quantum.relativeVariance (dilutedFirst ω n) (dilutedSecond ω L n)/
      Quantum.relativeEntropy (dilutedFirst ω n) (dilutedSecond ω L n))
      atTop (𝓝 (FrontierBlocks.quotient ω L)) := by
  have he : FrontierBlocks.denominator ω L = (ω*L).trace.re+tiltedTrace ω L-1 := by
    simp only [FrontierBlocks.denominator_normalized L ht,tiltedTrace,tilted]
  have hp := FrontierBlocks.denominator_positive hω hL hne
  rw [he] at hp
  unfold FrontierBlocks.quotient
  rw [he]
  apply (scalarRatio_tendsto (tiltedTrace ω L) (ω*L).trace.re
    (FrontierBlocks.numerator ω L) d hp.ne').congr'
  filter_upwards [eventual_weight_admissible (tiltedTrace ω L) d] with n hn
  simp only [dilutedFirst,dilutedSecond,
    relativeEntropy_formula hω hL (weight_positive d (n+1)) (weight_lt_one d (n+1)) hn,
    relativeVariance_formula hω hL (weight_positive d (n+1)) (weight_lt_one d (n+1)) hn,
    scalarMean,scalarVariance]

theorem eventual_relativeEntropy_positive {d : ℕ} [NeZero d]
    {ω L : Matrix (Fin d) (Fin d) ℂ} (hω : ω.PosDef) (ht : ω.trace=1)
    (hL : L.IsHermitian) (hne : L ≠ 0) :
    ∀ᶠ n : ℕ in atTop, 0 < Quantum.relativeEntropy (dilutedFirst ω n) (dilutedSecond ω L n) := by
  have hh := (relativeEntropy_scaled_tendsto hω ht hL).eventually
    (Ioi_mem_nhds (FrontierBlocks.denominator_positive hω hL hne))
  filter_upwards [hh] with n hn
  have hm := mul_pos hn (weight_positive d (n+1))
  simpa only [div_mul_cancel₀ _ (weight_positive d (n+1)).ne'] using hm

/-- End-to-end resource-preserving dilution for an exceptional contrast
interval having zero strictly inside it. All matrices, logarithms,
normalizations and the positive entropy are part of the conclusion. -/
theorem eventual_admissible {d : ℕ} [NeZero d]
    {ω L : Matrix (Fin d) (Fin d) ℂ} (hω : ω.PosDef) (ht : ω.trace=1)
    (hL : L.IsHermitian) (hne : L ≠ 0) (a B c Δ : ℝ)
    (hωlo : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) a ≤ CFC.log ω)
    (hωhi : CFC.log ω ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (a+B))
    (hLlo : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) c ≤ L)
    (hLhi : L ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (c+Δ))
    (hc : c < 0) (hΔ : 0 < c+Δ) :
    ∀ᶠ n : ℕ in atTop,
      PhysicalSharpness.AdmissiblePair (dilutedFirst ω n) (dilutedSecond ω L n) B Δ ∧
        0 < Quantum.relativeEntropy (dilutedFirst ω n) (dilutedSecond ω L n) := by
  have hb := (bulkContrast_tendsto_zero (tiltedTrace ω L) d).eventually (Ioo_mem_nhds hc hΔ)
  filter_upwards [eventual_weight_admissible (tiltedTrace ω L) d,
    eventual_relativeEntropy_positive hω ht hL hne,hb] with n hn hD hb
  have hw := weight_positive d (n+1)
  have hw1 := weight_lt_one d (n+1)
  refine ⟨⟨firstState_posDef hω hw hw1,secondState_posDef ω hL hw hn,
    firstState_trace ht _,secondState_trace ω hL _,
    firstState_background hω ht a B hωlo hωhi,?_⟩,hD⟩
  exact pair_contrast hω hL hw hw1 hn c Δ hLlo hLhi ⟨hb.1.le,hb.2.le⟩

end
end InformationUnification.FrontierDilution
