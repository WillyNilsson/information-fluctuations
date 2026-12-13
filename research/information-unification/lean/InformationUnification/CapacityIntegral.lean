import InformationUnification.CapacityOrders
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Fractional capacity moments through real Stieltjes transforms

This module proves analytic ingredients for the supporting-line comparison.
The measure covariance theorem below is obtained by integrating the exact
ordered-triple inequality; no concavity assumption is used.
-/

namespace InformationUnification.CapacityIntegral

open MeasureTheory Set Filter Real
open scoped Topology
open InformationUnification.CapacityOrders

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private def tensor3 {I : Type*} (f g h : I → ℝ) (z : (I × I) × I) : ℝ :=
  f z.1.1 * g z.1.2 * h z.2

@[fun_prop] private lemma integrable_tensor3 {I : Type*} [MeasurableSpace I]
    {μ : Measure I} {f g h : I → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    Integrable (tensor3 f g h) ((μ.prod μ).prod μ) :=
  (hf.mul_prod hg).mul_prod hh

private lemma integral_tensor3 {I : Type*} [MeasurableSpace I]
    {μ : Measure I} [SFinite μ] (f g h : I → ℝ) :
    (∫ z, tensor3 f g h z ∂((μ.prod μ).prod μ)) =
      (∫ i, f i ∂μ) * (∫ i, g i ∂μ) * (∫ i, h i ∂μ) := by
  unfold tensor3
  rw [integral_prod_mul (fun w : I × I => f w.1 * g w.2) h,
    integral_prod_mul f g]

/-- The covariance comparison for an arbitrary positive, integrable weight.
Only the seven moments displayed in the conclusion need to be integrable. -/
theorem weighted_covariance_product_le {I : Type*} [MeasurableSpace I]
    (μ : Measure I) [SFinite μ] (p a b c : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, 0 ≤ b i)
    (ha : ∀ i j, b i ≤ b j → a j ≤ a i)
    (hc : ∀ i j, b i ≤ b j → c i ≤ c j)
    (h0 : Integrable p μ) (hA : Integrable (fun i => p i*a i) μ)
    (hB : Integrable (fun i => p i*b i) μ)
    (hC : Integrable (fun i => p i*c i) μ)
    (hAB : Integrable (fun i => p i*a i*b i) μ)
    (hBC : Integrable (fun i => p i*b i*c i) μ)
    (hABC : Integrable (fun i => p i*a i*b i*c i) μ) :
    (∫ i, p i ∂μ)^2 * (∫ i, p i*a i*b i*c i ∂μ) -
      (∫ i, p i ∂μ)*(∫ i, p i*a i ∂μ)*(∫ i, p i*b i*c i ∂μ) -
      (∫ i, p i ∂μ)*(∫ i, p i*a i*b i ∂μ)*(∫ i, p i*c i ∂μ) +
      (∫ i, p i*a i ∂μ)*(∫ i, p i*b i ∂μ)*(∫ i, p i*c i ∂μ) ≤ 0 := by
  let A := fun i => p i*a i
  let B := fun i => p i*b i
  let C := fun i => p i*c i
  let AB := fun i => p i*a i*b i
  let BC := fun i => p i*b i*c i
  let ABC := fun i => p i*a i*b i*c i
  have hpoint : (∫ z : (I × I) × I,
      p z.1.1*p z.1.2*p z.2*tripleS a b c z.1.1 z.1.2 z.2
        ∂((μ.prod μ).prod μ)) ≤ 0 := by
    apply integral_nonpos
    intro z
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (hp _) (hp _)) (hp _))
      (triple_nonpos a b c hb ha hc _ _ _)
  have he : (fun z : (I × I) × I =>
      p z.1.1*p z.1.2*p z.2*tripleS a b c z.1.1 z.1.2 z.2) =
    (fun z => tensor3 ABC p p z -
      tensor3 A BC p z -
      tensor3 AB C p z +
      tensor3 A B C z +
      tensor3 ABC p p z -
      tensor3 A p BC z -
      tensor3 AB p C z +
      tensor3 A C B z +
      tensor3 p ABC p z -
      tensor3 BC A p z -
      tensor3 C AB p z +
      tensor3 B A C z +
      tensor3 p ABC p z -
      tensor3 p A BC z -
      tensor3 p AB C z +
      tensor3 C A B z +
      tensor3 p p ABC z -
      tensor3 BC p A z -
      tensor3 C p AB z +
      tensor3 B C A z +
      tensor3 p p ABC z -
      tensor3 p BC A z -
      tensor3 p C AB z +
      tensor3 C B A z) := by
    funext z
    simp only [tensor3, tripleS, tripleG, A, B, C, AB, BC, ABC]
    ring
  rw [he] at hpoint
  have hAi : Integrable A μ := hA
  have hBi : Integrable B μ := hB
  have hCi : Integrable C μ := hC
  have hABi : Integrable AB μ := hAB
  have hBCi : Integrable BC μ := hBC
  have hABCi : Integrable ABC μ := hABC
  simp (disch := fun_prop) only [integral_add, integral_sub, integral_tensor3] at hpoint
  dsimp [A, B, C, AB, BC, ABC] at hpoint
  nlinarith only [hpoint]

private def tensor2 {I : Type*} (f g : I → ℝ) (z : I × I) : ℝ :=
  f z.1 * g z.2

@[fun_prop] private lemma integrable_tensor2 {I : Type*} [MeasurableSpace I]
    {μ : Measure I} {f g : I → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (tensor2 f g) (μ.prod μ) := hf.mul_prod hg

private lemma integral_tensor2 {I : Type*} [MeasurableSpace I]
    {μ : Measure I} [SFinite μ] (f g : I → ℝ) :
    (∫ z, tensor2 f g z ∂μ.prod μ) = (∫ i, f i ∂μ)*(∫ i, g i ∂μ) :=
  integral_prod_mul f g

/-- The first covariance has the opposite sign when the two factors are
oppositely ordered. -/
theorem weighted_covariance_nonpos {I : Type*} [MeasurableSpace I]
    (μ : Measure I) [SFinite μ] (p a b : I → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i j, b i ≤ b j → a j ≤ a i)
    (h0 : Integrable p μ) (hA : Integrable (fun i => p i*a i) μ)
    (hB : Integrable (fun i => p i*b i) μ)
    (hAB : Integrable (fun i => p i*a i*b i) μ) :
    (∫ i, p i ∂μ)*(∫ i, p i*a i*b i ∂μ) ≤
      (∫ i, p i*a i ∂μ)*(∫ i, p i*b i ∂μ) := by
  have hn : (∫ z : I × I,
      p z.1*p z.2*((a z.1-a z.2)*(b z.1-b z.2)) ∂μ.prod μ) ≤ 0 := by
    apply integral_nonpos
    intro z
    apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp _) (hp _))
    rcases le_total (b z.1) (b z.2) with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (ha _ _ h)) (sub_nonpos.mpr h)
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (ha _ _ h)) (sub_nonneg.mpr h)
  have he : (fun z : I × I => p z.1*p z.2*((a z.1-a z.2)*(b z.1-b z.2))) =
      (fun z => tensor2 (fun i => p i*a i*b i) p z -
        tensor2 (fun i => p i*a i) (fun i => p i*b i) z -
        tensor2 (fun i => p i*b i) (fun i => p i*a i) z +
        tensor2 p (fun i => p i*a i*b i) z) := by
    funext z
    simp only [tensor2]
    ring
  rw [he] at hn
  simp (disch := fun_prop) only [integral_add, integral_sub] at hn
  simp only [integral_tensor2] at hn
  nlinarith only [hn]

/-- Positive normalization in the real-power Stieltjes representation. -/
def powerConstant (t : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ t s 1

def powerKernel (t s : ℝ) : ℝ := s^t/(1+s)^2

def stieltjesKernel (t r s : ℝ) : ℝ := s^t*s/((1+s)^2*(r+s))

def stieltjesTransform (t r : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), stieltjesKernel t r s

theorem powerConstant_pos {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < powerConstant t :=
  Real.integral_rpowIntegrand₀₁_one_pos ht

private lemma powerKernel_factor {t s : ℝ} (ht : t ∈ Ioo 0 1) (hs : 0 < s) :
    powerKernel t s = Real.rpowIntegrand₀₁ t s 1 * (s/(1+s)) := by
  rw [Real.rpowIntegrand₀₁_eq_pow_div ht hs.le (by norm_num),
    Real.rpow_sub_one hs.ne' t]
  unfold powerKernel
  field_simp
  ring

private lemma stieltjesKernel_factor (t r s : ℝ) :
    stieltjesKernel t r s = powerKernel t s * (s/(r+s)) := by
  unfold stieltjesKernel powerKernel
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem integrable_powerKernel {t : ℝ} (ht : t ∈ Ioo 0 1) :
    IntegrableOn (powerKernel t) (Ioi 0) := by
  apply (Real.integrableOn_rpowIntegrand₀₁_Ioi ht (by norm_num : (0 : ℝ) ≤ 1)).mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    unfold powerKernel
    fun_prop (disch := intro s hs; simp only [mem_Ioi] at hs; positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    rw [powerKernel_factor ht hs, Real.norm_of_nonneg (by
      exact mul_nonneg (Real.rpowIntegrand₀₁_nonneg ht.1 hs.le (by norm_num))
        (by positivity))]
    exact mul_le_of_le_one_right
      (Real.rpowIntegrand₀₁_nonneg ht.1 hs.le (by norm_num))
      ((div_le_one (by positivity : 0 < 1+s)).mpr (by linarith))

theorem integrable_stieltjesKernel {t r : ℝ}
    (ht : t ∈ Ioo 0 1) (hr : 0 < r) :
    IntegrableOn (stieltjesKernel t r) (Ioi 0) := by
  apply (integrable_powerKernel ht).mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    unfold stieltjesKernel
    fun_prop (disch := intro s hs; simp only [mem_Ioi] at hs; positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    rw [stieltjesKernel_factor t r s, Real.norm_of_nonneg (by
      unfold powerKernel; positivity)]
    exact mul_le_of_le_one_right (by unfold powerKernel; positivity)
      ((div_le_one (by positivity : 0 < r+s)).mpr (by linarith))

private lemma tendsto_shift_inv (r : ℝ) :
    Tendsto (fun s : ℝ => (r+s)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop r tendsto_id)

private lemma tendsto_power_quotient {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Tendsto (fun s : ℝ => s^t/(1+s)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun s : ℝ => s^(t-1)) atTop (𝓝 0) := by
    have he : t-1 = -(1-t) := by ring
    simpa only [he] using tendsto_rpow_neg_atTop (sub_pos.mpr ht.2)
  have hother : Tendsto (fun s : ℝ => 1-(1+s)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_shift_inv 1)
  have hh := hpow.mul hother
  simp only [zero_mul] at hh
  apply hh.congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
  have hs' : 0 < s := hs
  rw [Real.rpow_sub_one hs'.ne' t]
  field_simp [hs'.ne', (show 1+s ≠ 0 by linarith)]
  ring

/-- The companion beta integral is obtained by integrating the derivative
of s^t/(1+s); the normalization constant is not evaluated through complex analysis. -/
theorem integral_powerKernel {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (∫ s in Ioi (0 : ℝ), powerKernel t s) = t*powerConstant t := by
  let F : ℝ → ℝ := fun s => s^t/(1+s)
  have hd (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      HasDerivAt F (t*Real.rpowIntegrand₀₁ t s 1-powerKernel t s) s := by
    have hs' : 0 < s := hs
    have hh := (Real.hasDerivAt_rpow_const (Or.inl hs'.ne') (p := t)).div
      ((hasDerivAt_id s).const_add 1) (by linarith : 1+s ≠ 0)
    have he : t*Real.rpowIntegrand₀₁ t s 1-powerKernel t s =
        (t*s^(t-1)*(1+s)-s^t)/(1+s)^2 := by
      rw [Real.rpowIntegrand₀₁_eq_pow_div ht hs'.le (by norm_num)]
      unfold powerKernel
      field_simp [(show s+1 ≠ 0 by linarith), (show 1+s ≠ 0 by linarith)]
      ring
    rw [he]
    convert! hh using 1; simp only [id_eq, mul_one]
  have hc : ContinuousWithinAt F (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    apply (Real.continuous_rpow_const ht.1.le).continuousAt.div
      ((continuousAt_const).add continuousAt_id)
    norm_num
  have hi : IntegrableOn
      (fun s => t*Real.rpowIntegrand₀₁ t s 1-powerKernel t s) (Ioi 0) :=
    ((Real.integrableOn_rpowIntegrand₀₁_Ioi ht (by norm_num : (0 : ℝ) ≤ 1)).const_mul t).sub
      (integrable_powerKernel ht)
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi (tendsto_power_quotient ht)
  rw [integral_sub
    ((Real.integrableOn_rpowIntegrand₀₁_Ioi ht (by norm_num : (0 : ℝ) ≤ 1)).const_mul t)
    (integrable_powerKernel ht), integral_const_mul] at hh
  simp only [F, Real.zero_rpow ht.1.ne', zero_div, sub_zero] at hh
  unfold powerConstant
  linarith

/-- Exact Stieltjes representation of the power remainder, with a strictly
positive normalization constant. -/
theorem power_remainder_representation {t r : ℝ}
    (ht : t ∈ Ioo 0 1) (hr : 0 < r) :
    (r-1)^2*stieltjesTransform t r =
      powerConstant t * (r^(1+t)-(1+t)*r+t) := by
  have he : (∫ s in Ioi (0 : ℝ), (r-1)^2*stieltjesKernel t r s) =
      ∫ s in Ioi (0 : ℝ),
        r*(Real.rpowIntegrand₀₁ t s r-Real.rpowIntegrand₀₁ t s 1) -
          (r-1)*powerKernel t s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs' : 0 < s := hs
    dsimp only
    rw [Real.rpowIntegrand₀₁_eq_pow_div ht hs'.le hr.le,
      Real.rpowIntegrand₀₁_eq_pow_div ht hs'.le (by norm_num),
      Real.rpow_sub_one hs'.ne' t]
    unfold stieltjesKernel powerKernel
    field_simp [hs'.ne', (show 1+s ≠ 0 by linarith),
      (show s+1 ≠ 0 by linarith), (show r+s ≠ 0 by linarith),
      (show s+r ≠ 0 by linarith)]
    ring
  have hJr := Real.integrableOn_rpowIntegrand₀₁_Ioi ht hr.le
  have hJ1 := Real.integrableOn_rpowIntegrand₀₁_Ioi ht (by norm_num : (0 : ℝ) ≤ 1)
  erw [integral_const_mul, integral_sub ((hJr.sub hJ1).const_mul r)
    ((integrable_powerKernel ht).const_mul (r-1)), integral_const_mul,
    integral_sub hJr hJ1, integral_const_mul, integral_powerKernel ht,
    Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const ht hr.le] at he
  have hpow : r^(1+t) = r*r^t := by rw [Real.rpow_add hr, Real.rpow_one]
  change (r-1)^2*stieltjesTransform t r =
    r*(r^t*powerConstant t-powerConstant t)-(r-1)*(t*powerConstant t) at he
  rw [he, hpow]
  ring

private lemma zero_powerKernel_derivative (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (fun x : ℝ => -1/(1+x)) (powerKernel 0 s) s := by
  have hh := (hasDerivAt_const s (-1 : ℝ)).div ((hasDerivAt_id s).const_add 1)
    (by linarith : 1+s ≠ 0)
  convert! hh using 1; simp [powerKernel]

private lemma integrable_powerKernel_zero : IntegrableOn (powerKernel 0) (Ioi 0) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (fun s hs => zero_powerKernel_derivative s hs)
  · intro s hs
    unfold powerKernel
    positivity
  · simpa only [div_eq_mul_inv, mul_zero] using (tendsto_shift_inv 1).const_mul (-1)

theorem integrable_stieltjesKernel_zero {r : ℝ} (hr : 0 < r) :
    IntegrableOn (stieltjesKernel 0 r) (Ioi 0) := by
  apply integrable_powerKernel_zero.mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    unfold stieltjesKernel
    simp only [Real.rpow_zero, one_mul]
    fun_prop (disch := intro s hs; simp only [mem_Ioi] at hs; positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    rw [stieltjesKernel_factor 0 r s, Real.norm_of_nonneg (by
      unfold powerKernel; positivity)]
    exact mul_le_of_le_one_right (by unfold powerKernel; positivity)
      ((div_le_one (by positivity : 0 < r+s)).mpr (by linarith))

private def logPrimitive (r s : ℝ) : ℝ :=
  r*(log (1+s)-log (r+s))+(r-1)/(1+s)

private lemma logPrimitive_derivative {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    HasDerivAt (logPrimitive r) ((r-1)^2*stieltjesKernel 0 r s) s := by
  have h1 : 1+s ≠ 0 := by linarith
  have h2 : r+s ≠ 0 := by linarith
  have hh := ((((hasDerivAt_id s).const_add 1).log h1).sub
    (((hasDerivAt_id s).const_add r).log h2)).const_mul r |>.add
      ((hasDerivAt_const s (r-1)).div ((hasDerivAt_id s).const_add 1) h1)
  convert! hh using 1
  simp only [id_eq, zero_mul, mul_one, zero_sub, stieltjesKernel, Real.rpow_zero, one_mul]
  field_simp [h1, h2]
  ring

private lemma tendsto_logPrimitive {r : ℝ} (hr : 0 < r) :
    Tendsto (logPrimitive r) atTop (𝓝 0) := by
  have hratio : Tendsto (fun s : ℝ => (1+s)/(r+s)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_shift_inv r).const_mul (1-r))
    simp only [mul_zero, add_zero] at hh
    apply hh.congr'
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
    have hs' : 0 < s := hs
    field_simp [show r+s ≠ 0 by linarith]
    ring
  have hlog : Tendsto (fun s : ℝ => log (1+s)-log (r+s)) atTop (𝓝 0) := by
    have hh := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    simp only [Real.log_one] at hh
    apply hh.congr'
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
    have hs' : 0 < s := hs
    exact Real.log_div (by linarith : 1+s ≠ 0) (by linarith : r+s ≠ 0)
  convert! (hlog.const_mul r).add ((tendsto_shift_inv 1).const_mul (r-1)) using 1
  simp

/-- Exact Stieltjes representation of the entropy remainder. -/
theorem entropy_remainder_representation {r : ℝ} (hr : 0 < r) :
    (r-1)^2*stieltjesTransform 0 r = r*log r-r+1 := by
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s hs => logPrimitive_derivative hr hs)
    ((integrable_stieltjesKernel_zero hr).const_mul ((r-1)^2))
    (tendsto_logPrimitive hr)
  rw [integral_const_mul] at hh
  simp only [logPrimitive, add_zero, Real.log_one, zero_sub, div_one] at hh
  change (r-1)^2*stieltjesTransform 0 r = _ at hh
  linarith

/-- Multiplication by a positive resolvent preserves integrability on the
positive half-line. -/
theorem integrable_mul_resolvent {f : ℝ → ℝ} {r : ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hr : 0 < r) :
    IntegrableOn (fun s => f s*(r+s)⁻¹) (Ioi 0) := by
  apply (hf.norm.mul_const r⁻¹).mono'
  · exact hf.aestronglyMeasurable.mul
      ((measurable_inv.comp (measurable_const.add measurable_id)).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (r+s)⁻¹)]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hr (by linarith)) (norm_nonneg _)

/-- The integrated ordered-triple identity gives a supporting affine
comparison for any pair of positive resolvents. -/
theorem weighted_resolvent_tangent {I : Type*} [MeasurableSpace I]
    (μ : Measure I) [SFinite μ] (p a b c : I → ℝ) (u : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, 0 ≤ b i)
    (ha : ∀ i j, b i ≤ b j → a j ≤ a i)
    (hc : ∀ i j, b i ≤ b j → c i ≤ c j)
    (hbc : ∀ i, b i-c i = u*b i*c i)
    (h0 : Integrable p μ) (hA : Integrable (fun i => p i*a i) μ)
    (hB : Integrable (fun i => p i*b i) μ)
    (hC : Integrable (fun i => p i*c i) μ)
    (hAB : Integrable (fun i => p i*a i*b i) μ)
    (hAC : Integrable (fun i => p i*a i*c i) μ)
    (hBC : Integrable (fun i => p i*b i*c i) μ)
    (hABC : Integrable (fun i => p i*a i*b i*c i) μ) :
    ((∫ i, p i*a i ∂μ)-u*(∫ i, p i*a i*c i ∂μ))*(∫ i, p i ∂μ)^2 ≤
      ((∫ i, p i*a i ∂μ)*(∫ i, p i ∂μ) + u*
        ((∫ i, p i*a i ∂μ)*(∫ i, p i*b i ∂μ) -
          (∫ i, p i ∂μ)*(∫ i, p i*a i*b i ∂μ))) *
        ((∫ i, p i ∂μ)-u*(∫ i, p i*c i ∂μ)) := by
  have hrelB : (∫ i, p i*b i ∂μ)-(∫ i, p i*c i ∂μ) =
      u*(∫ i, p i*b i*c i ∂μ) := by
    rw [← integral_sub hB hC, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all μ (fun i => by nlinarith only [congrArg (fun x => p i*x) (hbc i)])
  have hrelAB : (∫ i, p i*a i*b i ∂μ)-(∫ i, p i*a i*c i ∂μ) =
      u*(∫ i, p i*a i*b i*c i ∂μ) := by
    rw [← integral_sub hAB hAC, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all μ (fun i => by nlinarith only [congrArg (fun x => p i*a i*x) (hbc i)])
  have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u)
    (weighted_covariance_product_le μ p a b c hp hb ha hc h0 hA hB hC hAB hBC hABC)
  let M := ∫ i, p i ∂μ
  let A := ∫ i, p i*a i ∂μ
  let B := ∫ i, p i*b i ∂μ
  let C := ∫ i, p i*c i ∂μ
  let E := ∫ i, p i*a i*b i ∂μ
  let F := ∫ i, p i*a i*c i ∂μ
  let H := ∫ i, p i*b i*c i ∂μ
  let J := ∫ i, p i*a i*b i*c i ∂μ
  change B-C = u*H at hrelB
  change E-F = u*J at hrelAB
  change u^2*(M^2*J-M*A*H-M*E*C+A*B*C) ≤ 0 at hn
  change (A-u*F)*M^2 ≤ (A*M+u*(A*B-M*E))*(M-u*C)
  have hid : (A-u*F)*M^2-(A*M+u*(A*B-M*E))*(M-u*C) =
      u^2*(M^2*J-M*A*H-M*E*C+A*B*C) := by
    linear_combination u*M^2*hrelAB - u*A*M*hrelB
  linarith

private abbrev Positive := Ioi (0 : ℝ)
private def positiveMeasure : Measure Positive := volume.comap Subtype.val

private instance : SigmaFinite positiveMeasure := by
  apply SigmaFinite.of_map positiveMeasure measurable_subtype_coe.aemeasurable
  change SigmaFinite ((volume.comap Subtype.val).map (Subtype.val : Positive → ℝ))
  rw [map_comap_subtype_coe measurableSet_Ioi]
  infer_instance

private lemma integrable_positive {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Integrable (fun s : Positive => f s) positiveMeasure :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hf

private lemma integral_positive (f : ℝ → ℝ) :
    (∫ s : Positive, f s ∂positiveMeasure) = ∫ s in Ioi (0 : ℝ), f s :=
  integral_subtype_comap measurableSet_Ioi f

private lemma kernel_mul_rpow (t d s : ℝ) :
    stieltjesKernel 0 d s * s^t = stieltjesKernel t d s := by
  unfold stieltjesKernel
  simp only [Real.rpow_zero, one_mul]
  ring

private def resolventMoment (t d r : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), stieltjesKernel t d s*(r+s)⁻¹

private lemma shifted_stieltjes (t d r : ℝ) (hd : 0 < d) (hr : 0 < r)
    (hi : IntegrableOn (stieltjesKernel t d) (Ioi 0)) :
    stieltjesTransform t d-(r-d)*resolventMoment t d r = stieltjesTransform t r := by
  unfold stieltjesTransform resolventMoment
  erw [← integral_const_mul,
    ← integral_sub hi ((integrable_mul_resolvent hi hr).const_mul (r-d))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs' : 0 < s := hs
  dsimp only
  unfold stieltjesKernel
  field_simp [(show 1+s ≠ 0 by linarith), (show r+s ≠ 0 by linarith),
    (show d+s ≠ 0 by linarith)]
  ring

private def tangentNumerator (t d : ℝ) : ℝ :=
  stieltjesTransform t d*resolventMoment 0 d d -
    stieltjesTransform 0 d*resolventMoment t d d

/-- The actual Stieltjes kernels have a nonnegative supporting slope and
satisfy its affine comparison at every positive argument. -/
theorem stieltjes_tangent {t d : ℝ} (ht : t ∈ Ioo 0 1) (hd : 0 < d) :
    0 ≤ tangentNumerator t d ∧ ∀ r : ℝ, 0 < r →
      stieltjesTransform t r*(stieltjesTransform 0 d)^2 ≤
        (stieltjesTransform t d*stieltjesTransform 0 d +
          (r-d)*tangentNumerator t d)*stieltjesTransform 0 r := by
  let p : Positive → ℝ := fun s => stieltjesKernel 0 d s
  let a : Positive → ℝ := fun s => (s : ℝ)^t
  let b : Positive → ℝ := fun s => (d+(s : ℝ))⁻¹
  have hp (s : Positive) : 0 ≤ p s := by
    have hs : 0 < (s : ℝ) := s.property
    dsimp [p, stieltjesKernel]
    positivity
  have hb (s : Positive) : 0 ≤ b s := by
    have hs : 0 < (s : ℝ) := s.property
    dsimp [b]
    positivity
  have horder (i j : Positive) (h : b i ≤ b j) : (j : ℝ) ≤ i := by
    have hi : 0 < (i : ℝ) := i.property
    have hj : 0 < (j : ℝ) := j.property
    have hh := (inv_le_inv₀ (by positivity : 0 < d+(i : ℝ))
      (by positivity : 0 < d+(j : ℝ))).mp h
    linarith
  have ha (i j : Positive) (h : b i ≤ b j) : a j ≤ a i :=
    Real.rpow_le_rpow j.property.le (horder i j h) ht.1.le
  have h0 : Integrable p positiveMeasure := integrable_positive (integrable_stieltjesKernel_zero hd)
  have hA : Integrable (fun s => p s*a s) positiveMeasure := by
    simpa only [p, a, kernel_mul_rpow] using integrable_positive (integrable_stieltjesKernel ht hd)
  have hB : Integrable (fun s => p s*b s) positiveMeasure :=
    integrable_positive (integrable_mul_resolvent (integrable_stieltjesKernel_zero hd) hd)
  have hAB : Integrable (fun s => p s*a s*b s) positiveMeasure := by
    simpa only [p, a, b, kernel_mul_rpow] using
      integrable_positive (integrable_mul_resolvent (integrable_stieltjesKernel ht hd) hd)
  have e0 : (∫ s, p s ∂positiveMeasure) = stieltjesTransform 0 d :=
    integral_positive (stieltjesKernel 0 d)
  have eA : (∫ s, p s*a s ∂positiveMeasure) = stieltjesTransform t d := by
    simp only [p, a, kernel_mul_rpow]
    exact integral_positive (stieltjesKernel t d)
  have eB : (∫ s, p s*b s ∂positiveMeasure) = resolventMoment 0 d d :=
    integral_positive (fun s => stieltjesKernel 0 d s*(d+s)⁻¹)
  have eAB : (∫ s, p s*a s*b s ∂positiveMeasure) = resolventMoment t d d := by
    simp only [p, a, b, kernel_mul_rpow]
    exact integral_positive (fun s => stieltjesKernel t d s*(d+s)⁻¹)
  constructor
  · have hh := weighted_covariance_nonpos positiveMeasure p a b hp ha h0 hA hB hAB
    rw [e0, eA, eB, eAB] at hh
    exact sub_nonneg.mpr hh
  · intro r hr
    let c : Positive → ℝ := fun s => (r+(s : ℝ))⁻¹
    have hc (i j : Positive) (h : b i ≤ b j) : c i ≤ c j := by
      have hj : 0 < (j : ℝ) := j.property
      exact inv_anti₀ (by positivity : 0 < r+(j : ℝ)) (by linarith [horder i j h])
    have hbc (s : Positive) : b s-c s = (r-d)*b s*c s := by
      have hs : 0 < (s : ℝ) := s.property
      dsimp [b, c]
      field_simp [(show d+(s : ℝ) ≠ 0 by linarith), (show r+(s : ℝ) ≠ 0 by linarith)]
      ring
    have hC : Integrable (fun s => p s*c s) positiveMeasure :=
      integrable_positive (integrable_mul_resolvent (integrable_stieltjesKernel_zero hd) hr)
    have hAC : Integrable (fun s => p s*a s*c s) positiveMeasure := by
      simpa only [p, a, c, kernel_mul_rpow] using
        integrable_positive (integrable_mul_resolvent (integrable_stieltjesKernel ht hd) hr)
    have hBC : Integrable (fun s => p s*b s*c s) positiveMeasure :=
      integrable_positive (integrable_mul_resolvent
        (integrable_mul_resolvent (integrable_stieltjesKernel_zero hd) hd) hr)
    have hABC : Integrable (fun s => p s*a s*b s*c s) positiveMeasure := by
      simpa only [p, a, b, c, kernel_mul_rpow] using
        integrable_positive (integrable_mul_resolvent
          (integrable_mul_resolvent (integrable_stieltjesKernel ht hd) hd) hr)
    have eC : (∫ s, p s*c s ∂positiveMeasure) = resolventMoment 0 d r :=
      integral_positive (fun s => stieltjesKernel 0 d s*(r+s)⁻¹)
    have eAC : (∫ s, p s*a s*c s ∂positiveMeasure) = resolventMoment t d r := by
      simp only [p, a, c, kernel_mul_rpow]
      exact integral_positive (fun s => stieltjesKernel t d s*(r+s)⁻¹)
    have hh := weighted_resolvent_tangent positiveMeasure p a b c (r-d)
      hp hb ha hc hbc h0 hA hB hC hAB hAC hBC hABC
    rw [e0, eA, eB, eAB, eC, eAC,
      shifted_stieltjes t d r hd hr (integrable_stieltjesKernel ht hd),
      shifted_stieltjes 0 d r hd hr (integrable_stieltjesKernel_zero hd)] at hh
    exact hh

/-- The power remainder has an actual affine majorant relative to the
entropy remainder, touching at the prescribed d>1 and with nonnegative
slope. This includes r=0 and uses no assumed concavity or representation. -/
theorem power_remainder_affine_majorant (t d : ℝ)
    (ht : t ∈ Ioo 0 1) (hd : 1 < d) :
    ∃ α β : ℝ, 0 ≤ β ∧
      α+β*d = (d^(1+t)-(1+t)*d+t)/(d*log d-d+1) ∧
      ∀ r : ℝ, 0 ≤ r → r^(1+t)-(1+t)*r+t ≤
        (α+β*r)*(r*log r-r+1) := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd
  let M := stieltjesTransform 0 d
  let A := stieltjesTransform t d
  let J := powerConstant t
  let T := tangentNumerator t d
  have hMrep : (d-1)^2*M = d*log d-d+1 := entropy_remainder_representation hd0
  have hArep : (d-1)^2*A = J*(d^(1+t)-(1+t)*d+t) :=
    power_remainder_representation ht hd0
  have hphi : 0 < d*log d-d+1 := by
    linarith [Real.self_sub_one_lt_mul_log hd0.le (ne_of_gt hd)]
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

end
end InformationUnification.CapacityIntegral
