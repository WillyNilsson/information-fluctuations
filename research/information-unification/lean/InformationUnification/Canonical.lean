import InformationUnification.PhysicalSharpness
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Canonical covariance and the exact coherence factor

The form below is the actual integral of matrix real powers. Its spectral
formula and comparison with ordinary covariance do not use BMV. The BMV
representation needed for the separate entropy/canonical-covariance bound
is deliberately not asserted here.
-/

namespace InformationUnification.Canonical
open Matrix Finset MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

def logMeanExp (x y : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, Real.exp ((1-t)*x+t*y)

private theorem integrand_continuous (x y : ℝ) :
    Continuous (fun t : ℝ => Real.exp ((1-t)*x+t*y)) := by fun_prop

theorem logMeanExp_self (x : ℝ) : logMeanExp x x = Real.exp x := by
  unfold logMeanExp
  have he : (fun t : ℝ => Real.exp ((1-t)*x+t*x)) = fun _ => Real.exp x := by
    funext t
    congr 1
    ring
  rw [he]
  simp

theorem logMeanExp_formula (x y : ℝ) (hne : y-x ≠ 0) :
    logMeanExp x y = (Real.exp y-Real.exp x)/(y-x) := by
  have hd (t : ℝ) : HasDerivAt
      (fun s : ℝ => Real.exp ((1-s)*x+s*y)/(y-x))
      (Real.exp ((1-t)*x+t*y)) t := by
    convert ((((hasDerivAt_const t 1).sub (hasDerivAt_id t)).mul_const x).add
      ((hasDerivAt_id t).mul_const y)).exp.div_const (y-x) using 1
    all_goals first | rfl | (dsimp; field_simp; ring)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) ((integrand_continuous x y).intervalIntegrable 0 1)
  unfold logMeanExp
  simpa [sub_div] using hh

theorem logMeanExp_comm (x y : ℝ) : logMeanExp x y = logMeanExp y x := by
  by_cases h : x = y
  · rw [h]
  have hxy : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hyx : x-y ≠ 0 := sub_ne_zero.mpr h
  rw [logMeanExp_formula x y hxy, logMeanExp_formula y x hyx]
  field_simp
  ring

theorem logMeanExp_le_arithmetic (x y : ℝ) :
    logMeanExp x y ≤ (Real.exp x+Real.exp y)/2 := by
  have hlin : Continuous (fun t : ℝ => (1-t)*Real.exp x+t*Real.exp y) := by fun_prop
  have hs := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    ((integrand_continuous x y).intervalIntegrable 0 1) (hlin.intervalIntegrable 0 1)
    (fun t ht => convexOn_exp.2 (mem_univ x) (mem_univ y)
      (sub_nonneg.mpr ht.2) ht.1 (by ring))
  have hval : (∫ t in (0:ℝ)..1, (1-t)*Real.exp x+t*Real.exp y) =
      (Real.exp x+Real.exp y)/2 := by
    have hd (t : ℝ) : HasDerivAt
        (fun s : ℝ => (s-s^2/2)*Real.exp x+s^2/2*Real.exp y)
        ((1-t)*Real.exp x+t*Real.exp y) t := by
      convert (((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)).mul_const
        (Real.exp x)).add ((((hasDerivAt_id t).pow 2).div_const 2).mul_const
        (Real.exp y)) using 1
      all_goals first | rfl | (dsimp; ring)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hlin.intervalIntegrable 0 1)
    convert hh using 1
    ring
  rwa [hval] at hs

def coherenceFactor (B : ℝ) : ℝ :=
  if B = 0 then 1 else 2*Qubit.polarization B/B

theorem coherenceFactor_zero : coherenceFactor 0 = 1 := by simp [coherenceFactor]

theorem coherenceFactor_of_ne_zero (B : ℝ) (hB : B ≠ 0) :
    coherenceFactor B = 2*Qubit.polarization B/B := by simp [coherenceFactor,hB]

private theorem ratio_derivative (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => 2*Qubit.polarization t/t)
      (2*(2*x*Real.exp x-(Real.exp x)^2+1)/(x^2*(1+Real.exp x)^2)) x := by
  unfold Qubit.polarization
  have he : 1+Real.exp x ≠ 0 := by positivity
  convert (((((Real.hasDerivAt_exp x).sub_const 1).div
    ((Real.hasDerivAt_exp x).const_add 1) he).const_mul 2).div (hasDerivAt_id x) hx) using 1
  all_goals first | rfl | (dsimp; field_simp; ring)

private theorem ratio_derivative_nonpositive (x : ℝ) (hx : 0 < x) :
    2*(2*x*Real.exp x-(Real.exp x)^2+1)/(x^2*(1+Real.exp x)^2) ≤ 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => (Real.exp s)^2-1-2*s*Real.exp s)
      (2*Real.exp t*(Real.exp t-1-t)) t := by
    convert (((Real.hasDerivAt_exp t).pow 2).sub_const 1).sub
      (((hasDerivAt_id t).const_mul 2).mul (Real.hasDerivAt_exp t)) using 1
    all_goals first | rfl | (dsimp; ring)
  have hm := monotone_of_hasDerivAt_nonneg hd (fun t =>
    mul_nonneg (by positivity) (show 0 ≤ Real.exp t-1-t by linarith [Real.add_one_le_exp t]))
  have hz := hm hx.le
  simp only [Real.exp_zero, one_pow, sub_self, mul_zero, zero_mul] at hz
  have hn : 2*x*Real.exp x-(Real.exp x)^2+1 ≤ 0 := by linarith
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem coherenceFactor_antitone_positive :
    AntitoneOn coherenceFactor (Ioi 0) := by
  have hc : ContinuousOn (fun x : ℝ => 2*Qubit.polarization x/x) (Ioi 0) := by
    intro x hx
    exact (ratio_derivative x (ne_of_gt hx)).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ (fun x : ℝ => 2*Qubit.polarization x/x) (interior (Ioi 0)) := by
    intro x hx
    have hx' : 0 < x := by simpa using hx
    exact (ratio_derivative x hx'.ne').differentiableAt.differentiableWithinAt
  have hm := antitoneOn_of_deriv_nonpos (convex_Ioi (0:ℝ)) hc hd (fun x hx => by
    have hx' : 0 < x := by simpa using hx
    rw [(ratio_derivative x hx'.ne').deriv]
    exact ratio_derivative_nonpositive x hx')
  intro x hx y hy hxy
  rw [coherenceFactor_of_ne_zero x (ne_of_gt hx), coherenceFactor_of_ne_zero y (ne_of_gt hy)]
  exact hm hx hy hxy

theorem logMeanExp_eq_factor (x y : ℝ) (hxy : x < y) :
    logMeanExp x y = coherenceFactor (y-x)*(Real.exp x+Real.exp y)/2 := by
  have hd : 0 < y-x := sub_pos.mpr hxy
  rw [logMeanExp_formula x y hd.ne', coherenceFactor_of_ne_zero (y-x) hd.ne']
  unfold Qubit.polarization
  rw [Real.exp_sub]
  have hx : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have hp : Real.exp x+Real.exp y ≠ 0 := by positivity
  have hp' : 1+Real.exp y/Real.exp x ≠ 0 := by positivity
  field_simp

theorem coherenceFactor_le_one (B : ℝ) (hB : 0 ≤ B) : coherenceFactor B ≤ 1 := by
  rcases eq_or_lt_of_le hB with hb | hb
  · rw [← hb, coherenceFactor_zero]
  have h := logMeanExp_le_arithmetic 0 B
  rw [logMeanExp_eq_factor 0 B hb] at h
  simp only [sub_zero] at h
  have he : 0 < (Real.exp 0+Real.exp B)/2 := by positivity
  nlinarith

/-- Exact scalar logarithmic-mean/arithmetic-mean comparison at bounded log
gap. The endpoint B=0 is included. -/
theorem logMeanExp_bounds (x y B : ℝ) (hB : 0 ≤ B) (hgap : |x-y| ≤ B) :
    coherenceFactor B*(Real.exp x+Real.exp y)/2 ≤ logMeanExp x y ∧
      logMeanExp x y ≤ (Real.exp x+Real.exp y)/2 := by
  refine ⟨?_,logMeanExp_le_arithmetic x y⟩
  wlog hxy : x ≤ y generalizing x y
  · have hyx : y ≤ x := le_of_not_ge hxy
    have hg : |y-x| ≤ B := by simpa [abs_sub_comm] using hgap
    have hh := this y x hg hyx
    rw [logMeanExp_comm y x, add_comm (Real.exp y) (Real.exp x)] at hh
    exact hh
  rcases eq_or_lt_of_le hxy with heq | hlt
  · rw [heq, logMeanExp_self]
    have hc := coherenceFactor_le_one B hB
    nlinarith [Real.exp_pos y]
  have hd : 0 < y-x := sub_pos.mpr hlt
  have hdB : y-x ≤ B := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hgap
    linarith
  have hBpos : 0 < B := hd.trans_le hdB
  have hc := coherenceFactor_antitone_positive hd hBpos hdB
  rw [logMeanExp_eq_factor x y hlt]
  have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ (Real.exp x+Real.exp y)/2 by positivity)
  nlinarith

variable {n : Type*} [Fintype n] [DecidableEq n]

def coordinates {H : Matrix n n ℂ} (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    Matrix n n ℂ :=
  star (hH.eigenvectorUnitary : Matrix n n ℂ)*A*(hH.eigenvectorUnitary : Matrix n n ℂ)

theorem logHermitian (ρ : Matrix n n ℂ) : (CFC.log ρ).IsHermitian :=
  IsSelfAdjoint.log.isHermitian

private theorem spectral_cfc {H : Matrix n n ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    cfc f H = (hH.eigenvectorUnitary : Matrix n n ℂ)*
      diagonal (fun i => (f (hH.eigenvalues i) : ℂ))*
      star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- Spectral expansion of an actual matrix sandwich. -/
theorem trace_sandwich {H A : Matrix n n ℂ} (hH : H.IsHermitian) (hA : A.IsHermitian)
    (f g : ℝ → ℝ) :
    (cfc f H*A*cfc g H*A).trace.re =
      ∑ i, ∑ j, f (hH.eigenvalues i)*g (hH.eigenvalues j)*‖coordinates hH A i j‖^2 := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let T : Matrix n n ℂ := star U*A*U
  let F : Matrix n n ℂ := diagonal (fun i => (f (hH.eigenvalues i) : ℂ))
  let G : Matrix n n ℂ := diagonal (fun i => (g (hH.eigenvalues i) : ℂ))
  have hT : star T = T := by
    dsimp [T]
    simp only [star_mul, star_star, hA.isSelfAdjoint.star_eq, mul_assoc]
  rw [spectral_cfc hH f, spectral_cfc hH g]
  change (U*F*star U*A*(U*G*star U)*A).trace.re = _
  have ht : (U*F*star U*A*(U*G*star U)*A).trace = (F*T*G*T).trace := by
    calc
      _ = (U*(F*star U*A*(U*G*star U)*A)).trace := by simp only [mul_assoc]
      _ = (F*star U*A*(U*G*star U)*A*U).trace := trace_mul_comm _ _
      _ = _ := by simp only [T,mul_assoc]
  rw [ht]
  simp only [trace, Matrix.diag, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  simp only [F,G,mul_apply,diagonal_apply,ite_mul,zero_mul,mul_ite,mul_zero,
    sum_ite_eq,sum_ite_eq']
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro j _
  have htji : T j i = star (T i j) := by
    have hh := congrArg (fun M : Matrix n n ℂ => M j i) hT
    simpa only [star_apply] using hh.symm
  rw [htji]
  have he : (((f (hH.eigenvalues i) : ℂ)*T i j*(g (hH.eigenvalues j) : ℂ))*star (T i j)) =
      ((f (hH.eigenvalues i)*g (hH.eigenvalues j) : ℝ) : ℂ)*(T i j*star (T i j)) := by
    push_cast
    ring
  rw [he,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul]
  change (if j ∈ (univ : Finset n) then
    if i ∈ (univ : Finset n) then
      ((f (hH.eigenvalues i)*g (hH.eigenvalues j)*‖T i j‖^2 : ℝ) : ℂ)
    else 0 else 0).re = _
  rw [if_pos (Finset.mem_univ j),if_pos (Finset.mem_univ i),Complex.ofReal_re]
  rfl

/-- The ordinary quadratic form is the arithmetic-mean spectral form. -/
theorem trace_square_eq_arithmetic {H A : Matrix n n ℂ}
    (hH : H.IsHermitian) (hA : A.IsHermitian) :
    (NormedSpace.exp H*A^2).trace.re = ∑ i, ∑ j,
      (Real.exp (hH.eigenvalues i)+Real.exp (hH.eigenvalues j))/2*
        ‖coordinates hH A i j‖^2 := by
  have he : cfc Real.exp H = NormedSpace.exp H :=
    CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint
  have ho : cfc (fun _ : ℝ => (1:ℝ)) H = 1 := cfc_const_one ℝ H hH.isSelfAdjoint
  have h1 := trace_sandwich hH hA Real.exp (fun _ => 1)
  rw [he,ho,mul_one] at h1
  simp only [mul_one] at h1
  have h2 := trace_sandwich hH hA (fun _ => 1) Real.exp
  rw [ho,he,one_mul] at h2
  simp only [one_mul] at h2
  have ht : (A*NormedSpace.exp H*A).trace = (NormedSpace.exp H*A*A).trace := by
    rw [mul_assoc, trace_mul_comm A]
  rw [ht] at h2
  have hs : (∑ i, ∑ j,
      (Real.exp (hH.eigenvalues i)+Real.exp (hH.eigenvalues j))/2*
        ‖coordinates hH A i j‖^2) =
      ((∑ i, ∑ j, Real.exp (hH.eigenvalues i)*‖coordinates hH A i j‖^2)+
        (∑ i, ∑ j, Real.exp (hH.eigenvalues j)*‖coordinates hH A i j‖^2))/2 := by
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    ring
  rw [hs,← h1,← h2]
  simp only [pow_two,mul_assoc]
  ring

/-- Actual canonical quadratic form, written with matrix real powers. -/
def form (ρ A : Matrix n n ℂ) : ℝ :=
  ∫ t in (0:ℝ)..1, (ρ^(1-t)*A*ρ^t*A).trace.re

/-- The actual matrix-power integral equals the logarithmic-mean spectral
form. The eigenvalues here are those of the actual CFC logarithm. -/
theorem form_eq_spectral {ρ A : Matrix n n ℂ} (hρ : ρ.PosDef) (hA : A.IsHermitian) :
    form ρ A = ∑ i, ∑ j,
      logMeanExp ((logHermitian ρ).eigenvalues i) ((logHermitian ρ).eigenvalues j)*
      ‖coordinates (logHermitian ρ) A i j‖^2 := by
  let H := CFC.log ρ
  have hH : H.IsHermitian := IsSelfAdjoint.log.isHermitian
  have he : NormedSpace.exp H = ρ := CFC.exp_log ρ hρ.isStrictlyPositive
  have hi (t : ℝ) : (ρ^(1-t)*A*ρ^t*A).trace.re = ∑ i, ∑ j,
      Real.exp ((1-t)*hH.eigenvalues i+t*hH.eigenvalues j)*‖coordinates hH A i j‖^2 := by
    rw [← he,Quantum.gibbs_rpow hH (1-t),Quantum.gibbs_rpow hH t,trace_sandwich hH hA]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [← Real.exp_add]
  unfold form
  simp_rw [hi]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (show Continuous (fun t : ℝ => ∑ j,
      Real.exp ((1-t)*hH.eigenvalues i+t*hH.eigenvalues j)*‖coordinates hH A i j‖^2)
      by fun_prop).intervalIntegrable 0 1)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (show Continuous (fun t : ℝ =>
      Real.exp ((1-t)*hH.eigenvalues i+t*hH.eigenvalues j)*‖coordinates hH A i j‖^2)
      by fun_prop).intervalIntegrable 0 1)]
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_mul_const]
  rfl

/-- The exact coherence comparison for the actual matrix-power integral. -/
theorem form_bounds {ρ A : Matrix n n ℂ} (hρ : ρ.PosDef) (hA : A.IsHermitian)
    (a B : ℝ) (hB : 0 ≤ B)
    (hlower : algebraMap ℝ (Matrix n n ℂ) a ≤ CFC.log ρ)
    (hupper : CFC.log ρ ≤ algebraMap ℝ (Matrix n n ℂ) (a+B)) :
    coherenceFactor B*(ρ*A^2).trace.re ≤ form ρ A ∧
      form ρ A ≤ (ρ*A^2).trace.re := by
  let hH := logHermitian ρ
  have hlo := (algebraMap_le_iff_le_spectrum hH.isSelfAdjoint).mp hlower
  have hhi := (le_algebraMap_iff_spectrum_le hH.isSelfAdjoint).mp hupper
  have hgap (i j : n) : |hH.eigenvalues i-hH.eigenvalues j| ≤ B := by
    have hli := hlo _ (hH.eigenvalues_mem_spectrum_real i)
    have hlj := hlo _ (hH.eigenvalues_mem_spectrum_real j)
    have hui := hhi _ (hH.eigenvalues_mem_spectrum_real i)
    have huj := hhi _ (hH.eigenvalues_mem_spectrum_real j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht := trace_square_eq_arithmetic hH hA
  rw [CFC.exp_log ρ hρ.isStrictlyPositive] at ht
  rw [form_eq_spectral hρ hA, ht]
  constructor
  · simp only [mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have hb := (logMeanExp_bounds (hH.eigenvalues i) (hH.eigenvalues j) B hB (hgap i j)).1
    have hm := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖coordinates hH A i j‖)
    convert hm using 1
    ring
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right
      (logMeanExp_le_arithmetic (hH.eigenvalues i) (hH.eigenvalues j))
      (sq_nonneg ‖coordinates hH A i j‖)

def relativeCanonicalVariance (ρ σ : Matrix n n ℂ) : ℝ :=
  form ρ (CFC.log ρ-CFC.log σ-Quantum.relativeEntropy ρ σ • (1 : Matrix n n ℂ))

/-- Ordinary relative entropy variance and canonical relative entropy
variance have a verified exact comparison. No BMV representation is needed
for this step. -/
theorem relativeVariance_bounds {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef)
    (htrace : ρ.trace = 1) (a B : ℝ) (hB : 0 ≤ B)
    (hlower : algebraMap ℝ (Matrix n n ℂ) a ≤ CFC.log ρ)
    (hupper : CFC.log ρ ≤ algebraMap ℝ (Matrix n n ℂ) (a+B)) :
    coherenceFactor B*Quantum.relativeVariance ρ σ ≤ relativeCanonicalVariance ρ σ ∧
      relativeCanonicalVariance ρ σ ≤ Quantum.relativeVariance ρ σ := by
  let A := CFC.log ρ-CFC.log σ-Quantum.relativeEntropy ρ σ • (1 : Matrix n n ℂ)
  have hA : A.IsHermitian :=
    (IsSelfAdjoint.log.isHermitian.sub IsSelfAdjoint.log.isHermitian).sub
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))
  have he : NormedSpace.exp (CFC.log ρ) = ρ := CFC.exp_log ρ hρ.isStrictlyPositive
  have ht : (NormedSpace.exp (CFC.log ρ)).trace.re = 1 := by rw [he,htrace]; rfl
  have hm : Quantum.mean (CFC.log ρ) (CFC.log σ) = Quantum.relativeEntropy ρ σ := by
    simp only [Quantum.mean,he,Quantum.relativeEntropy]
  have hv : Quantum.variance (CFC.log ρ) (CFC.log σ) = Quantum.relativeVariance ρ σ := by
    simp only [Quantum.variance,hm,he,Quantum.relativeVariance]
  have hc := Quantum.variance_eq_centered_trace (CFC.log ρ) (CFC.log σ) ht
  rw [hv,he,hm] at hc
  have hb := form_bounds hρ hA a B hB hlower hupper
  change coherenceFactor B*Quantum.relativeVariance ρ σ ≤ form ρ A ∧
    form ρ A ≤ Quantum.relativeVariance ρ σ
  rw [hc]
  exact hb

end
end InformationUnification.Canonical
