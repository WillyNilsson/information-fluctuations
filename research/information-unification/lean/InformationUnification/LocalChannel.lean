import InformationUnification.LocalCanonical
import InformationUnification.Channel

/-!
# Actual local physical bounds for quantum ensembles

The pairwise resource assumptions concern the output density matrices
themselves. The reference in the conclusion is their actual average. A
dimension-independent exponential perturbation estimate and operator
monotonicity of the logarithm provide the missing lower row-to-average
contrast bound; Jensen supplies the upper bound. The resulting coefficient
approaches the sharp state coefficient at fixed background width.
-/

namespace InformationUnification.LocalChannel
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Matrix Finset Filter NormedSpace
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]

/-- Operator-norm perturbation size after shifting the reference log
spectrum into the interval `[0,B]`. -/
def perturbation (B Δ : ℝ) : ℝ := Δ*Real.exp (B+Δ)

/-- A row-to-average contrast width deduced from the pairwise resource. -/
def mixtureWidth (B Δ : ℝ) : ℝ := Δ+perturbation B Δ

/-- A pairwise logarithmic oscillation bound gives a multiplicative
Loewner upper bound between the actual density matrices. -/
theorem state_le_scaled_of_logContrast {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (htρ : ρ.trace = 1) (htσ : σ.trace = 1)
    (a B Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hlo : algebraMap ℝ (Matrix n n ℂ) a ≤ CFC.log ρ)
    (hhi : CFC.log ρ ≤ algebraMap ℝ (Matrix n n ℂ) (a+B))
    (hosc : Oscillation.HasLogOscillationBound ρ σ Δ) :
    σ ≤ (1+perturbation B Δ) • ρ := by
  let H := CFC.log ρ-a • (1 : Matrix n n ℂ)
  let K := CFC.log σ-a • (1 : Matrix n n ℂ)
  have hH : H.IsHermitian := (Canonical.logHermitian ρ).sub
    (isHermitian_one.smul (IsSelfAdjoint.all _))
  have hK : K.IsHermitian := (Canonical.logHermitian σ).sub
    (isHermitian_one.smul (IsSelfAdjoint.all _))
  have hHpos : 0 ≤ H := sub_nonneg.mpr (by
    simpa only [Algebra.algebraMap_eq_smul_one] using hlo)
  have hHupper : H ≤ algebraMap ℝ (Matrix n n ℂ) B := by
    apply sub_le_iff_le_add.mpr
    simpa only [map_add,Algebra.algebraMap_eq_smul_one,add_comm] using hhi
  have hdiff : ‖K-H‖ ≤ Δ := by
    have he : K-H = CFC.log σ-CFC.log ρ := by dsimp [K,H]; abel
    rw [he,norm_sub_rev]
    exact LocalCanonical.norm_logContrast_le hρ hσ htρ htσ Δ hΔ hosc
  have hdiffupper : K-H ≤ algebraMap ℝ (Matrix n n ℂ) Δ :=
    (hK.sub hH).isSelfAdjoint.le_algebraMap_norm_self.trans
      (algebraMap_mono (Matrix n n ℂ) hdiff)
  have hKupper : K ≤ algebraMap ℝ (Matrix n n ℂ) (B+Δ) := by
    have hh := add_le_add hHupper hdiffupper
    simpa only [add_sub_cancel,← map_add] using hh
  have hHupper' : H ≤ algebraMap ℝ (Matrix n n ℂ) (B+Δ) :=
    hHupper.trans (algebraMap_mono (Matrix n n ℂ) (by linarith))
  have hnorm := LocalCanonical.norm_exp_sub_exp_le hH hK (B+Δ) Δ
    hHupper' hKupper hdiff
  have hq : 0 ≤ perturbation B Δ := mul_nonneg hΔ (Real.exp_pos _).le
  have hd : exp K-exp H ≤ algebraMap ℝ (Matrix n n ℂ) (perturbation B Δ) :=
    ((Quantum.gibbs_posDef hK).isHermitian.sub
      (Quantum.gibbs_posDef hH).isHermitian).isSelfAdjoint.le_algebraMap_norm_self.trans
        (algebraMap_mono (Matrix n n ℂ) hnorm)
  have hscale : algebraMap ℝ (Matrix n n ℂ) (perturbation B Δ) ≤
      perturbation B Δ • exp H := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_left (LocalCanonical.one_le_exp hH hHpos) hq
  have horder : exp K ≤ (1+perturbation B Δ) • exp H := by
    have hh := (sub_le_iff_le_add.mp hd).trans (add_le_add hscale (le_refl (exp H)))
    convert hh using 1
    module
  have hHeq : H = CFC.log ρ+(-a) • (1 : Matrix n n ℂ) := by dsimp [H]; module
  have hKeq : K = CFC.log σ+(-a) • (1 : Matrix n n ℂ) := by dsimp [K]; module
  rw [hHeq,hKeq,LocalCanonical.exp_add_scalar_one,LocalCanonical.exp_add_scalar_one,
    CFC.exp_log ρ hρ.isStrictlyPositive,CFC.exp_log σ hσ.isStrictlyPositive] at horder
  have he : (1+perturbation B Δ) • (Real.exp (-a) • ρ) =
      Real.exp (-a) • ((1+perturbation B Δ) • ρ) := by module
  rw [he] at horder
  exact (smul_le_smul_iff_of_pos_left (Real.exp_pos (-a))).mp horder

/-- Actual pairwise contrast bounds imply a two-sided spectral interval
for each row relative to the actual output mixture. -/
theorem row_mixture_oscillation (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (a : X → ℝ) (B Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosDef) (htrace : ∀ x, (ρ x).trace = 1)
    (hlower : ∀ x, algebraMap ℝ (Matrix n n ℂ) (a x) ≤ CFC.log (ρ x))
    (hupper : ∀ x, CFC.log (ρ x) ≤ algebraMap ℝ (Matrix n n ℂ) (a x+B))
    (hpair : ∀ x y, Oscillation.HasLogOscillationBound (ρ x) (ρ y) Δ)
    (x : X) :
    Oscillation.HasLogOscillationBound (ρ x) (Channel.averageState p ρ)
      (mixtureWidth B Δ) := by
  have hq : 0 ≤ perturbation B Δ := mul_nonneg hΔ (Real.exp_pos _).le
  have hqpos : 0 < 1+perturbation B Δ := by linarith
  have hmix : Channel.averageState p ρ ≤ (1+perturbation B Δ) • ρ x := by
    calc
      _ ≤ ∑ y, p y • ((1+perturbation B Δ) • ρ x) :=
        sum_le_sum (fun y _ => smul_le_smul_of_nonneg_left
          (state_le_scaled_of_logContrast (hρ x) (hρ y) (htrace x) (htrace y)
            (a x) B Δ hΔ (hlower x) (hupper x) (hpair x y)) (hp y))
      _ = _ := by rw [← sum_smul,hunit,one_smul]
  have hlog := CFC.log_le_log hmix
    (Channel.averageState_posDef p ρ hp hunit hρ).isStrictlyPositive
  rw [CFC.log_smul' (ρ x) hqpos (hρ x).isStrictlyPositive] at hlog
  have hscalar : Real.log (1+perturbation B Δ) ≤ perturbation B Δ := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hqpos
  have hlog' : CFC.log (Channel.averageState p ρ) ≤
      algebraMap ℝ (Matrix n n ℂ) (perturbation B Δ)+CFC.log (ρ x) :=
    hlog.trans (add_le_add (algebraMap_mono (Matrix n n ℂ) hscalar)
      (le_refl (CFC.log (ρ x))))
  refine ⟨-perturbation B Δ,?_,?_⟩
  · rw [map_neg]
    have hh := neg_le_neg (sub_le_sub_right hlog' (CFC.log (ρ x)))
    simpa only [add_sub_cancel_right,neg_sub] using hh
  · have hu := Channel.row_contrast_of_pairwise p ρ Δ hp hunit hρ
      (fun x y => Oscillation.upper_of_oscillation (hρ x) (hρ y)
        (htrace x) (htrace y) Δ (hpair x y)) x
    have he : -perturbation B Δ+mixtureWidth B Δ=Δ := by unfold mixtureWidth; ring
    simpa only [he] using hu

/-- The local actual-state estimate for its uncentered second moment.
Keeping this term is essential when passing to an ensemble. -/
theorem state_local_secondMoment_bound {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (htρ : ρ.trace = 1) (htσ : σ.trace = 1)
    (a B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hlo : algebraMap ℝ (Matrix n n ℂ) a ≤ CFC.log ρ)
    (hhi : CFC.log ρ ≤ algebraMap ℝ (Matrix n n ℂ) (a+B))
    (hosc : Oscillation.HasLogOscillationBound ρ σ δ)
    (hsmall : δ*Real.exp (B+δ) < 1) :
    Quantum.relativeVariance ρ σ+(Quantum.relativeEntropy ρ σ)^2 ≤
      LocalCanonical.localCoefficient B δ*Quantum.relativeEntropy ρ σ := by
  have hc := (Canonical.form_bounds hρ
    ((Canonical.logHermitian ρ).sub (Canonical.logHermitian σ)) a B hB hlo hhi).1
  rw [TraceExponential.form_logContrast hρ htρ] at hc
  have hl := LocalCanonical.state_local_canonical_bound
    hρ hσ htρ htσ a B δ hδ hlo hhi hosc hsmall
  have hf : 0 < Canonical.coherenceFactor B*(1-δ*Real.exp (B+δ)) :=
    mul_pos (LocalCanonical.coherenceFactor_positive B hB) (by linarith)
  have hh := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 1-δ*Real.exp (B+δ))
  have hsecond : (ρ*(CFC.log ρ-CFC.log σ)^2).trace.re =
      Quantum.relativeVariance ρ σ+(Quantum.relativeEntropy ρ σ)^2 := by
    simp only [Quantum.relativeVariance,sub_add_cancel]
  rw [hsecond] at hh
  calc
    _ ≤ 2*Quantum.relativeEntropy ρ σ /
        (Canonical.coherenceFactor B*(1-δ*Real.exp (B+δ))) :=
      (le_div_iff₀ hf).mpr (by nlinarith)
    _ = _ := by unfold LocalCanonical.localCoefficient; ring

/-- A complete local information-variance bound for the actual ensemble.
The subtraction of the square of the global information is retained. -/
theorem information_variance_bound (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (a : X → ℝ) (B Δ : ℝ) (hB : 0 ≤ B) (hΔ : 0 ≤ Δ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosDef) (htrace : ∀ x, (ρ x).trace = 1)
    (hlower : ∀ x, algebraMap ℝ (Matrix n n ℂ) (a x) ≤ CFC.log (ρ x))
    (hupper : ∀ x, CFC.log (ρ x) ≤ algebraMap ℝ (Matrix n n ℂ) (a x+B))
    (hpair : ∀ x y, Oscillation.HasLogOscillationBound (ρ x) (ρ y) Δ)
    (hsmall : mixtureWidth B Δ*Real.exp (B+mixtureWidth B Δ) < 1) :
    Channel.informationVariance p ρ ≤
      LocalCanonical.localCoefficient B (mixtureWidth B Δ)*Channel.information p ρ-
        Channel.information p ρ^2 := by
  have hδ : 0 ≤ mixtureWidth B Δ := add_nonneg hΔ (mul_nonneg hΔ (Real.exp_pos _).le)
  have hs (x : X) := state_local_secondMoment_bound (hρ x)
    (Channel.averageState_posDef p ρ hp hunit hρ) (htrace x)
    (Channel.averageState_trace p ρ hunit htrace) (a x) B (mixtureWidth B Δ) hB hδ
    (hlower x) (hupper x)
    (row_mixture_oscillation p ρ a B Δ hΔ hp hunit hρ htrace hlower hupper hpair x) hsmall
  have hh := sum_le_sum (s := (univ : Finset X)) (fun x _ =>
    mul_le_mul_of_nonneg_left (hs x) (hp x))
  have he : (∑ x, p x*(LocalCanonical.localCoefficient B (mixtureWidth B Δ)*
      Quantum.relativeEntropy (ρ x) (Channel.averageState p ρ))) =
      LocalCanonical.localCoefficient B (mixtureWidth B Δ)*Channel.information p ρ := by
    unfold Channel.information
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  rw [he] at hh
  exact sub_le_sub_right hh _

/-- Physical assumptions on an actual finite quantum ensemble. -/
def AdmissibleEnsemble (p : X → ℝ) (ρ : X → Matrix n n ℂ) (B Δ : ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
  (∀ x, (ρ x).PosDef) ∧ (∀ x, (ρ x).trace = 1) ∧
  (∀ x, PhysicalSharpness.HasBackgroundBound (ρ x) B) ∧
  (∀ x y, Oscillation.HasLogOscillationBound (ρ x) (ρ y) Δ)

/-- A coefficient valid uniformly over every finite input alphabet and
every finite output Hilbert-space dimension. -/
def UniformChannelCoefficient (B Δ K : ℝ) : Prop :=
  ∀ (m d : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix (Fin d) (Fin d) ℂ),
    AdmissibleEnsemble p ρ B Δ →
      Channel.informationVariance p ρ ≤ K*Channel.information p ρ

theorem information_nonnegative (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosDef) (htrace : ∀ x, (ρ x).trace = 1) :
    0 ≤ Channel.information p ρ := by
  exact sum_nonneg fun x _ => mul_nonneg (hp x)
    (Oscillation.relativeEntropy_nonnegative (hρ x)
      (Channel.averageState_posDef p ρ hp hunit hρ) (htrace x)
      (Channel.averageState_trace p ρ hunit htrace))

theorem uniform_coefficient_mono (B Δ K K' : ℝ)
    (hK : UniformChannelCoefficient B Δ K) (hle : K ≤ K') :
    UniformChannelCoefficient B Δ K' := by
  intro m d p ρ h
  have hh := hK m d p ρ h
  obtain ⟨hp,hunit,hρ,htrace,_⟩ := h
  exact hh.trans (mul_le_mul_of_nonneg_right hle
    (information_nonnegative p ρ hp hunit hρ htrace))

/-- Explicit all-alphabet, all-dimension local channel coefficient. -/
def localCoefficient (B Δ : ℝ) : ℝ :=
  LocalCanonical.localCoefficient B (mixtureWidth B Δ)

theorem local_coefficient_uniform (B Δ : ℝ) (hB : 0 ≤ B) (hΔ : 0 ≤ Δ)
    (hsmall : mixtureWidth B Δ*Real.exp (B+mixtureWidth B Δ) < 1) :
    UniformChannelCoefficient B Δ (localCoefficient B Δ) := by
  intro m d p ρ h
  obtain ⟨hp,hunit,hρ,htrace,hbackground,hpair⟩ := h
  choose a hlo hhi using hbackground
  have hh := information_variance_bound p ρ a B Δ hB hΔ hp hunit hρ htrace
    hlo hhi hpair hsmall
  exact hh.trans (sub_le_self _ (sq_nonneg _))

theorem mixtureWidth_tendsto_zero (B : ℝ) :
    Tendsto (mixtureWidth B) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (mixtureWidth B) := by unfold mixtureWidth perturbation; fun_prop
  simpa only [mixtureWidth,perturbation,zero_mul,add_zero] using hc.tendsto 0

theorem localCoefficient_tendsto_zero (B : ℝ) (hB : 0 ≤ B) :
    Tendsto (localCoefficient B) (𝓝 0) (𝓝 (2/Canonical.coherenceFactor B)) :=
  (LocalCanonical.localCoefficient_tendsto_zero B hB).comp (mixtureWidth_tendsto_zero B)

/-- Every coefficient strictly above `2/c(B)` works for actual channels
on some positive pairwise-contrast neighborhood, uniformly in both sizes. -/
theorem local_coefficient_sufficient (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ Δ > 0, UniformChannelCoefficient B Δ (2/Canonical.coherenceFactor B+ε) := by
  have ht : Tendsto (fun Δ : ℝ =>
      mixtureWidth B Δ*Real.exp (B+mixtureWidth B Δ)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun Δ : ℝ => mixtureWidth B Δ*Real.exp (B+mixtureWidth B Δ)) := by
      unfold mixtureWidth perturbation
      fun_prop
    simpa only [mixtureWidth,perturbation,zero_mul,add_zero] using hc.tendsto 0
  have he : ∀ᶠ Δ : ℝ in 𝓝 0,
      mixtureWidth B Δ*Real.exp (B+mixtureWidth B Δ) < 1 ∧
      localCoefficient B Δ < 2/Canonical.coherenceFactor B+ε :=
    (ht.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))).and
      ((localCoefficient_tendsto_zero B hB).eventually
        (gt_mem_nhds (by linarith : 2/Canonical.coherenceFactor B <
          2/Canonical.coherenceFactor B+ε)))
  obtain ⟨η,hη,hball⟩ := Metric.eventually_nhds_iff.mp he
  have hη2 : 0 < η/2 := by positivity
  have hh := hball (y := η/2) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos hη2]
    linarith)
  refine ⟨η/2,hη2,?_⟩
  exact uniform_coefficient_mono B (η/2) (localCoefficient B (η/2))
    (2/Canonical.coherenceFactor B+ε)
    (local_coefficient_uniform B (η/2) hB hη2.le hh.1) hh.2.le

omit [Fintype X] in
/-- At background width zero every normalized row in the same output
space is the same state. The channel endpoint is consequently degenerate. -/
theorem zero_background_rows_equal (ρ : X → Matrix n n ℂ)
    (hρ : ∀ x, (ρ x).PosDef) (htrace : ∀ x, (ρ x).trace = 1)
    (hbackground : ∀ x, PhysicalSharpness.HasBackgroundBound (ρ x) 0)
    (x y : X) : ρ x = ρ y := by
  obtain ⟨a,hal,har⟩ := hbackground x
  obtain ⟨b,hbl,hbr⟩ := hbackground y
  have ha : CFC.log (ρ x) = algebraMap ℝ (Matrix n n ℂ) a :=
    le_antisymm (by simpa only [add_zero] using har) hal
  have hb : CFC.log (ρ y) = algebraMap ℝ (Matrix n n ℂ) b :=
    le_antisymm (by simpa only [add_zero] using hbr) hbl
  have hdiff : CFC.log (ρ x)-CFC.log (ρ y) = algebraMap ℝ (Matrix n n ℂ) (a-b) := by
    rw [ha,hb,map_sub]
  have hz := Oscillation.log_contrast_interval_contains_zero (hρ x) (hρ y)
    (htrace x) (htrace y) (a-b) 0 (by rw [hdiff]) (by rw [hdiff,add_zero])
  have hab : a=b := by linarith [hz.1,hz.2]
  have he : CFC.log (ρ x)=CFC.log (ρ y) := by rw [ha,hb,hab]
  have hh := congrArg (exp : Matrix n n ℂ → Matrix n n ℂ) he
  simpa only [CFC.exp_log _ (hρ x).isStrictlyPositive,
    CFC.exp_log _ (hρ y).isStrictlyPositive] using hh

/-- The actual information and information variance both vanish at
background width zero, for every input prior. -/
theorem zero_background_information (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hunit : ∑ x, p x=1)
    (hρ : ∀ x, (ρ x).PosDef) (htrace : ∀ x, (ρ x).trace=1)
    (hbackground : ∀ x, PhysicalSharpness.HasBackgroundBound (ρ x) 0) :
    Channel.information p ρ=0 ∧ Channel.informationVariance p ρ=0 := by
  have hmix (x : X) : Channel.averageState p ρ=ρ x := by
    unfold Channel.averageState
    have he (y : X) := zero_background_rows_equal ρ hρ htrace hbackground y x
    simp_rw [he]
    rw [← sum_smul,hunit,one_smul]
  have hd (x : X) : Quantum.relativeEntropy (ρ x) (Channel.averageState p ρ)=0 := by
    simp [hmix x,Quantum.relativeEntropy]
  have hv (x : X) : Quantum.relativeVariance (ρ x) (Channel.averageState p ρ)=0 := by
    simp [hmix x,Quantum.relativeVariance,Quantum.relativeEntropy]
  have hi : Channel.information p ρ=0 := by simp [Channel.information,hd]
  exact ⟨hi,by simp [Channel.informationVariance,hv,hd,hi]⟩

end
end InformationUnification.LocalChannel
