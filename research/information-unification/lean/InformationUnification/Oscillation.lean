import InformationUnification.Channel

/-!
# Normalization converts log oscillation into a one-sided resource bound

For normalized faithful states, every scalar Loewner interval containing
their log difference also contains zero. The proof uses the actual
Nussbaum–Szkoła law, the scalar exponential tangent inequality, and the
verified spectral trace identity. No BMV representation is needed.
-/

namespace InformationUnification.Oscillation
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

private theorem likelihood_mean_nonnegative {I : Type*} [Fintype I]
    (w U : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hunit : ∑ i, w i = 1) (hlaplace : ∑ i, w i * Real.exp (-U i) = 1) :
    0 ≤ ∑ i, w i * U i := by
  have hi (i : I) : w i * (1-U i) ≤ w i * Real.exp (-U i) := by
    apply mul_le_mul_of_nonneg_left _ (hw i)
    linarith [Real.add_one_le_exp (-U i)]
  have hs := sum_le_sum (s := (univ : Finset I)) (fun i _ => hi i)
  simp only [mul_sub, mul_one, sum_sub_distrib, hunit, hlaplace] at hs
  linarith

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Klein nonnegativity derived directly from the actual finite likelihood
law, without adding it as a quantum axiom or hypothesis. -/
theorem relativeEntropy_nonnegative {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (htraceρ : ρ.trace = 1) (htraceσ : σ.trace = 1) :
    0 ≤ Quantum.relativeEntropy ρ σ := by
  have hH : (CFC.log ρ).IsHermitian := IsSelfAdjoint.log.isHermitian
  have hK : (CFC.log σ).IsHermitian := IsSelfAdjoint.log.isHermitian
  have heρ : NormedSpace.exp (CFC.log ρ) = ρ := CFC.exp_log ρ hρ.isStrictlyPositive
  have heσ : NormedSpace.exp (CFC.log σ) = σ := CFC.exp_log σ hσ.isStrictlyPositive
  have hw : ∑ ij, Quantum.spectralWeight hH hK ij = 1 := by
    rw [Quantum.spectralWeight_sum, heρ, htraceρ]
    rfl
  have hl : ∑ ij, Quantum.spectralWeight hH hK ij *
      Real.exp (-Quantum.spectralValue hH hK ij) = 1 := by
    rw [Quantum.spectral_likelihood_normalization, heσ, htraceσ]
    rfl
  have hs := likelihood_mean_nonnegative (Quantum.spectralWeight hH hK)
    (Quantum.spectralValue hH hK) (Quantum.spectralWeight_nonneg hH hK) hw hl
  rw [Quantum.spectral_first_moment, heρ] at hs
  exact hs

/-- A normalized positive state's actual expectation lies in every scalar
Loewner interval containing the observable. -/
theorem trace_expectation_interval {ρ L : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hL : L.IsHermitian) (htrace : ρ.trace = 1) (a b : ℝ)
    (hlower : algebraMap ℝ (Matrix n n ℂ) a ≤ L)
    (hupper : L ≤ algebraMap ℝ (Matrix n n ℂ) b) :
    a ≤ (ρ*L).trace.re ∧ (ρ*L).trace.re ≤ b := by
  let w : n × n → ℝ := fun ij =>
    hρ.isHermitian.eigenvalues ij.1 * Quantum.overlap hρ.isHermitian hL ij.1 ij.2
  have hw (ij : n × n) : 0 ≤ w ij :=
    mul_nonneg (hρ.eigenvalues_nonneg _) (Quantum.overlap_nonneg _ _ _ _)
  have hidρ : cfc (fun x : ℝ => x) ρ = ρ := cfc_id ℝ ρ hρ.isHermitian.isSelfAdjoint
  have hidL : cfc (fun x : ℝ => x) L = L := cfc_id ℝ L hL.isSelfAdjoint
  have hn := Quantum.trace_cfc_product hρ.isHermitian hL (fun x => x) (fun _ => 1)
  rw [hidρ, cfc_const_one ℝ L hL.isSelfAdjoint, mul_one, htrace] at hn
  have hw1 : ∑ ij, w ij = 1 := by
    simpa only [w, Fintype.sum_prod_type, mul_one, Complex.one_re] using hn.symm
  have he := Quantum.trace_cfc_product hρ.isHermitian hL (fun x => x) (fun x => x)
  rw [hidρ, hidL] at he
  have he' : (ρ*L).trace.re = ∑ ij, w ij * hL.eigenvalues ij.2 := by
    rw [he, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [w]
    ring
  have hlo := (algebraMap_le_iff_le_spectrum hL.isSelfAdjoint).mp hlower
  have hup := (le_algebraMap_iff_spectrum_le hL.isSelfAdjoint).mp hupper
  rw [he']
  constructor
  · have hs := sum_le_sum (s := (univ : Finset (n × n))) (fun ij _ =>
      mul_le_mul_of_nonneg_left (hlo _ (hL.eigenvalues_mem_spectrum_real ij.2)) (hw ij))
    rwa [← sum_mul, hw1, one_mul] at hs
  · have hs := sum_le_sum (s := (univ : Finset (n × n))) (fun ij _ =>
      mul_le_mul_of_nonneg_left (hup _ (hL.eigenvalues_mem_spectrum_real ij.2)) (hw ij))
    rwa [← sum_mul, hw1, one_mul] at hs

/-- Every scalar interval containing a normalized log contrast contains zero. -/
theorem log_contrast_interval_contains_zero {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (htraceρ : ρ.trace = 1) (htraceσ : σ.trace = 1)
    (b Δ : ℝ)
    (hlower : algebraMap ℝ (Matrix n n ℂ) b ≤ CFC.log ρ-CFC.log σ)
    (hupper : CFC.log ρ-CFC.log σ ≤ algebraMap ℝ (Matrix n n ℂ) (b+Δ)) :
    b ≤ 0 ∧ 0 ≤ b+Δ := by
  have hL : (CFC.log ρ-CFC.log σ).IsHermitian :=
    IsSelfAdjoint.log.isHermitian.sub IsSelfAdjoint.log.isHermitian
  have hr := trace_expectation_interval hρ.posSemidef hL htraceρ b (b+Δ) hlower hupper
  have hs := trace_expectation_interval hσ.posSemidef hL htraceσ b (b+Δ) hlower hupper
  have hdρ := relativeEntropy_nonnegative hρ hσ htraceρ htraceσ
  have hdσ := relativeEntropy_nonnegative hσ hρ htraceσ htraceρ
  have he : Quantum.relativeEntropy σ ρ =
      -(σ*(CFC.log ρ-CFC.log σ)).trace.re := by
    simp only [Quantum.relativeEntropy, mul_sub, trace_sub, Complex.sub_re]
    ring
  rw [he] at hdσ
  change 0 ≤ (ρ*(CFC.log ρ-CFC.log σ)).trace.re at hdρ
  constructor <;> linarith

theorem log_contrast_upper_of_interval {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (htraceρ : ρ.trace = 1) (htraceσ : σ.trace = 1)
    (b Δ : ℝ)
    (hlower : algebraMap ℝ (Matrix n n ℂ) b ≤ CFC.log ρ-CFC.log σ)
    (hupper : CFC.log ρ-CFC.log σ ≤ algebraMap ℝ (Matrix n n ℂ) (b+Δ)) :
    CFC.log ρ-CFC.log σ ≤ algebraMap ℝ (Matrix n n ℂ) Δ := by
  have hb := (log_contrast_interval_contains_zero hρ hσ htraceρ htraceσ b Δ hlower hupper).1
  exact hupper.trans (algebraMap_mono (Matrix n n ℂ) (by linarith : b+Δ ≤ Δ))

/-- An interval formulation of a log-contrast oscillation bound, avoiding
any arbitrary choice of sorted eigenvalue indexing. -/
def HasLogOscillationBound (ρ σ : Matrix n n ℂ) (Δ : ℝ) : Prop :=
  ∃ b : ℝ, algebraMap ℝ (Matrix n n ℂ) b ≤ CFC.log ρ-CFC.log σ ∧
    CFC.log ρ-CFC.log σ ≤ algebraMap ℝ (Matrix n n ℂ) (b+Δ)

theorem upper_of_oscillation {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (htraceρ : ρ.trace = 1) (htraceσ : σ.trace = 1)
    (Δ : ℝ) (hosc : HasLogOscillationBound ρ σ Δ) :
    CFC.log ρ-CFC.log σ ≤ algebraMap ℝ (Matrix n n ℂ) Δ := by
  obtain ⟨b, hlower, hupper⟩ := hosc
  exact log_contrast_upper_of_interval hρ hσ htraceρ htraceσ b Δ hlower hupper

theorem faithful_state_variance_bound {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (a B Δ : ℝ)
    (htraceρ : ρ.trace = 1) (htraceσ : σ.trace = 1)
    (hlower : algebraMap ℝ (Matrix n n ℂ) a ≤ CFC.log ρ)
    (hupper : CFC.log ρ ≤ algebraMap ℝ (Matrix n n ℂ) (a+B))
    (hosc : HasLogOscillationBound ρ σ Δ) :
    Quantum.relativeVariance ρ σ ≤ SharpScalar.coefficient (B+Δ) *
      Quantum.relativeEntropy ρ σ - Quantum.relativeEntropy ρ σ^2 :=
  Quantum.faithful_state_variance_bound hρ hσ a B Δ htraceρ htraceσ hlower hupper
    (upper_of_oscillation hρ hσ htraceρ htraceσ Δ hosc)

theorem faithful_state_petz_moment_bound {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (a B Δ t : ℝ) (ht : 0 ≤ t)
    (htraceρ : ρ.trace = 1) (htraceσ : σ.trace = 1)
    (hlower : algebraMap ℝ (Matrix n n ℂ) a ≤ CFC.log ρ)
    (hupper : CFC.log ρ ≤ algebraMap ℝ (Matrix n n ℂ) (a+B))
    (hosc : HasLogOscillationBound ρ σ Δ) :
    (ρ^(1+t) * σ^(-t)).trace.re ≤
      1 + SharpScalar.exponentialCoefficient t (B+Δ) * Quantum.relativeEntropy ρ σ :=
  Quantum.faithful_state_petz_moment_bound hρ hσ a B Δ t ht htraceρ htraceσ hlower hupper
    (upper_of_oscillation hρ hσ htraceρ htraceσ Δ hosc)

variable {X : Type*} [Fintype X]

/-- Quantum ensemble variance under pairwise log-oscillation bounds. -/
theorem information_variance_bound (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (a : X → ℝ) (B Δ : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosDef) (htrace : ∀ x, (ρ x).trace = 1)
    (hlower : ∀ x, algebraMap ℝ (Matrix n n ℂ) (a x) ≤ CFC.log (ρ x))
    (hupper : ∀ x, CFC.log (ρ x) ≤ algebraMap ℝ (Matrix n n ℂ) (a x+B))
    (hpair : ∀ x y, HasLogOscillationBound (ρ x) (ρ y) Δ) :
    Channel.informationVariance p ρ ≤ SharpScalar.coefficient (B+Δ) *
      Channel.information p ρ - Channel.information p ρ^2 :=
  Channel.information_variance_bound p ρ a B Δ hp hunit hρ htrace hlower hupper
    (fun x y => upper_of_oscillation (hρ x) (hρ y) (htrace x) (htrace y) Δ (hpair x y))

theorem petz_moment_bound (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (a : X → ℝ) (B Δ t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosDef) (htrace : ∀ x, (ρ x).trace = 1)
    (hlower : ∀ x, algebraMap ℝ (Matrix n n ℂ) (a x) ≤ CFC.log (ρ x))
    (hupper : ∀ x, CFC.log (ρ x) ≤ algebraMap ℝ (Matrix n n ℂ) (a x+B))
    (hpair : ∀ x y, HasLogOscillationBound (ρ x) (ρ y) Δ) :
    Channel.petzMoment p ρ t ≤
      1 + SharpScalar.exponentialCoefficient t (B+Δ) * Channel.information p ρ :=
  Channel.petz_moment_bound p ρ a B Δ t ht hp hunit hρ htrace hlower hupper
    (fun x y => upper_of_oscillation (hρ x) (hρ y) (htrace x) (htrace y) Δ (hpair x y))

end
end InformationUnification.Oscillation
