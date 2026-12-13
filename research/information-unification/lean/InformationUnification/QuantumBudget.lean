import InformationUnification.Channel
import InformationUnification.InformationBudget
import Mathlib.Analysis.Matrix.Spectrum

namespace InformationUnification.QuantumBudget
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem eigenvalue_le_one {ρ : Matrix n n ℂ} (hρ : ρ.PosDef)
    (htrace : ρ.trace = 1) (i : n) : hρ.isHermitian.eigenvalues i ≤ 1 := by
  have he := hρ.isHermitian.trace_eq_sum_eigenvalues
  have hs : (∑ j, hρ.isHermitian.eigenvalues j) = 1 := by
    have hh := congrArg Complex.re he
    simpa [htrace] using hh.symm
  rw [← hs]
  exact single_le_sum (fun j _ => (hρ.eigenvalues_pos j).le) (mem_univ i)

theorem trace_rpow_product {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (a b : ℝ) :
    (ρ^a * σ^b).trace.re = ∑ i, ∑ j,
      (hρ.isHermitian.eigenvalues i)^a * (hσ.isHermitian.eigenvalues j)^b *
        Quantum.overlap hρ.isHermitian hσ.isHermitian i j := by
  rw [CFC.rpow_eq_cfc_real hρ.posSemidef.nonneg,
    CFC.rpow_eq_cfc_real hσ.posSemidef.nonneg]
  exact Quantum.trace_cfc_product hρ.isHermitian hσ.isHermitian _ _

theorem second_moment_le_linear {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (htrace : ρ.trace = 1) :
    (ρ^(2 : ℝ) * σ^(-1 : ℝ)).trace.re ≤ (ρ * σ^(-1 : ℝ)).trace.re := by
  have hlin : ρ = ρ^(1 : ℝ) := (CFC.rpow_one ρ hρ.posSemidef.nonneg).symm
  conv_rhs => rw [hlin]
  rw [trace_rpow_product hρ hσ, trace_rpow_product hρ hσ]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (Quantum.overlap_nonneg _ _ _ _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hσ.eigenvalues_pos j).le _)
  rw [Real.rpow_two, Real.rpow_one]
  have hl := eigenvalue_le_one hρ htrace i
  have hn := (hρ.eigenvalues_pos i).le
  nlinarith

variable {X : Type*} [Fintype X]

/-- Every faithful finite quantum ensemble has order-two Petz moment at
most its Hilbert-space dimension, for every input prior. -/
theorem ensemble_orderTwo_le_dimension (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosDef) (htrace : ∀ x, (ρ x).trace = 1) :
    Channel.petzMoment p ρ 1 ≤ Fintype.card n := by
  let σ := Channel.averageState p ρ
  have hσ := Channel.averageState_posDef p ρ hp hunit hρ
  have hh := sum_le_sum (s := (univ : Finset X)) (fun x _ =>
    mul_le_mul_of_nonneg_left (second_moment_le_linear (hρ x) hσ (htrace x)) (hp x))
  have hsum : (∑ x, p x * (ρ x * σ^(-1 : ℝ)).trace.re) =
      (σ * σ^(-1 : ℝ)).trace.re := (Channel.trace_average_mul p ρ _).symm
  have hid : σ * σ^(-1 : ℝ) = 1 := by
    calc
      _ = σ^(1 : ℝ) * σ^(-1 : ℝ) := by rw [CFC.rpow_one σ hσ.posSemidef.nonneg]
      _ = σ^((1 : ℝ) + -1) := (CFC.rpow_add hσ.isStrictlyPositive.isUnit).symm
      _ = 1 := by norm_num [CFC.rpow_zero σ hσ.posSemidef.nonneg]
  rw [hsum, hid] at hh
  norm_num only [Channel.petzMoment, show (1 : ℝ) + 1 = 2 by norm_num]
  simpa [σ] using hh

/-- The quantum ensemble is represented by an actual finite likelihood law,
including its information and every nonnegative-order Petz moment. The
representation is auxiliary and is not asserted to be a measurement. -/
theorem ensemble_likelihood_representation (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosDef) (htrace : ∀ x, (ρ x).trace = 1) :
    ∃ q r : X × (n × n) → ℝ,
      InformationBudget.LikelihoodLaw q r ∧
      InformationBudget.information q r = Channel.information p ρ ∧
      (∀ t : ℝ, InformationBudget.moment q r t = Channel.petzMoment p ρ t) ∧
      InformationBudget.orderTwo q r ≤ Fintype.card n := by
  let σ := Channel.averageState p ρ
  have hσ := Channel.averageState_posDef p ρ hp hunit hρ
  have hσtrace := Channel.averageState_trace p ρ hunit htrace
  let H : X → Matrix n n ℂ := fun x => CFC.log (ρ x)
  let K : Matrix n n ℂ := CFC.log σ
  have hH : ∀ x, (H x).IsHermitian := fun _ => IsSelfAdjoint.log.isHermitian
  have hK : K.IsHermitian := IsSelfAdjoint.log.isHermitian
  have heH : ∀ x, NormedSpace.exp (H x) = ρ x := fun x => CFC.exp_log _ (hρ x).isStrictlyPositive
  have heK : NormedSpace.exp K = σ := CFC.exp_log _ hσ.isStrictlyPositive
  let w : X × (n × n) → ℝ := fun z => p z.1 * Quantum.spectralWeight (hH z.1) hK z.2
  let U : X × (n × n) → ℝ := fun z => Quantum.spectralValue (hH z.1) hK z.2
  have hw : ∀ z, 0 ≤ w z := fun z => mul_nonneg (hp z.1) (Quantum.spectralWeight_nonneg _ _ _)
  have hw1 : ∑ z, w z = 1 := by
    change (∑ z : X × (n × n), p z.1 * Quantum.spectralWeight (hH z.1) hK z.2) = 1
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ x, p x := by
        apply sum_congr rfl
        intro x _
        dsimp only
        rw [← mul_sum, Quantum.spectralWeight_sum (hH x) hK, heH x, htrace x]
        simp
      _ = 1 := hunit
  have hn : ∑ z, w z * exp (-U z) = 1 := by
    simp only [w, U]
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ x, p x := by
        apply sum_congr rfl
        intro x _
        simp only [mul_assoc, ← mul_sum]
        rw [Quantum.spectral_likelihood_normalization (hH x) hK, heK]
        change p x * (Channel.averageState p ρ).trace.re = p x
        rw [hσtrace]
        simp
      _ = 1 := hunit
  let q := fun z => w z * exp (-U z)
  let r := fun z => exp (U z)
  have hlaw : InformationBudget.LikelihoodLaw q r :=
    InformationBudget.likelihoodLaw_of_logLikelihood w U hw hw1 hn
  have hD : InformationBudget.information q r = Channel.information p ρ := by
    rw [InformationBudget.logLikelihood_information w U hw1 hn]
    simp only [w, U]
    rw [Fintype.sum_prod_type]
    unfold Channel.information
    apply sum_congr rfl
    intro x _
    simp only [mul_assoc, ← mul_sum]
    rw [Quantum.spectral_first_moment (hH x) hK, heH x]
    rfl
  have hM : ∀ t : ℝ, InformationBudget.moment q r t = Channel.petzMoment p ρ t := by
    intro t
    have hpz (z : X × (n × n)) : q z * r z * (r z)^t = w z * exp (t * U z) := by
      dsimp [q, r]
      rw [mul_assoc (w z), ← exp_add]
      simp only [neg_add_cancel, exp_zero, mul_one, ← exp_mul]
      rw [mul_comm (U z)]
    unfold InformationBudget.moment
    simp_rw [hpz]
    rw [Fintype.sum_prod_type]
    unfold Channel.petzMoment
    apply sum_congr rfl
    intro x _
    rw [show (ρ x) = NormedSpace.exp (H x) from (heH x).symm,
      show Channel.averageState p ρ = NormedSpace.exp K from heK.symm,
      Quantum.petz_moment_eq_spectral (hH x) hK]
    simp only [w, U, mul_assoc, mul_sum]
  refine ⟨q,r,hlaw,hD,hM,?_⟩
  have he : InformationBudget.orderTwo q r = InformationBudget.moment q r 1 := by
    unfold InformationBudget.orderTwo InformationBudget.moment
    simp only [Real.rpow_one]
    apply sum_congr rfl
    intro z _
    ring
  rw [he, hM 1]
  exact ensemble_orderTwo_le_dimension p ρ hp hunit hρ htrace

/-- A fully quantum finite bound from dimension and actual Holevo
information. This is valid for every prior, without row balance or a
capacity-optimality assumption. -/
theorem ensemble_fractional_moment_bound (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosDef) (htrace : ∀ x, (ρ x).trace = 1)
    {t k : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hk : 1 < k) :
    Channel.petzMoment p ρ t ≤ (exp k)^t +
      (Channel.information p ρ / (k-1))^(1-t) * (Fintype.card n : ℝ)^t := by
  obtain ⟨q,r,hlaw,hD,hM,hsecond⟩ := ensemble_likelihood_representation p ρ hp hunit hρ htrace
  have hh := InformationBudget.fractional_moment_bound hlaw ht ht1 hk hsecond
  rwa [hD, hM] at hh

end
end InformationUnification.QuantumBudget
