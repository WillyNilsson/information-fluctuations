import InformationUnification.QuantumBudgetPSD

namespace InformationUnification.QuantumDimension
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem trace_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_comm, ← mul_assoc]
  simp

/-- The generalized inverse is zero on the kernel. Its support trace is at
most the dimension, so no support-deletion hypothesis is needed here. -/
theorem trace_support_le_dimension {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    (σ * σ^(-1 : ℝ)).trace.re ≤ Fintype.card n := by
  have hid : cfc (fun x : ℝ => x) σ = σ := cfc_id ℝ σ hσ.isHermitian.isSelfAdjoint
  have hp : σ * σ^(-1 : ℝ) = cfc (fun x : ℝ => x * x^(-1 : ℝ)) σ := by
    rw [cfc_mul _ _ σ (σ.finite_real_spectrum.continuousOn _)
      (σ.finite_real_spectrum.continuousOn _), hid, CFC.rpow_eq_cfc_real hσ.nonneg]
  rw [hp, trace_cfc hσ.isHermitian]
  calc
    _ ≤ ∑ _ : n, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [Real.rpow_neg_one]
      by_cases hz : hσ.isHermitian.eigenvalues i = 0
      · simp [hz]
      · rw [mul_inv_cancel₀ hz]
    _ = _ := by simp

theorem second_moment_le_linear {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (htrace : ρ.trace = 1) :
    (ρ^(2 : ℝ) * σ^(-1 : ℝ)).trace.re ≤ (ρ * σ^(-1 : ℝ)).trace.re := by
  conv_rhs => rw [show ρ = ρ^(1 : ℝ) from (CFC.rpow_one ρ hρ.nonneg).symm]
  rw [CFC.rpow_eq_cfc_real hρ.nonneg, CFC.rpow_eq_cfc_real hσ.nonneg,
    CFC.rpow_eq_cfc_real hρ.nonneg]
  rw [Quantum.trace_cfc_product hρ.isHermitian hσ.isHermitian,
    Quantum.trace_cfc_product hρ.isHermitian hσ.isHermitian]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (Quantum.overlap_nonneg _ _ _ _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hσ.eigenvalues_nonneg j) _)
  rw [Real.rpow_two, Real.rpow_one]
  have hl := QuantumBudgetPSD.eigenvalue_le_one hρ htrace i
  have hn := hρ.eigenvalues_nonneg i
  nlinarith

variable {X : Type*} [Fintype X]

/-- Unconditional finite-dimensional order-two bound: output states and
their actual average may be singular, and arbitrary nonnegative priors
are allowed. Matrix negative powers use the generalized inverse. -/
theorem ensemble_orderTwo_le_dimension (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hρ : ∀ x, (ρ x).PosSemidef)
    (htrace : ∀ x, (ρ x).trace = 1) :
    Channel.petzMoment p ρ 1 ≤ Fintype.card n := by
  let σ := Channel.averageState p ρ
  have hσ := QuantumBudgetPSD.averageState_posSemidef p ρ hp hρ
  have hh := sum_le_sum (s := (univ : Finset X)) (fun x _ =>
    mul_le_mul_of_nonneg_left (second_moment_le_linear (hρ x) hσ (htrace x)) (hp x))
  have hsum : (∑ x, p x * (ρ x * σ^(-1 : ℝ)).trace.re) =
      (σ * σ^(-1 : ℝ)).trace.re := (Channel.trace_average_mul p ρ _).symm
  rw [hsum] at hh
  have hout := hh.trans (trace_support_le_dimension hσ)
  norm_num only [Channel.petzMoment, show (1 : ℝ) + 1 = 2 by norm_num]
  simpa only [σ] using hout

end
end InformationUnification.QuantumDimension
