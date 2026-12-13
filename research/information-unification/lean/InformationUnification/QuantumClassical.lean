import InformationUnification.QuantumFourier
import InformationUnification.ClassicalSupercritical

/-!
# Actual diagonal quantum embeddings of classical channels

The output matrices are diagonal density matrices. Their actual average,
Holevo information and Petz moments agree with the classical definitions,
including competing priors with zero weights or unused output letters.
Consequently the finite-alphabet supercritical construction gives actual
quantum states at exactly fixed capacity and dimension.
-/

namespace InformationUnification.QuantumClassical

open Matrix Finset Real
open InformationUnification.Capacity InformationUnification.CapacityFractional
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- The actual complex density matrix associated with one stochastic row. -/
def state (W : X → Y → ℝ) (x : X) : Matrix Y Y ℂ :=
  diagonal (fun y => (W x y : ℂ))

omit [Fintype X] [Fintype Y] in
theorem state_posSemidef (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (x : X) :
    (state W x).PosSemidef := by
  apply PosSemidef.diagonal
  intro y
  exact Complex.zero_le_real.mpr (hW x y)

omit [Fintype X] in
theorem state_trace (W : X → Y → ℝ) (hrows : ∀ x, ∑ y, W x y=1) (x : X) :
    (state W x).trace=1 := by
  simp only [state, Matrix.trace_diagonal, ← Complex.ofReal_sum, hrows, Complex.ofReal_one]

omit [Fintype Y] in
/-- The average is the diagonal matrix of the actual output marginal. -/
theorem averageState_eq (p : X → ℝ) (W : X → Y → ℝ) :
    Channel.averageState p (state W)=diagonal (fun y => (outputLaw p W y : ℂ)) := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp [Channel.averageState, state, outputLaw, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul]
  · simp [Channel.averageState, state, hij, Matrix.sum_apply, Matrix.smul_apply]

omit [Fintype Y] [DecidableEq Y] in
theorem outputLaw_nonneg (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hW : ∀ x y, 0 ≤ W x y) (y : Y) :
    0 ≤ outputLaw p W y :=
  sum_nonneg (fun x _ => mul_nonneg (hp x) (hW x y))

omit [Fintype Y] [DecidableEq Y] in
theorem joint_le_outputLaw (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hW : ∀ x y, 0 ≤ W x y) (x : X) (y : Y) :
    p x*W x y ≤ outputLaw p W y := by
  exact single_le_sum (fun z _ => mul_nonneg (hp z) (hW z y)) (mem_univ x)

omit [Fintype Y] in
/-- A strictly positive classical output law gives a faithful actual mixture. -/
theorem averageState_posDef (p : X → ℝ) (W : X → Y → ℝ)
    (hq : ∀ y, 0 < outputLaw p W y) :
    (Channel.averageState p (state W)).PosDef := by
  rw [averageState_eq]
  apply PosDef.diagonal
  intro y
  exact Complex.zero_lt_real.mpr (hq y)

omit [Fintype X] in
theorem state_log (W : X → Y → ℝ) (x : X) :
    CFC.log (state W x)=diagonal (fun y => (log (W x y):ℂ)) :=
  QuantumFourier.cfc_diagonal_real (W x) log

omit [Fintype X] in
theorem state_rpow (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (x : X) (t : ℝ) :
    (state W x)^t=diagonal (fun y => (((W x y)^t:ℝ):ℂ)) := by
  rw [CFC.rpow_eq_cfc_real (state_posSemidef W hW x).nonneg]
  exact QuantumFourier.cfc_diagonal_real (W x) (fun r => r^t)

theorem averageState_log (p : X → ℝ) (W : X → Y → ℝ) :
    CFC.log (Channel.averageState p (state W))=
      diagonal (fun y => (log (outputLaw p W y):ℂ)) := by
  rw [averageState_eq]
  exact QuantumFourier.cfc_diagonal_real (outputLaw p W) log

theorem averageState_rpow (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hW : ∀ x y, 0 ≤ W x y) (t : ℝ) :
    (Channel.averageState p (state W))^t=
      diagonal (fun y => (((outputLaw p W y)^t:ℝ):ℂ)) := by
  rw [averageState_eq]
  have hq : (diagonal (fun y => (outputLaw p W y:ℂ))).PosSemidef := by
    apply PosSemidef.diagonal
    intro y
    exact Complex.zero_le_real.mpr (outputLaw_nonneg p W hp hW y)
  rw [CFC.rpow_eq_cfc_real hq.nonneg]
  exact QuantumFourier.cfc_diagonal_real (outputLaw p W) (fun r => r^t)

theorem row_relativeEntropy (p : X → ℝ) (W : X → Y → ℝ) (x : X) :
    Quantum.relativeEntropy (state W x) (Channel.averageState p (state W))=
      ∑ y, W x y*(log (W x y)-log (outputLaw p W y)) := by
  unfold Quantum.relativeEntropy
  rw [state_log, averageState_log, Matrix.diagonal_sub]
  simp [state, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

/-- Actual Holevo information equals the classical mutual information,
even when the chosen prior leaves some outputs unused. -/
theorem information_eq_mutualInformation (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hW : ∀ x y, 0 ≤ W x y) :
    Channel.information p (state W)=mutualInformation p W := by
  unfold Channel.information mutualInformation
  simp_rw [row_relativeEntropy, mul_sum, ← mul_assoc]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases hp0 : p x=0
  · simp [hp0]
  by_cases hW0 : W x y=0
  · simp [hW0]
  have hq : 0 < outputLaw p W y :=
    (mul_pos (lt_of_le_of_ne (hp x) (Ne.symm hp0))
      (lt_of_le_of_ne (hW x y) (Ne.symm hW0))).trans_le
        (joint_le_outputLaw p W hp hW x y)
  rw [log_div hW0 hq.ne']

/-- Actual matrix real powers give the classical likelihood moment at every
nonnegative order, including zero transition probabilities and singular averages. -/
theorem petzMoment_eq_moment (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hW : ∀ x y, 0 ≤ W x y) (t : ℝ) (ht : 0 ≤ t) :
    Channel.petzMoment p (state W) t=moment p W (outputLaw p W) t := by
  unfold Channel.petzMoment moment
  simp_rw [state_rpow W hW, averageState_rpow p W hp hW,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re,
    mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [Real.div_rpow (hW x y) (outputLaw_nonneg p W hp hW y),
    Real.rpow_add_of_nonneg (hW x y) (by norm_num) ht, Real.rpow_one,
    Real.rpow_neg (outputLaw_nonneg p W hp hW y)]
  ring

/-- Global Shannon optimality transfers to the actual diagonal quantum channel.
All competing probability priors, including boundary priors, are covered. -/
theorem optimizer_preserved (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hW : ∀ x y, 0 ≤ W x y)
    (hopt : ∀ r : X → ℝ, (∀ x, 0 ≤ r x) → (∑ x, r x=1) →
      mutualInformation r W ≤ mutualInformation p W) :
    ∀ r : X → ℝ, (∀ x, 0 ≤ r x) → (∑ x, r x=1) →
      Channel.information r (state W) ≤ Channel.information p (state W) := by
  intro r hr hr1
  rw [information_eq_mutualInformation r W hr hW,
    information_eq_mutualInformation p W hp hW]
  exact hopt r hr hr1

omit [Fintype X] in
theorem state_commute (W : X → Y → ℝ) (x z : X) :
    Commute (state W x) (state W z) := by
  change state W x * state W z = state W z * state W x
  simp [state, Matrix.diagonal_mul_diagonal, mul_comm]

/-- Fixed-dimension quantum moments above order two are unbounded at exactly
fixed Holevo capacity. Both labels and output basis have size `N+1`.
The actual average is faithful and the optimal prior is strictly positive.
The precise capacity range is `0 < C < log N`, not all `C < log (N+1)`. -/
theorem fixed_dimension_unbounded (N : ℕ) [NeZero N] (C t : ℝ)
    (hC : 0 < C) (hupper : C < log N) (ht : 1 < t) (R : ℝ) :
    ∃ (p : Option (Fin N) → ℝ)
      (ρ : Option (Fin N) → Matrix (Option (Fin N)) (Option (Fin N)) ℂ),
      (∀ x, 0 < p x) ∧ (∑ x, p x=1) ∧
      (∀ x, (ρ x).PosSemidef) ∧ (∀ x, (ρ x).trace=1) ∧
      (∀ x z, Commute (ρ x) (ρ z)) ∧
      (Channel.averageState p ρ).PosDef ∧ (Channel.averageState p ρ).trace=1 ∧
      Channel.information p ρ=C ∧
      (∀ r : Option (Fin N) → ℝ, (∀ x, 0 ≤ r x) → (∑ x, r x=1) →
        Channel.information r ρ ≤ C) ∧ R < Channel.petzMoment p ρ t := by
  obtain ⟨p,W,hp,hp1,hW,hrows,hq,hinfo,hopt,hlarge⟩ :=
    ClassicalSupercritical.fixed_alphabet_unbounded (N := N) C t hC hupper ht R
  refine ⟨p,state W,hp,hp1,state_posSemidef W hW,state_trace W hrows,
    state_commute W,averageState_posDef p W hq,
    Channel.averageState_trace p (state W) hp1 (state_trace W hrows),?_,?_,?_⟩
  · exact (information_eq_mutualInformation p W (fun x => (hp x).le) hW).trans hinfo
  · intro r hr hr1
    rw [information_eq_mutualInformation r W hr hW]
    exact hopt r hr hr1
  · rwa [petzMoment_eq_moment p W (fun x => (hp x).le) hW t (by linarith)]

end
end InformationUnification.QuantumClassical
