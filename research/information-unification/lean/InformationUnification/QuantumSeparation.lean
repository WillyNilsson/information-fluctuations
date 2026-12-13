import InformationUnification.QuantumBudgetPSD
import InformationUnification.CapacitySupport
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# An exact binary quantum/classical separation

The two quantum outputs below are rational rank-one density matrices. The
uniform prior is certified to attain their actual Holevo capacity. At this
same capacity, their order-two Petz moment strictly exceeds the order-two
moment of every binary classical capacity-achieving channel.
-/

namespace InformationUnification.QuantumSeparation
set_option backward.isDefEq.respectTransparency false
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

private theorem cfc_projection {P : M₂} (hP : P.IsHermitian)
    (hid : P * P = P) (f : ℝ → ℝ) :
    cfc f P = algebraMap ℝ M₂ (f 0) + (f 1 - f 0) • P := by
  have hp : IsIdempotentElem P := hid
  calc
    cfc f P = cfc (fun x : ℝ => f 0 + (f 1-f 0)*x) P := by
      apply cfc_congr
      intro x hx
      have hh := hp.spectrum_subset ℝ hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
      rcases hh with rfl | rfl <;> ring
    _ = _ := by
      rw [cfc_const_add _ _ P (by fun_prop) hP.isSelfAdjoint,
        cfc_const_mul_id _ P hP.isSelfAdjoint]

private theorem cfc_affine_projection {P : M₂} (hP : P.IsHermitian)
    (hid : P * P = P) (a b : ℝ) (f : ℝ → ℝ) :
    cfc f (algebraMap ℝ M₂ b + (a-b) • P) =
      algebraMap ℝ M₂ (f b) + (f a-f b) • P := by
  have haff : cfc (fun x : ℝ => b+(a-b)*x) P =
      algebraMap ℝ M₂ b + (a-b) • P := by
    rw [cfc_const_add _ _ P (by fun_prop) hP.isSelfAdjoint,
      cfc_const_mul_id _ P hP.isSelfAdjoint]
  rw [← haff, ← cfc_comp f (fun x : ℝ => b+(a-b)*x) P hP.isSelfAdjoint
    ((P.finite_real_spectrum.image _).continuousOn _) (by fun_prop)]
  rw [cfc_projection hP hid]
  simp

/-- Uniform input distribution. -/
def prior : Fin 2 → ℝ := fun _ => 1/2

/-- Two rational pure states, with equal diagonals and opposite coherence. -/
def state : Fin 2 → M₂ :=
  ![![![16/17, 4/17], ![4/17, 1/17]],
    ![![16/17, -4/17], ![-4/17, 1/17]]]

/-- Their actual average state. -/
def average : M₂ := ![![16/17, 0], ![0, 1/17]]

/-- Capacity in natural units. -/
def capacity : ℝ := log 17 - (16/17)*log 16

theorem prior_nonneg : ∀ x, 0 ≤ prior x := by intro x; norm_num [prior]
theorem prior_sum : ∑ x, prior x = 1 := by norm_num [prior, Fin.sum_univ_succ]

theorem state_hermitian (x : Fin 2) : (state x).IsHermitian := by
  change (state x).conjTranspose = state x
  ext i j
  change star (state x j i) = state x i j
  fin_cases x <;> fin_cases i <;> fin_cases j <;> norm_num [state]

theorem state_idempotent (x : Fin 2) : state x * state x = state x := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases x <;> fin_cases i <;> fin_cases j <;>
    norm_num [state, Fin.sum_univ_succ]

theorem state_posSemidef (x : Fin 2) : (state x).PosSemidef := by
  have hh := posSemidef_conjTranspose_mul_self (state x)
  rw [(state_hermitian x).eq, state_idempotent] at hh
  exact hh

theorem state_trace (x : Fin 2) : (state x).trace = 1 := by
  fin_cases x <;> norm_num [state, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]

theorem actual_average : Channel.averageState prior state = average := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Channel.averageState, prior, state, average, Fin.sum_univ_succ]

theorem average_posDef : average.PosDef := by
  have he : average = diagonal (![16/17, 1/17] : Fin 2 → ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [average, diagonal]
  rw [he]
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num [Complex.le_def, Complex.lt_def]

theorem state_log_zero (x : Fin 2) : CFC.log (state x) = 0 := by
  unfold CFC.log
  rw [cfc_projection (state_hermitian x) (state_idempotent x)]
  simp

private def firstProjection : M₂ := ![![1,0], ![0,0]]

private theorem firstProjection_hermitian : firstProjection.IsHermitian := by
  change firstProjection.conjTranspose = firstProjection
  ext i j
  change star (firstProjection j i) = firstProjection i j
  fin_cases i <;> fin_cases j <;> norm_num [firstProjection]

private theorem firstProjection_idempotent : firstProjection*firstProjection=firstProjection := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> norm_num [firstProjection, Fin.sum_univ_succ]

private theorem average_affine : average =
    algebraMap ℝ M₂ (1/17) + ((16/17:ℝ)-(1/17:ℝ)) • firstProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [average, firstProjection, Matrix.algebraMap_eq_diagonal, diagonal]

theorem average_cfc (f : ℝ → ℝ) : cfc f average =
    ![![(f (16/17):ℂ), 0], ![0, (f (1/17):ℂ)]] := by
  rw [average_affine, cfc_affine_projection firstProjection_hermitian
    firstProjection_idempotent]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [firstProjection, Matrix.algebraMap_eq_diagonal, diagonal]

theorem row_relativeEntropy (x : Fin 2) :
    Quantum.relativeEntropy (state x) average = capacity := by
  unfold Quantum.relativeEntropy
  rw [state_log_zero]
  change (state x * (0-cfc Real.log average)).trace.re = capacity
  rw [average_cfc]
  have h16 : log (16/17:ℝ) = log 16-log 17 := log_div (by norm_num) (by norm_num)
  fin_cases x <;>
    simp [state, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ,
      Complex.mul_re, Complex.log_re, capacity, h16] <;> ring

theorem capacity_attained : Channel.information prior state = capacity ∧
    ∀ p : Fin 2 → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x = 1) →
      Channel.information p state ≤ Channel.information prior state := by
  apply QuantumBudgetPSD.balanced_maximizes_information prior state capacity
    prior_nonneg prior_sum state_posSemidef state_trace
  · rw [actual_average]
    exact average_posDef
  · intro x
    rw [actual_average]
    exact row_relativeEntropy x

theorem average_inverse_power : average^(-1:ℝ) = ![![(17/16:ℂ),0], ![0,17]] := by
  rw [CFC.rpow_eq_cfc_real average_posDef.posSemidef.nonneg, average_cfc]
  norm_num [Real.rpow_neg_one]

theorem orderTwo_moment : Channel.petzMoment prior state 1 = 2 := by
  unfold Channel.petzMoment
  rw [actual_average]
  have hs (x : Fin 2) : (state x)^(1+(1:ℝ)) = state x := by
    calc
      _ = (state x)^(2:ℕ) := by
        convert CFC.rpow_natCast (state x) 2 (state_posSemidef x).nonneg using 1
        norm_num
      _ = state x := by rw [pow_two, state_idempotent]
  simp_rw [hs]
  rw [average_inverse_power]
  norm_num [prior, state, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem capacity_split : capacity = log (17/16:ℝ) + (1/17)*log 16 := by
  rw [log_div (by norm_num) (by norm_num)]
  unfold capacity
  ring

theorem capacity_pos : 0 < capacity := by
  rw [capacity_split]
  have h₁ : 0 < log (17/16:ℝ) := log_pos (by norm_num)
  have h₂ : 0 < log (16:ℝ) := log_pos (by norm_num)
  positivity

/-- A purely rational comparison certifies that the capacity is below the
classical order-two threshold. No numerical evaluation of logarithms is used. -/
theorem capacity_lt_binary_threshold : capacity < 2*log 2-1 := by
  have h₂ : (2/3:ℝ) < log 2 := by
    have hh := lt_log_one_add_of_pos (show (0:ℝ)<1 by norm_num)
    norm_num at hh
    exact hh
  have h₁ : log (17/16:ℝ) < 1/16 := by
    have hh := log_lt_sub_one_of_pos (show (0:ℝ)<17/16 by norm_num)
      (show (17/16:ℝ)≠1 by norm_num)
    norm_num at hh
    exact hh
  have h16 : log (16:ℝ) = 4*log 2 := by
    have hh := log_pow (2:ℝ) 4
    norm_num at hh
    exact hh
  rw [capacity_split, h16]
  linarith

/-- The strict comparison holds whenever the smaller classical alphabet
has two elements, including arbitrary zero probabilities and unused symbols. -/
theorem classical_orderTwo_lt_quantum_of_min_card_two
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hunit : ∑ i, p i = 1)
    (hW : ∀ i j, 0 ≤ W i j) (hrows : ∀ i, ∑ j, W i j = 1)
    (hopt : ∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i = 1) →
      Capacity.mutualInformation r W ≤ Capacity.mutualInformation p W)
    (hcard : min (Fintype.card X) (Fintype.card Y) = 2)
    (hsame : Capacity.mutualInformation p W = capacity) :
    Capacity.orderTwoMoment p W (Capacity.outputLaw p W) <
      Channel.petzMoment prior state 1 := by
  have hc : 0 < Capacity.mutualInformation p W := by rw [hsame]; exact capacity_pos
  have hb := CapacitySupport.capacity_envelope_of_optimizer p W hp hunit hW hrows hopt hc
  rw [hsame, hcard] at hb
  norm_num [Extensions.Dispersion.phi] at hb
  have hd : 0 < 2*log (2:ℝ)-1 := capacity_pos.trans capacity_lt_binary_threshold
  have hr : capacity/(2*log (2:ℝ)-1)<1 :=
    (div_lt_one hd).mpr capacity_lt_binary_threshold
  rw [show 2*log (2:ℝ)-2+1=2*log (2:ℝ)-1 by ring] at hb
  rw [div_eq_mul_inv] at hr
  rw [orderTwo_moment]
  linarith

/-- In particular, every binary-input/binary-output classical channel at
its actual capacity has a strictly smaller moment at this same capacity. -/
theorem classical_orderTwo_lt_quantum (p : Fin 2 → ℝ) (W : Fin 2 → Fin 2 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hunit : ∑ i, p i = 1)
    (hW : ∀ i j, 0 ≤ W i j) (hrows : ∀ i, ∑ j, W i j = 1)
    (hopt : ∀ r : Fin 2 → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i = 1) →
      Capacity.mutualInformation r W ≤ Capacity.mutualInformation p W)
    (hsame : Capacity.mutualInformation p W = capacity) :
    Capacity.orderTwoMoment p W (Capacity.outputLaw p W) <
      Channel.petzMoment prior state 1 :=
  classical_orderTwo_lt_quantum_of_min_card_two p W hp hunit hW hrows hopt
    (by norm_num) hsame

end
end InformationUnification.QuantumSeparation
