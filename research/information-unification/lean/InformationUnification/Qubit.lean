import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Actual two-by-two positive states and their CFC matrix logarithms.
This module uses Mathlib's spectral functional calculus, not assumed matrix-log
identities. Real symmetric density matrices form the explicit witness family.
-/
namespace InformationUnification.Qubit
set_option backward.isDefEq.respectTransparency false
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder
noncomputable section

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

def pauli (c s : ℝ) : M₂ := ![![c, s], ![s, -c]]

theorem pauli_selfAdjoint (c s : ℝ) : IsSelfAdjoint (pauli c s) := by
  change (pauli c s).conjTranspose = pauli c s
  ext i j
  change star (pauli c s j i) = pauli c s i j
  fin_cases i <;> fin_cases j <;> simp [pauli]

theorem pauli_square (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    pauli c s * pauli c s = (1 : M₂) := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Fin.sum_univ_succ] <;> nlinarith

theorem pauli_trace (c s : ℝ) : Matrix.trace (pauli c s) = 0 := by
  simp [Matrix.trace, Matrix.diag, pauli, Fin.sum_univ_succ]

theorem pauli_spectrum (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    spectrum ℝ (pauli c s) = {-1, 1} := by
  ext x
  simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hd : (algebraMap ℝ M₂ x - pauli c s).det = x ^ 2 - 1 := by
    rw [Matrix.det_fin_two]
    change (x - c) * (x - (-c)) - (0 - s) * (0 - s) = x ^ 2 - 1
    nlinarith
  rw [hd]
  constructor
  · intro hx
    have hh : (x + 1) * (x - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with hl | hr
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

theorem exp_affine_pauli (c s α β : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    NormedSpace.exp (algebraMap ℝ M₂ α + β • pauli c s) =
      algebraMap ℝ M₂ ((Real.exp (α + β) + Real.exp (α - β)) / 2) +
      ((Real.exp (α + β) - Real.exp (α - β)) / 2) • pauli c s := by
  have hQ := pauli_selfAdjoint c s
  have hA : IsSelfAdjoint (algebraMap ℝ M₂ α + β • pauli c s) :=
    (IsSelfAdjoint.algebraMap M₂ (IsSelfAdjoint.all α)).add
      ((IsSelfAdjoint.all β).smul hQ)
  have haff : cfc (fun x : ℝ => α + β * x) (pauli c s) =
      algebraMap ℝ M₂ α + β • pauli c s := by
    rw [cfc_const_add α (fun x : ℝ => β * x) (pauli c s) (by fun_prop) hQ,
      cfc_const_mul_id β (pauli c s) hQ]
  rw [← CFC.real_exp_eq_normedSpace_exp hA, ← haff,
    ← cfc_comp Real.exp (fun x : ℝ => α + β * x) (pauli c s) hQ]
  have hlin : cfc (fun x : ℝ => Real.exp (α + β * x)) (pauli c s) =
      cfc (fun x : ℝ => (Real.exp (α + β) + Real.exp (α - β)) / 2 +
        ((Real.exp (α + β) - Real.exp (α - β)) / 2) * x) (pauli c s) := by
    apply cfc_congr
    intro x hx
    rw [pauli_spectrum c s h] at hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · simp only [mul_neg_one, sub_eq_add_neg]
      ring
    · simp only [mul_one]
      ring
  simp only [Function.comp_def]
  rw [hlin, cfc_const_add _ _ (pauli c s) (by fun_prop) hQ,
    cfc_const_mul_id _ (pauli c s) hQ]

theorem affine_pauli_spectrum (c s α β : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    spectrum ℝ (algebraMap ℝ M₂ α + β • pauli c s) = {α - β, α + β} := by
  have hQ := pauli_selfAdjoint c s
  have haff : cfc (fun x : ℝ => α + β * x) (pauli c s) =
      algebraMap ℝ M₂ α + β • pauli c s := by
    rw [cfc_const_add α (fun x : ℝ => β * x) (pauli c s) (by fun_prop) hQ,
      cfc_const_mul_id β (pauli c s) hQ]
  have hs := cfc_map_spectrum (f := fun x : ℝ => α + β * x)
    (a := pauli c s) hQ (by fun_prop)
  rw [haff, pauli_spectrum c s h] at hs
  simpa only [Set.image_insert_eq, Set.image_singleton, mul_neg_one, mul_one,
    sub_eq_add_neg] using hs

def logCenter (B : ℝ) : ℝ := B / 2 - Real.log (1 + Real.exp B)

def polarization (B : ℝ) : ℝ := (Real.exp B - 1) / (1 + Real.exp B)

def logState (B c s : ℝ) : M₂ :=
  algebraMap ℝ M₂ (logCenter B) + (B / 2) • pauli c s

def state (B c s : ℝ) : M₂ := NormedSpace.exp (logState B c s)

theorem logState_selfAdjoint (B c s : ℝ) : IsSelfAdjoint (logState B c s) := by
  have hQ := pauli_selfAdjoint c s
  unfold logState
  exact (IsSelfAdjoint.algebraMap M₂ (IsSelfAdjoint.all (logCenter B))).add
    ((IsSelfAdjoint.all (B / 2)).smul hQ)

theorem state_log (B c s : ℝ) : CFC.log (state B c s) = logState B c s := by
  exact CFC.log_exp _ (logState_selfAdjoint B c s)

theorem state_posDef (B c s : ℝ) : (state B c s).PosDef := by
  have hn : 0 ≤ state B c s := (logState_selfAdjoint B c s).exp_nonneg
  exact hn.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)

theorem state_explicit (B c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    state B c s = algebraMap ℝ M₂ (1 / 2) + (polarization B / 2) • pauli c s := by
  unfold state logState
  rw [exp_affine_pauli c s _ _ h]
  have hd : 0 < 1 + Real.exp B := by positivity
  have hp : Real.exp (logCenter B + B / 2) = Real.exp B / (1 + Real.exp B) := by
    rw [show logCenter B + B / 2 = B - Real.log (1 + Real.exp B) by unfold logCenter; ring]
    rw [Real.exp_sub, Real.exp_log hd]
  have hm : Real.exp (logCenter B - B / 2) = 1 / (1 + Real.exp B) := by
    rw [show logCenter B - B / 2 = -Real.log (1 + Real.exp B) by unfold logCenter; ring]
    rw [Real.exp_neg, Real.exp_log hd]
    simp
  rw [hp, hm]
  congr 1
  · congr 1
    field_simp
    ring
  · unfold polarization
    congr 1
    ring

theorem state_entries (B c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    state B c s = ![![(1 + polarization B * c) / 2, polarization B * s / 2],
      ![polarization B * s / 2, (1 - polarization B * c) / 2]] := by
  rw [state_explicit B c s h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.algebraMap_matrix_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem state_trace (B c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    Matrix.trace (state B c s) = 1 := by
  rw [state_entries B c s h]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ]
  ring

theorem log_difference (B c s : ℝ) :
    CFC.log (state B c s) - CFC.log (state B c (-s)) = (B * s) • pauli 0 1 := by
  rw [state_log, state_log]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [logState, pauli, Matrix.algebraMap_matrix_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem state_log_spectrum (B c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    spectrum ℝ (CFC.log (state B c s)) = {logCenter B - B / 2, logCenter B + B / 2} := by
  rw [state_log]
  exact affine_pauli_spectrum c s (logCenter B) (B / 2) h

theorem log_difference_spectrum (B c s : ℝ) :
    spectrum ℝ (CFC.log (state B c s) - CFC.log (state B c (-s))) = {-(B*s), B*s} := by
  rw [log_difference]
  simpa using affine_pauli_spectrum 0 1 0 (B*s) (by norm_num)

def relativeEntropy (ρ σ : M₂) : ℝ :=
  Matrix.trace (ρ * (CFC.log ρ - CFC.log σ))

def relativeVariance (ρ σ : M₂) : ℝ :=
  Matrix.trace (ρ * ((CFC.log ρ - CFC.log σ) -
    algebraMap ℝ M₂ (relativeEntropy ρ σ)) ^ 2)

theorem state_relativeEntropy (B c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    relativeEntropy (state B c s) (state B c (-s)) = polarization B * B * s ^ 2 := by
  unfold relativeEntropy
  rw [log_difference, state_entries B c s h]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ,
    Matrix.smul_apply, smul_eq_mul, pauli]
  ring

theorem state_relativeVariance (B c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    relativeVariance (state B c s) (state B c (-s)) =
      (B * s) ^ 2 - (polarization B * B * s ^ 2) ^ 2 := by
  unfold relativeVariance
  rw [log_difference, state_relativeEntropy B c s h, state_entries B c s h]
  simp [Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply, Fin.sum_univ_succ,
    Matrix.algebraMap_matrix_apply, Matrix.smul_apply, smul_eq_mul, pauli]
  ring

end
end InformationUnification.Qubit
