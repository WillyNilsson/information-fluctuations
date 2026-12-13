import InformationUnification.FrontierDilutionBoundary
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Actual normalized-state / exceptional-block frontier equivalence

The equivalence is stated through all strict real thresholds, avoiding a
supremum indexed by a universe of matrix types. Matrix reindexing transports
the growing dilution spaces to ordinary Fin-indexed complex matrices.
-/

namespace InformationUnification.FrontierDilution

open Matrix Finset Real Filter
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

section Transport

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

abbrev transport (e : n ≃ m) : Matrix n n ℂ ≃ₐ[ℝ] Matrix m m ℂ :=
  Matrix.reindexAlgEquiv ℝ ℂ e

theorem transport_trace (e : n ≃ m) (A : Matrix n n ℂ) :
    (transport e A).trace=A.trace := by
  change (A.submatrix e.symm e.symm).trace=A.trace
  unfold Matrix.trace Matrix.diag
  exact e.symm.sum_comp (fun i => A i i)

theorem transport_posDef (e : n ≃ m) {A : Matrix n n ℂ} (hA : A.PosDef) :
    (transport e A).PosDef := by
  exact hA.submatrix e.symm.injective

theorem transport_mono (e : n ≃ m) {A B : Matrix n n ℂ} (h : A ≤ B) :
    transport e A ≤ transport e B := by
  have hh := ((sub_nonneg.mpr h).posSemidef.submatrix e.symm).nonneg
  change 0 ≤ transport e (B-A) at hh
  rw [map_sub] at hh
  exact sub_nonneg.mp hh

theorem transport_exp (e : n ≃ m) (A : Matrix n n ℂ) :
    transport e (NormedSpace.exp A) = NormedSpace.exp (transport e A) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (transport e)
    (transport e).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional A

theorem transport_log (e : n ≃ m) {A : Matrix n n ℂ} (hA : A.PosDef) :
    CFC.log (transport e A) = transport e (CFC.log A) := by
  have hh : (transport e (CFC.log A)).IsHermitian :=
    (show (CFC.log A).IsHermitian from IsSelfAdjoint.log.isHermitian).submatrix e.symm
  calc
    _ = CFC.log (transport e (NormedSpace.exp (CFC.log A))) := by
      rw [CFC.exp_log A hA.isStrictlyPositive]
    _ = CFC.log (NormedSpace.exp (transport e (CFC.log A))) := by rw [transport_exp]
    _ = _ := CFC.log_exp _ hh.isSelfAdjoint

theorem transport_relativeEntropy (e : n ≃ m) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Quantum.relativeEntropy (transport e ρ) (transport e σ) = Quantum.relativeEntropy ρ σ := by
  unfold Quantum.relativeEntropy
  rw [transport_log e hρ,transport_log e hσ,← map_sub,← map_mul,transport_trace]

theorem transport_relativeVariance (e : n ≃ m) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Quantum.relativeVariance (transport e ρ) (transport e σ) = Quantum.relativeVariance ρ σ := by
  unfold Quantum.relativeVariance
  rw [transport_log e hρ,transport_log e hσ,← map_sub,← map_pow,← map_mul,transport_trace,
    transport_relativeEntropy e hρ hσ]

theorem transport_admissible (e : n ≃ m) {ρ σ : Matrix n n ℂ} {B Δ : ℝ}
    (h : PhysicalSharpness.AdmissiblePair ρ σ B Δ) :
    PhysicalSharpness.AdmissiblePair (transport e ρ) (transport e σ) B Δ := by
  obtain ⟨hρ,hσ,htρ,htσ,⟨a,hlo,hhi⟩,⟨c,hLlo,hLhi⟩⟩ := h
  refine ⟨transport_posDef e hρ,transport_posDef e hσ,
    (transport_trace e ρ).trans htρ,(transport_trace e σ).trans htσ,?_,?_⟩
  · refine ⟨a,?_,?_⟩
    · rw [transport_log e hρ,← (transport e).commutes a]
      exact transport_mono e hlo
    · rw [transport_log e hρ,← (transport e).commutes (a+B)]
      exact transport_mono e hhi
  · refine ⟨c,?_,?_⟩
    · rw [transport_log e hρ,transport_log e hσ,← map_sub,← (transport e).commutes c]
      exact transport_mono e hLlo
    · rw [transport_log e hρ,transport_log e hσ,← map_sub,← (transport e).commutes (c+Δ)]
      exact transport_mono e hLhi

end Transport

def ExceptionalAdmissible {n : Type*} [Fintype n] [DecidableEq n]
    (ω L : Matrix n n ℂ) (B Δ : ℝ) : Prop :=
  ω.PosDef ∧ ω.trace=1 ∧ L.IsHermitian ∧ L ≠ 0 ∧
    PhysicalSharpness.HasBackgroundBound ω B ∧
    ∃ c : ℝ, c ≤ 0 ∧ 0 ≤ c+Δ ∧
      algebraMap ℝ (Matrix n n ℂ) c ≤ L ∧ L ≤ algebraMap ℝ (Matrix n n ℂ) (c+Δ)

theorem state_denominator {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hσ : σ.PosDef) (htρ : ρ.trace=1) (htσ : σ.trace=1) :
    FrontierBlocks.denominator ρ (CFC.log ρ-CFC.log σ) = Quantum.relativeEntropy ρ σ := by
  simp only [FrontierBlocks.denominator,sub_sub_cancel,CFC.exp_log σ hσ.isStrictlyPositive,
    htρ,htσ,Complex.one_re,add_sub_cancel_right,Quantum.relativeEntropy]

theorem state_block_quotient {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hσ : σ.PosDef) (htρ : ρ.trace=1) (htσ : σ.trace=1)
    (hD : 0 < Quantum.relativeEntropy ρ σ) :
    FrontierBlocks.quotient ρ (CFC.log ρ-CFC.log σ) =
      Quantum.relativeVariance ρ σ/Quantum.relativeEntropy ρ σ+Quantum.relativeEntropy ρ σ := by
  rw [FrontierBlocks.quotient,state_denominator hσ htρ htσ]
  unfold FrontierBlocks.numerator Quantum.relativeVariance
  field_simp [hD.ne']
  ring

/-- Every admissible normalized pair of positive entropy determines an
exceptional block with a strictly larger quotient. -/
theorem state_to_exceptional {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} {B Δ : ℝ} (h : PhysicalSharpness.AdmissiblePair ρ σ B Δ)
    (hD : 0 < Quantum.relativeEntropy ρ σ) :
    ExceptionalAdmissible ρ (CFC.log ρ-CFC.log σ) B Δ ∧
      Quantum.relativeVariance ρ σ/Quantum.relativeEntropy ρ σ <
        FrontierBlocks.quotient ρ (CFC.log ρ-CFC.log σ) := by
  obtain ⟨hρ,hσ,htρ,htσ,hback,c,hlo,hhi⟩ := h
  have hL : (CFC.log ρ-CFC.log σ).IsHermitian :=
    IsSelfAdjoint.log.isHermitian.sub IsSelfAdjoint.log.isHermitian
  have hne : CFC.log ρ-CFC.log σ ≠ 0 := by
    intro hz
    have hh : Quantum.relativeEntropy ρ σ=0 := by simp [Quantum.relativeEntropy,hz]
    linarith
  have hc := Oscillation.log_contrast_interval_contains_zero hρ hσ htρ htσ c Δ hlo hhi
  refine ⟨⟨hρ,htρ,hL,hne,hback,c,hc.1,hc.2,hlo,hhi⟩,?_⟩
  rw [state_block_quotient hσ htρ htσ hD]
  linarith

def StateExceeds (B Δ R : ℝ) : Prop :=
  ∃ (d : ℕ) (ρ σ : Matrix (Fin (d+1)) (Fin (d+1)) ℂ),
    PhysicalSharpness.AdmissiblePair ρ σ B Δ ∧ 0 < Quantum.relativeEntropy ρ σ ∧
      R < Quantum.relativeVariance ρ σ/Quantum.relativeEntropy ρ σ

def BlockExceeds (B Δ R : ℝ) : Prop :=
  ∃ (d : ℕ) (ω L : Matrix (Fin (d+1)) (Fin (d+1)) ℂ),
    ExceptionalAdmissible ω L B Δ ∧ R < FrontierBlocks.quotient ω L

/-- Every strict exceptional-block threshold is realized by an actual
finite-dimensional faithful normalized pair with the same resources. -/
theorem blockExceeds_to_stateExceeds (B Δ R : ℝ) (hΔ : 0 < Δ)
    (h : BlockExceeds B Δ R) : StateExceeds B Δ R := by
  obtain ⟨d,ω,L,⟨hω,ht,hL,hne,⟨a,hωlo,hωhi⟩,⟨c,hc,hcΔ,hlo,hhi⟩⟩,hR⟩ := h
  obtain ⟨k,ρ,σ,had,hD,happrox⟩ := exists_admissible_approximation hω ht hL hne a B c Δ
    hωlo hωhi hlo hhi hc hcΔ hΔ (FrontierBlocks.quotient ω L-R) (sub_pos.mpr hR)
  let _ : Nonempty (Space (d+1) (k+1)) := ⟨⟨false,⟨0,Nat.succ_pos d⟩⟩⟩
  have hcard : 0 < Fintype.card (Space (d+1) (k+1)) := Fintype.card_pos
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard)
  let e : Space (d+1) (k+1) ≃ Fin (m+1) :=
    (Fintype.equivFin _).trans (finCongr hm)
  refine ⟨m,transport e ρ,transport e σ,transport_admissible e had,?_,?_⟩
  · rwa [transport_relativeEntropy e had.1 had.2.1]
  · rw [transport_relativeVariance e had.1 had.2.1,transport_relativeEntropy e had.1 had.2.1]
    linarith

theorem stateExceeds_to_blockExceeds (B Δ R : ℝ) (h : StateExceeds B Δ R) :
    BlockExceeds B Δ R := by
  obtain ⟨d,ρ,σ,had,hD,hR⟩ := h
  obtain ⟨hb,hq⟩ := state_to_exceptional had hD
  exact ⟨d,ρ,CFC.log ρ-CFC.log σ,hb,hR.trans hq⟩

/-- Exact equality of all strict lower cuts of the actual normalized-state
frontier and exceptional-block frontier, including closed resource boundaries.
No optimizer, matrix decomposition, or scalar moment identity is assumed. -/
theorem state_block_threshold_equivalence (B Δ R : ℝ) (hΔ : 0 < Δ) :
    StateExceeds B Δ R ↔ BlockExceeds B Δ R :=
  ⟨stateExceeds_to_blockExceeds B Δ R,blockExceeds_to_stateExceeds B Δ R hΔ⟩

end
end InformationUnification.FrontierDilution
