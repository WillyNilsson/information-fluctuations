import InformationUnification.FrontierEquivalence

/-!
# Exact zero-background frontier

For every positive contrast allowance, the strict thresholds realized by
actual finite-dimensional normalized faithful states are exactly the real
numbers below the sharp scalar coefficient. The lower bound uses the actual
matrix dilution of a one-dimensional exceptional block. The finite-state
upper bound is strict when relative entropy is positive.
-/

namespace InformationUnification.FrontierDilution

open Matrix Real
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

local notation "M₁" => Matrix (Fin 1) (Fin 1) ℂ

theorem scalar_one_quotient (Δ : ℝ) (hΔ : Δ ≠ 0) :
    FrontierBlocks.quotient (1 : M₁) (algebraMap ℝ M₁ Δ) =
      SharpScalar.coefficient Δ := by
  have he : NormedSpace.exp (-algebraMap ℝ M₁ Δ) =
      algebraMap ℝ M₁ (Real.exp (-Δ)) := by
    rw [← map_neg,← NormedSpace.algebraMap_exp_comm,← Real.exp_eq_exp_ℝ]
  have hn : FrontierBlocks.numerator (1 : M₁) (algebraMap ℝ M₁ Δ) = Δ^2 := by
    rw [FrontierBlocks.numerator,one_mul,← map_pow,scalar_trace]
    simp only [Nat.cast_one,one_mul,Complex.ofReal_re]
  have hd : FrontierBlocks.denominator (1 : M₁) (algebraMap ℝ M₁ Δ) =
      Real.exp (-Δ)-1+Δ := by
    rw [FrontierBlocks.denominator,one_mul,CFC.log_one,zero_sub,he,
      scalar_trace,scalar_trace]
    have ht : (1 : M₁).trace = 1 := by simp
    simp only [Nat.cast_one,one_mul,Complex.ofReal_re,ht,Complex.one_re]
    ring
  rw [FrontierBlocks.quotient,hn,hd,SharpScalar.coefficient_formula Δ hΔ]

theorem scalar_one_exceptional (Δ : ℝ) (hΔ : 0 < Δ) :
    ExceptionalAdmissible (1 : M₁) (algebraMap ℝ M₁ Δ) 0 Δ := by
  have hL : (algebraMap ℝ M₁ Δ).IsHermitian := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Matrix.isHermitian_one.smul (IsSelfAdjoint.all Δ)
  have hne : algebraMap ℝ M₁ Δ ≠ 0 := by
    intro hz
    have hh := congrArg (fun A : M₁ => (A (0 : Fin 1) 0).re) hz
    have hz' : Δ = 0 := by simpa [Algebra.algebraMap_eq_smul_one] using hh
    exact hΔ.ne' hz'
  refine ⟨Matrix.PosDef.one,by simp,hL,hne,?_,?_⟩
  · refine ⟨0,?_,?_⟩ <;> simp
  · refine ⟨0,le_rfl,by simpa using hΔ.le,?_,?_⟩
    · exact algebraMap_mono M₁ hΔ.le
    · simp

theorem zero_background_ratio_strict_upper {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} {Δ : ℝ}
    (had : PhysicalSharpness.AdmissiblePair ρ σ 0 Δ)
    (hD : 0 < Quantum.relativeEntropy ρ σ) :
    Quantum.relativeVariance ρ σ / Quantum.relativeEntropy ρ σ <
      SharpScalar.coefficient Δ := by
  obtain ⟨hρ,hσ,htρ,htσ,⟨a,hlo,hhi⟩,hosc⟩ := had
  have hh := Oscillation.faithful_state_variance_bound hρ hσ a 0 Δ htρ htσ hlo hhi hosc
  simp only [zero_add] at hh
  apply (div_lt_iff₀ hD).mpr
  nlinarith [sq_pos_of_pos hD]

/-- Exact sharp zero-background frontier, formulated without an indexed
supremum: every strict threshold below κ(Δ), and only those, is attained by
an actual finite-dimensional faithful normalized pair. -/
theorem zero_background_threshold (Δ R : ℝ) (hΔ : 0 < Δ) :
    StateExceeds 0 Δ R ↔ R < SharpScalar.coefficient Δ := by
  constructor
  · rintro ⟨d,ρ,σ,had,hD,hR⟩
    exact hR.trans (zero_background_ratio_strict_upper had hD)
  · intro hR
    apply blockExceeds_to_stateExceeds 0 Δ R hΔ
    refine ⟨0,1,algebraMap ℝ M₁ Δ,scalar_one_exceptional Δ hΔ,?_⟩
    rwa [scalar_one_quotient Δ hΔ.ne']

end
end InformationUnification.FrontierDilution
