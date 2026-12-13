import InformationUnification.Quantum

/-!
# Actual exceptional-block remainders and normalization

The strict trace-exponential remainder is proved from the exact spectral
likelihood identities and the scalar exponential remainder. In particular,
positivity does not assume a matrix derivative or a Duhamel formula.

The unnormalized denominator subtracts `trace ρ`; for a trace-one background
this is exactly the exceptional-block denominator in the written argument.
Using the unnormalized expression makes normalization and block sums exact.
-/

namespace InformationUnification.FrontierBlocks

open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Faithfulness makes the actual weighted square strictly positive. -/
theorem weighted_square_positive {ρ L : Matrix n n ℂ} (hρ : ρ.PosDef)
    (hL : L.IsHermitian) (hne : L ≠ 0) : 0 < (ρ * L^2).trace.re := by
  let _ : NormedAddCommGroup (Matrix n n ℂ) := Matrix.toMatrixNormedAddCommGroup ρ hρ
  let _ : InnerProductSpace ℂ (Matrix n n ℂ) :=
    Matrix.toMatrixInnerProductSpace ρ hρ.posSemidef
  have hp : 0 < (inner ℂ L L).re := (re_inner_self_pos (𝕜 := ℂ)).mpr hne
  change 0 < (L * ρ * Lᴴ).trace.re at hp
  rw [hL.eq, ← Matrix.trace_mul_cycle ρ L L] at hp
  simpa only [pow_two, Matrix.mul_assoc] using hp

open scoped Matrix.Norms.L2Operator

/-- The strict tangent remainder of the actual matrix trace exponential. -/
def expRemainder (H K : Matrix n n ℂ) : ℝ :=
  (NormedSpace.exp H * (H-K)).trace.re +
    (NormedSpace.exp K).trace.re - (NormedSpace.exp H).trace.re

theorem expRemainder_eq_spectral {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) :
    expRemainder H K = ∑ ij, Quantum.spectralWeight hH hK ij *
      SharpScalar.remainder (Quantum.spectralValue hH hK ij) := by
  simp only [SharpScalar.remainder, mul_add, mul_sub, mul_one,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Quantum.spectral_likelihood_normalization, Quantum.spectralWeight_sum,
    Quantum.spectral_first_moment, expRemainder]
  ring

theorem expRemainder_nonnegative {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) : 0 ≤ expRemainder H K := by
  rw [expRemainder_eq_spectral hH hK]
  apply Finset.sum_nonneg
  intro ij _
  rw [SharpScalar.remainder_eq_square_mul_kernel]
  exact mul_nonneg (Quantum.spectralWeight_nonneg hH hK ij)
    (mul_nonneg (sq_nonneg _) (SharpScalar.kernel_positive _).le)

theorem expRemainder_positive {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hne : H ≠ K) :
    0 < expRemainder H K := by
  have hsecond : 0 < ∑ ij, Quantum.spectralWeight hH hK ij *
      Quantum.spectralValue hH hK ij ^ 2 := by
    rw [Quantum.spectral_second_moment hH hK]
    exact weighted_square_positive (Quantum.gibbs_posDef hH) (hH.sub hK)
      (sub_ne_zero.mpr hne)
  have hterms (ij : n × n) :
      0 ≤ Quantum.spectralWeight hH hK ij * Quantum.spectralValue hH hK ij ^ 2 :=
    mul_nonneg (Quantum.spectralWeight_nonneg hH hK ij) (sq_nonneg _)
  obtain ⟨ij, hij, hpos⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun ij _ => hterms ij)).mp hsecond
  rw [expRemainder_eq_spectral hH hK]
  apply Finset.sum_pos'
  · intro kl _
    rw [SharpScalar.remainder_eq_square_mul_kernel, ← mul_assoc]
    exact mul_nonneg (hterms kl) (SharpScalar.kernel_positive _).le
  · refine ⟨ij, hij, ?_⟩
    rw [SharpScalar.remainder_eq_square_mul_kernel, ← mul_assoc]
    exact mul_pos hpos (SharpScalar.kernel_positive _)

theorem expRemainder_eq_zero_iff {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) :
    expRemainder H K = 0 ↔ H = K := by
  constructor
  · intro hz
    by_contra hne
    exact (expRemainder_positive hH hK hne).ne' hz
  · intro he
    subst K
    simp [expRemainder]

def numerator (ρ L : Matrix n n ℂ) : ℝ := (ρ * L^2).trace.re

def denominator (ρ L : Matrix n n ℂ) : ℝ :=
  (ρ * L).trace.re + (NormedSpace.exp (CFC.log ρ-L)).trace.re - ρ.trace.re

def quotient (ρ L : Matrix n n ℂ) : ℝ := numerator ρ L / denominator ρ L

theorem denominator_normalized {ρ : Matrix n n ℂ} (L : Matrix n n ℂ)
    (htrace : ρ.trace = 1) :
    denominator ρ L = (ρ * L).trace.re +
      (NormedSpace.exp (CFC.log ρ-L)).trace.re - 1 := by
  simp only [denominator, htrace, Complex.one_re]

theorem denominator_eq_expRemainder {ρ : Matrix n n ℂ} (hρ : ρ.PosDef)
    (L : Matrix n n ℂ) :
    denominator ρ L = expRemainder (CFC.log ρ) (CFC.log ρ-L) := by
  simp only [expRemainder, sub_sub_cancel, CFC.exp_log ρ hρ.isStrictlyPositive,
    denominator]

theorem denominator_nonnegative {ρ L : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hL : L.IsHermitian) : 0 ≤ denominator ρ L := by
  rw [denominator_eq_expRemainder hρ]
  exact expRemainder_nonnegative IsSelfAdjoint.log.isHermitian
    (IsSelfAdjoint.log.isHermitian.sub hL)

theorem denominator_positive {ρ L : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hL : L.IsHermitian) (hne : L ≠ 0) :
    0 < denominator ρ L := by
  rw [denominator_eq_expRemainder hρ]
  apply expRemainder_positive IsSelfAdjoint.log.isHermitian
    (IsSelfAdjoint.log.isHermitian.sub hL)
  intro he
  exact hne (sub_eq_self.mp he.symm)

theorem denominator_zero {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    denominator ρ 0 = 0 := by
  simp [denominator, CFC.exp_log ρ hρ.isStrictlyPositive]

theorem denominator_eq_zero_iff {ρ L : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hL : L.IsHermitian) : denominator ρ L = 0 ↔ L = 0 := by
  constructor
  · intro hz
    by_contra hne
    exact (denominator_positive hρ hL hne).ne' hz
  · rintro rfl
    exact denominator_zero hρ

theorem numerator_nonnegative {ρ L : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hL : L.IsHermitian) : 0 ≤ numerator ρ L := by
  by_cases h : L = 0
  · simp [numerator, h]
  · exact (weighted_square_positive hρ hL h).le

theorem quotient_positive {ρ L : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hL : L.IsHermitian) (hne : L ≠ 0) : 0 < quotient ρ L :=
  div_pos (weighted_square_positive hρ hL hne) (denominator_positive hρ hL hne)

/-- Positive rescaling shifts the matrix logarithm by a scalar identity;
the actual perturbed exponential scales by the same amount. -/
theorem exp_log_smul_sub {ρ : Matrix n n ℂ} (hρ : ρ.PosDef)
    (L : Matrix n n ℂ) {w : ℝ} (hw : 0 < w) :
    NormedSpace.exp (CFC.log (w • ρ)-L) =
      w • NormedSpace.exp (CFC.log ρ-L) := by
  rw [CFC.log_smul' ρ hw hρ.isStrictlyPositive, add_sub_assoc,
    Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_left _ _),
    ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Real.exp_log hw,
    ← Algebra.smul_def]

theorem numerator_smul (ρ L : Matrix n n ℂ) (w : ℝ) :
    numerator (w • ρ) L = w * numerator ρ L := by
  simp [numerator]

theorem denominator_smul {ρ : Matrix n n ℂ} (hρ : ρ.PosDef)
    (L : Matrix n n ℂ) {w : ℝ} (hw : 0 < w) :
    denominator (w • ρ) L = w * denominator ρ L := by
  simp only [denominator, exp_log_smul_sub hρ L hw, Matrix.smul_mul,
    Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  ring

theorem quotient_smul {ρ : Matrix n n ℂ} (hρ : ρ.PosDef)
    (L : Matrix n n ℂ) {w : ℝ} (hw : 0 < w) :
    quotient (w • ρ) L = quotient ρ L := by
  rw [quotient, numerator_smul, denominator_smul hρ L hw,
    mul_div_mul_left _ _ hw.ne']
  rfl

def normalizedBackground (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  ρ.trace.re⁻¹ • ρ

omit [DecidableEq n] in
theorem normalizedBackground_posDef [Nonempty n] {ρ : Matrix n n ℂ}
    (hρ : ρ.PosDef) : (normalizedBackground ρ).PosDef := by
  exact hρ.smul (inv_pos.mpr (Complex.pos_iff.mp hρ.trace_pos).1)

omit [DecidableEq n] in
theorem normalizedBackground_trace [Nonempty n] {ρ : Matrix n n ℂ}
    (hρ : ρ.PosDef) : (normalizedBackground ρ).trace = 1 := by
  have hp := Complex.pos_iff.mp hρ.trace_pos
  have hr : (ρ.trace.re : ℂ) = ρ.trace := by
    apply Complex.ext
    · rfl
    · exact hp.2
  rw [normalizedBackground, Matrix.trace_smul, Complex.real_smul,
    ← hr, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_cancel₀ hp.1.ne',
    Complex.ofReal_one]

/-- Normalizing an actual positive block to trace one leaves its
exceptional quotient exactly unchanged. -/
theorem quotient_normalizedBackground [Nonempty n] {ρ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (L : Matrix n n ℂ) :
    quotient (normalizedBackground ρ) L = quotient ρ L :=
  quotient_smul hρ L (inv_pos.mpr (Complex.pos_iff.mp hρ.trace_pos).1)

/-- Normalization translates both logarithmic endpoints by the same real
number, so it leaves the supplied background interval width unchanged. -/
theorem normalizedBackground_log_interval [Nonempty n] {ρ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (a b : ℝ)
    (hlower : algebraMap ℝ (Matrix n n ℂ) a ≤ CFC.log ρ)
    (hupper : CFC.log ρ ≤ algebraMap ℝ (Matrix n n ℂ) b) :
    algebraMap ℝ (Matrix n n ℂ) (Real.log ρ.trace.re⁻¹ + a) ≤
        CFC.log (normalizedBackground ρ) ∧
      CFC.log (normalizedBackground ρ) ≤
        algebraMap ℝ (Matrix n n ℂ) (Real.log ρ.trace.re⁻¹ + b) := by
  have hw : 0 < ρ.trace.re⁻¹ := inv_pos.mpr (Complex.pos_iff.mp hρ.trace_pos).1
  rw [normalizedBackground, CFC.log_smul' ρ hw hρ.isStrictlyPositive]
  constructor
  · simpa only [map_add, add_comm] using
      add_le_add_left hlower (algebraMap ℝ (Matrix n n ℂ) (Real.log ρ.trace.re⁻¹))
  · simpa only [map_add, add_comm] using
      add_le_add_left hupper (algebraMap ℝ (Matrix n n ℂ) (Real.log ρ.trace.re⁻¹))

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

omit [DecidableEq ι] in
private theorem exp_pi_blocks (H : ∀ i, Matrix (d i) (d i) ℂ) (i : ι) :
    NormedSpace.exp H i = NormedSpace.exp (H i) := by
  let _ : ∀ i, NormedAlgebra ℚ (Matrix (d i) (d i) ℂ) :=
    fun _ => NormedAlgebra.restrictScalars ℚ ℂ _
  exact Pi.coe_exp H i

theorem exp_blockDiagonal_log (ρ : ∀ i, Matrix (d i) (d i) ℂ)
    (hρ : ∀ i, (ρ i).PosDef) :
    NormedSpace.exp (Matrix.blockDiagonal' (fun i => CFC.log (ρ i))) =
      Matrix.blockDiagonal' ρ := by
  rw [Matrix.exp_blockDiagonal']
  congr 1
  funext i
  rw [exp_pi_blocks, CFC.exp_log (ρ i) (hρ i).isStrictlyPositive]

theorem blockDiagonal_posDef (ρ : ∀ i, Matrix (d i) (d i) ℂ)
    (hρ : ∀ i, (ρ i).PosDef) : (Matrix.blockDiagonal' ρ).PosDef := by
  have hh : (Matrix.blockDiagonal' (fun i => CFC.log (ρ i))).IsHermitian :=
    Matrix.isHermitian_blockDiagonal'_iff.mpr (fun _ => IsSelfAdjoint.log.isHermitian)
  simpa only [exp_blockDiagonal_log ρ hρ] using Quantum.gibbs_posDef hh

/-- An exact functional-calculus identity for actual positive blocks. -/
theorem log_blockDiagonal (ρ : ∀ i, Matrix (d i) (d i) ℂ)
    (hρ : ∀ i, (ρ i).PosDef) :
    CFC.log (Matrix.blockDiagonal' ρ) = Matrix.blockDiagonal' (fun i => CFC.log (ρ i)) := by
  have hh : (Matrix.blockDiagonal' (fun i => CFC.log (ρ i))).IsHermitian :=
    Matrix.isHermitian_blockDiagonal'_iff.mpr (fun _ => IsSelfAdjoint.log.isHermitian)
  have he := CFC.log_exp _ hh.isSelfAdjoint
  rwa [exp_blockDiagonal_log ρ hρ] at he

theorem numerator_blockDiagonal (ρ L : ∀ i, Matrix (d i) (d i) ℂ) :
    numerator (Matrix.blockDiagonal' ρ) (Matrix.blockDiagonal' L) =
      ∑ i, numerator (ρ i) (L i) := by
  rw [numerator, ← Matrix.blockDiagonal'_pow, ← Matrix.blockDiagonal'_mul,
    Matrix.trace_blockDiagonal', Complex.re_sum]
  rfl

/-- Both parts of the exceptional quotient add over actual orthogonal
blocks; the logarithm and exponential identities have been proved above. -/
theorem denominator_blockDiagonal (ρ L : ∀ i, Matrix (d i) (d i) ℂ)
    (hρ : ∀ i, (ρ i).PosDef) :
    denominator (Matrix.blockDiagonal' ρ) (Matrix.blockDiagonal' L) =
      ∑ i, denominator (ρ i) (L i) := by
  rw [denominator, log_blockDiagonal ρ hρ, ← Matrix.blockDiagonal'_sub,
    Matrix.exp_blockDiagonal', ← Matrix.blockDiagonal'_mul]
  simp only [Matrix.trace_blockDiagonal', Complex.re_sum, denominator, exp_pi_blocks,
    Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- A nonzero actual block-diagonal perturbation has an active block
whose exceptional quotient is at least the full quotient. Zero blocks
contribute zero numerator and denominator and are handled explicitly. -/
theorem exists_block_quotient_ge [Nonempty ι]
    (ρ L : ∀ i, Matrix (d i) (d i) ℂ)
    (hρ : ∀ i, (ρ i).PosDef) (hL : ∀ i, (L i).IsHermitian)
    (hne : Matrix.blockDiagonal' L ≠ 0) :
    ∃ i, L i ≠ 0 ∧
      quotient (Matrix.blockDiagonal' ρ) (Matrix.blockDiagonal' L) ≤
        quotient (ρ i) (L i) := by
  have hbg := blockDiagonal_posDef ρ hρ
  have hpert := Matrix.isHermitian_blockDiagonal'_iff.mpr hL
  have hg := denominator_positive hbg hpert hne
  have hq := quotient_positive hbg hpert hne
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun i => quotient (ρ i) (L i)) Finset.univ_nonempty
  have hterm (i : ι) : numerator (ρ i) (L i) ≤
      quotient (ρ j) (L j) * denominator (ρ i) (L i) := by
    by_cases hi : L i = 0
    · simp [hi, numerator, denominator_zero (hρ i)]
    · exact (div_le_iff₀ (denominator_positive (hρ i) (hL i) hi)).mp
        (hmax i (Finset.mem_univ i))
  have hn : numerator (Matrix.blockDiagonal' ρ) (Matrix.blockDiagonal' L) ≤
      quotient (ρ j) (L j) *
        denominator (Matrix.blockDiagonal' ρ) (Matrix.blockDiagonal' L) := by
    rw [numerator_blockDiagonal, denominator_blockDiagonal ρ L hρ, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hterm i)
  have hqj : quotient (Matrix.blockDiagonal' ρ) (Matrix.blockDiagonal' L) ≤
      quotient (ρ j) (L j) := (div_le_iff₀ hg).mpr hn
  refine ⟨j, ?_, hqj⟩
  intro hz
  have hjz : quotient (ρ j) (L j) = 0 := by simp [quotient, numerator, hz]
  rw [hjz] at hqj
  exact (not_le_of_gt hq) hqj

/-- The retained block can be normalized to an actual faithful trace-one
state without reducing its quotient. -/
theorem exists_normalized_block_quotient_ge [Nonempty ι] [∀ i, Nonempty (d i)]
    (ρ L : ∀ i, Matrix (d i) (d i) ℂ)
    (hρ : ∀ i, (ρ i).PosDef) (hL : ∀ i, (L i).IsHermitian)
    (hne : Matrix.blockDiagonal' L ≠ 0) :
    ∃ i, L i ≠ 0 ∧ (normalizedBackground (ρ i)).PosDef ∧
      (normalizedBackground (ρ i)).trace = 1 ∧
      quotient (Matrix.blockDiagonal' ρ) (Matrix.blockDiagonal' L) ≤
        quotient (normalizedBackground (ρ i)) (L i) := by
  obtain ⟨i, hi, hq⟩ := exists_block_quotient_ge ρ L hρ hL hne
  exact ⟨i, hi, normalizedBackground_posDef (hρ i), normalizedBackground_trace (hρ i),
    by simpa only [quotient_normalizedBackground (hρ i)] using hq⟩

omit [Fintype ι] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] in
@[simp] theorem blockDiagonal_submatrix (M : ∀ i, Matrix (d i) (d i) ℂ) (i : ι) :
    (Matrix.blockDiagonal' M).submatrix (Sigma.mk i) (Sigma.mk i) = M i := by
  ext j k
  simp

omit [Fintype ι] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] in
/-- Passing to an actual diagonal block preserves the Loewner order. -/
theorem blockDiagonal_component_mono {A B : ∀ i, Matrix (d i) (d i) ℂ}
    (h : Matrix.blockDiagonal' A ≤ Matrix.blockDiagonal' B) (i : ι) : A i ≤ B i := by
  have hp := ((sub_nonneg.mpr h).posSemidef.submatrix (Sigma.mk i)).nonneg
  simpa only [Matrix.submatrix_sub, Pi.sub_apply, blockDiagonal_submatrix, sub_nonneg] using hp

theorem blockDiagonal_algebraMap (r : ℝ) :
    Matrix.blockDiagonal' (fun i => algebraMap ℝ (Matrix (d i) (d i) ℂ) r) =
      algebraMap ℝ (Matrix (Σ i, d i) (Σ i, d i) ℂ) r := by
  simp only [Algebra.algebraMap_eq_smul_one]
  change Matrix.blockDiagonal' (r • (1 : ∀ i, Matrix (d i) (d i) ℂ)) = r • 1
  rw [Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one]

theorem blockDiagonal_component_interval (M : ∀ i, Matrix (d i) (d i) ℂ)
    (a b : ℝ)
    (hlower : algebraMap ℝ (Matrix (Σ i, d i) (Σ i, d i) ℂ) a ≤ Matrix.blockDiagonal' M)
    (hupper : Matrix.blockDiagonal' M ≤ algebraMap ℝ (Matrix (Σ i, d i) (Σ i, d i) ℂ) b)
    (i : ι) :
    algebraMap ℝ (Matrix (d i) (d i) ℂ) a ≤ M i ∧
      M i ≤ algebraMap ℝ (Matrix (d i) (d i) ℂ) b := by
  rw [← blockDiagonal_algebraMap] at hlower hupper
  exact ⟨blockDiagonal_component_mono hlower i, blockDiagonal_component_mono hupper i⟩

/-- A normalized retained block inherits a logarithmic interval of the
same width as the original background; only its common scalar origin shifts. -/
theorem normalized_block_log_interval (ρ : ∀ i, Matrix (d i) (d i) ℂ)
    (hρ : ∀ i, (ρ i).PosDef) (a b : ℝ)
    (hlower : algebraMap ℝ (Matrix (Σ i, d i) (Σ i, d i) ℂ) a ≤
      CFC.log (Matrix.blockDiagonal' ρ))
    (hupper : CFC.log (Matrix.blockDiagonal' ρ) ≤
      algebraMap ℝ (Matrix (Σ i, d i) (Σ i, d i) ℂ) b)
    (i : ι) [Nonempty (d i)] :
    algebraMap ℝ (Matrix (d i) (d i) ℂ) (Real.log (ρ i).trace.re⁻¹+a) ≤
        CFC.log (normalizedBackground (ρ i)) ∧
      CFC.log (normalizedBackground (ρ i)) ≤
        algebraMap ℝ (Matrix (d i) (d i) ℂ) (Real.log (ρ i).trace.re⁻¹+b) := by
  rw [log_blockDiagonal ρ hρ] at hlower hupper
  obtain ⟨hl, hu⟩ := blockDiagonal_component_interval (fun i => CFC.log (ρ i))
    a b hlower hupper i
  exact normalizedBackground_log_interval (hρ i) a b hl hu

end Blocks

end
end InformationUnification.FrontierBlocks
