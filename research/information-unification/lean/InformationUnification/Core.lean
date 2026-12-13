import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp

/-! Exact algebra for a three-atom information-spectrum law.

This module verifies probability normalization and all its raw moments. The
identification of this law with a pair of quantum states is a separate written
argument. No matrix logarithm, quantum relative entropy, or quantum capacity
theorem is asserted by these scalar declarations.
-/
namespace InformationUnification
open Finset
noncomputable section

/-- Positive, zero, and negative information-spectrum atoms. -/
def weights (t q : ℝ) : Fin 3 → ℝ := ![t * (1 - q), 1 - t, t * q]

def values (B : ℝ) : Fin 3 → ℝ := ![B, 0, -B]

def moment (t q B : ℝ) (k : ℕ) : ℝ :=
  ∑ i, weights t q i * values B i ^ k

def centeredVariance (t q B : ℝ) : ℝ :=
  ∑ i, weights t q i * (values B i - moment t q B 1) ^ 2

theorem weights_nonnegative (t q : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (i : Fin 3) : 0 ≤ weights t q i := by
  fin_cases i
  · exact mul_nonneg ht (sub_nonneg.mpr hq1)
  · exact sub_nonneg.mpr ht1
  · exact mul_nonneg ht hq

theorem weights_sum (t q : ℝ) : ∑ i, weights t q i = 1 := by
  simp [weights, Fin.sum_univ_succ]
  ring

theorem probability_law (t q : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∀ i, 0 ≤ weights t q i) ∧ ∑ i, weights t q i = 1 :=
  ⟨weights_nonnegative t q ht ht1 hq hq1, weights_sum t q⟩

theorem moment_zero (t q B : ℝ) : moment t q B 0 = 1 := by
  simp only [moment, pow_zero, mul_one]
  exact weights_sum t q

theorem moment_one (t q B : ℝ) : moment t q B 1 = t * B * (1 - 2 * q) := by
  simp [moment, weights, values, Fin.sum_univ_succ]
  ring

theorem moment_two (t q B : ℝ) : moment t q B 2 = t * B ^ 2 := by
  simp [moment, weights, values, Fin.sum_univ_succ]
  ring

theorem centered_variance (t q B : ℝ) :
    centeredVariance t q B = t * B ^ 2 - (t * B * (1 - 2 * q)) ^ 2 := by
  simp [centeredVariance, moment_one, weights, values, Fin.sum_univ_succ]
  ring

/-- A two-step recurrence for every strictly positive moment. -/
theorem moment_recurrence (t q B : ℝ) (k : ℕ) :
    moment t q B (k + 3) = B ^ 2 * moment t q B (k + 1) := by
  simp [moment, weights, values, Fin.sum_univ_succ, pow_succ]
  ring

theorem even_moment (t q B : ℝ) (n : ℕ) :
    moment t q B (2 * n + 2) = t * B ^ (2 * n + 2) := by
  induction n with
  | zero => simpa using moment_two t q B
  | succ n ih =>
      rw [show 2 * (n + 1) + 2 = (2 * n + 1) + 3 by omega]
      rw [moment_recurrence]
      rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega, ih]
      rw [show 2 * n + 1 + 3 = (2 * n + 2) + 2 by omega, pow_add]
      ring

theorem odd_moment (t q B : ℝ) (n : ℕ) :
    moment t q B (2 * n + 1) = t * B ^ (2 * n + 1) * (1 - 2 * q) := by
  induction n with
  | zero => simpa using moment_one t q B
  | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n) + 3 by omega]
      rw [moment_recurrence, ih]
      rw [show 2 * n + 3 = (2 * n + 1) + 2 by omega, pow_add]
      ring

/-- Fixing the second moment does not fix higher moments. -/
theorem fixed_second_even_moment (t q B a : ℝ) (h : t * B ^ 2 = a ^ 2) (n : ℕ) :
    moment t q B (2 * n + 2) = a ^ 2 * B ^ (2 * n) := by
  rw [even_moment, pow_add]
  calc
    t * (B ^ (2 * n) * B ^ 2) = (t * B ^ 2) * B ^ (2 * n) := by ring
    _ = _ := by rw [h]

theorem fixed_second_variance (t q B a : ℝ) (h : t * B ^ 2 = a ^ 2) :
    centeredVariance t q B = a ^ 2 - (moment t q B 1) ^ 2 := by
  rw [centered_variance, h, moment_one]

theorem fixed_second_mean (t q B a : ℝ) (hB : 0 < B)
    (h : t * B ^ 2 = a ^ 2) :
    moment t q B 1 = a ^ 2 / B * (1 - 2 * q) := by
  rw [moment_one]
  have e : t * B = a ^ 2 / B := by
    apply (eq_div_iff hB.ne').mpr
    nlinarith only [h]
  rw [e]

theorem fixed_second_mean_bounds (t q B a : ℝ) (hB : 0 < B)
    (hq : 0 ≤ q) (hq1 : q ≤ 1 / 2) (h : t * B ^ 2 = a ^ 2) :
    0 ≤ moment t q B 1 ∧ moment t q B 1 ≤ a ^ 2 / B := by
  rw [fixed_second_mean t q B a hB h]
  have ha : 0 ≤ a ^ 2 / B := div_nonneg (sq_nonneg a) hB.le
  constructor
  · exact mul_nonneg ha (by linarith)
  · nlinarith

theorem fixed_second_variance_lower (t q B a : ℝ) (hB : 0 < B)
    (hq : 0 ≤ q) (hq1 : q ≤ 1 / 2) (h : t * B ^ 2 = a ^ 2) :
    a ^ 2 - (a ^ 2 / B) ^ 2 ≤ centeredVariance t q B := by
  obtain ⟨hl,hu⟩ := fixed_second_mean_bounds t q B a hB hq hq1 h
  have hs := mul_self_le_mul_self hl hu
  rw [fixed_second_variance t q B a h]
  nlinarith only [hs]

theorem fixed_second_variance_three_quarters (t q B a : ℝ) (ha : 0 ≤ a)
    (hB : 0 < B) (hBa : 2 * a ≤ B) (hq : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (h : t * B ^ 2 = a ^ 2) :
    3 * a ^ 2 / 4 ≤ centeredVariance t q B := by
  obtain ⟨hl,hu⟩ := fixed_second_mean_bounds t q B a hB hq hq1 h
  have hab : a ^ 2 / B ≤ a / 2 := by
    apply (div_le_iff₀ hB).mpr
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hBa)]
  have hhalf : moment t q B 1 ≤ a / 2 := hu.trans hab
  have hs := mul_self_le_mul_self hl hhalf
  rw [fixed_second_variance t q B a h]
  nlinarith only [hs]

/-- No constant bounds variance by mean for this family at fixed nonzero
second moment. The same parameter B works for every q in [0,1/2], so it also
works for the Gibbs choice q=1/(1+exp B) once its elementary bounds are given. -/
theorem no_uniform_variance_mean_bound (a K : ℝ) (ha : 0 < a) (hK : 0 ≤ K) :
    ∃ B t : ℝ, 0 < B ∧ 0 ≤ t ∧ t ≤ 1 ∧ t * B ^ 2 = a ^ 2 ∧
      ∀ q : ℝ, 0 ≤ q → q ≤ 1 / 2 →
        K * moment t q B 1 < centeredVariance t q B := by
  let B := 2 * a + 2 * K + 1
  let t := a ^ 2 / B ^ 2
  have hB : 0 < B := by dsimp [B]; linarith
  have hBa : 2 * a ≤ B := by dsimp [B]; linarith
  have hBK : 2 * K < B := by dsimp [B]; linarith
  have ht : 0 ≤ t := div_nonneg (sq_nonneg a) (sq_nonneg B)
  have ht1 : t ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hB)).mpr
    nlinarith
  have hfix : t * B ^ 2 = a ^ 2 := div_mul_cancel₀ _ (pow_ne_zero _ hB.ne')
  refine ⟨B, t, hB, ht, ht1, hfix, ?_⟩
  intro q hq hq1
  have hm := (fixed_second_mean_bounds t q B a hB hq hq1 hfix).2
  have hv := fixed_second_variance_three_quarters t q B a ha.le hB hBa hq hq1 hfix
  have hu : K * (a ^ 2 / B) < a ^ 2 / 2 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hB).mpr
    nlinarith [mul_pos (sq_pos_of_pos ha) (sub_pos.mpr hBK)]
  have hk := mul_le_mul_of_nonneg_left hm hK
  nlinarith [sq_pos_of_pos ha]

def gibbsSmall (B : ℝ) : ℝ := 1 / (1 + Real.exp B)

theorem gibbs_small_positive (B : ℝ) : 0 < gibbsSmall B := by
  unfold gibbsSmall
  positivity

theorem gibbs_small_at_most_half (B : ℝ) (hB : 0 ≤ B) : gibbsSmall B ≤ 1 / 2 := by
  have he : 1 ≤ Real.exp B := Real.one_le_exp_iff.mpr hB
  unfold gibbsSmall
  apply (div_le_iff₀ (by positivity : 0 < 1 + Real.exp B)).mpr
  linarith

def laplace (t q B s : ℝ) : ℝ :=
  ∑ i, weights t q i * Real.exp (-s * values B i)

/-- The Gibbs specialization satisfies the exact likelihood normalization
identity E[exp(-L)]=1, in addition to being a probability distribution. -/
theorem likelihood_normalization (t B : ℝ) : laplace t (gibbsSmall B) B 1 = 1 := by
  have he : Real.exp B ≠ 0 := (Real.exp_pos B).ne'
  have hd : 1 + Real.exp B ≠ 0 := by positivity
  simp [laplace, weights, values, Fin.sum_univ_succ, gibbsSmall, Real.exp_neg]
  field_simp
  ring

theorem gibbs_no_uniform_variance_mean_bound (a K : ℝ) (ha : 0 < a) (hK : 0 ≤ K) :
    ∃ B t : ℝ, 0 < B ∧
      (∀ i, 0 ≤ weights t (gibbsSmall B) i) ∧
      (∑ i, weights t (gibbsSmall B) i = 1) ∧
      laplace t (gibbsSmall B) B 1 = 1 ∧
      moment t (gibbsSmall B) B 2 = a ^ 2 ∧
      K * moment t (gibbsSmall B) B 1 < centeredVariance t (gibbsSmall B) B := by
  obtain ⟨B,t,hB,ht,ht1,hfix,hv⟩ := no_uniform_variance_mean_bound a K ha hK
  have hq := (gibbs_small_positive B).le
  have hq1 := gibbs_small_at_most_half B hB.le
  refine ⟨B,t,hB,weights_nonnegative t _ ht ht1 hq (by linarith),
    weights_sum t _,likelihood_normalization t B,?_,hv _ hq hq1⟩
  rw [moment_two, hfix]

/-- A real traceless symmetric 2×2 contrast matrix. -/
def pauliContrast (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![u, v], ![v, -u]]

theorem pauli_contrast_square (u v : ℝ) :
    pauliContrast u v * pauliContrast u v = (u ^ 2 + v ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [pauliContrast, Fin.sum_univ_succ] <;> ring

theorem fixed_pauli_square (u v a : ℝ) (h : u ^ 2 + v ^ 2 = a ^ 2) :
    pauliContrast u v * pauliContrast u v = a ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [pauli_contrast_square, h]


/-- A convenient, nonoptimal scalar bound requiring only an upper bound on
the log likelihood. The written manuscript also derives a sharper constant. -/
theorem classical_scalar_remainder (b x : ℝ) (hb : 2 ≤ b) (hx : x ≤ b) :
    x ^ 2 ≤ 2 * b * (Real.exp (-x) - 1 + x) := by
  by_cases hx0 : x ≤ 0
  · have he := Real.quadratic_le_exp_of_nonneg (show 0 ≤ -x by linarith)
    have hf : 0 ≤ Real.exp (-x) - 1 + x := by nlinarith [sq_nonneg x]
    have hp := mul_nonneg (show 0 ≤ b - 1 by linarith) hf
    nlinarith
  have hxpos : 0 ≤ x := by linarith
  by_cases hx2 : x ≤ 2
  · have hl : 0 ≤ 1 - x / 2 := by linarith
    have ht : 1 - x / 2 ≤ Real.exp (-x / 2) := by
      linarith [Real.add_one_le_exp (-x / 2)]
    have hs := mul_self_le_mul_self hl ht
    have he : Real.exp (-x / 2) * Real.exp (-x / 2) = Real.exp (-x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he] at hs
    have hf : 0 ≤ Real.exp (-x) - 1 + x := by nlinarith [sq_nonneg x]
    have hp := mul_nonneg (sub_nonneg.mpr hb) hf
    nlinarith
  · have hf : x / 2 ≤ Real.exp (-x) - 1 + x := by
      linarith [Real.exp_pos (-x)]
    have hm := mul_le_mul_of_nonneg_left hf (show 0 ≤ b by linarith)
    have hp := mul_nonneg (sub_nonneg.mpr hx) hxpos
    nlinarith

/-- Every finite classical likelihood law with E exp(-L)=1 and L≤b has
second moment at most 2b times its mean, for b≥2. -/
theorem classical_second_moment_bound {I : Type*} [Fintype I]
    (w L : I → ℝ) (b : ℝ) (hb : 2 ≤ b)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hlaplace : ∑ i, w i * Real.exp (-L i) = 1) (hupper : ∀ i, L i ≤ b) :
    ∑ i, w i * L i ^ 2 ≤ 2 * b * ∑ i, w i * L i := by
  have hs := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
    mul_le_mul_of_nonneg_left (classical_scalar_remainder b (L i) hb (hupper i)) (hw i))
  have he : (∑ i, w i * (2 * b * (Real.exp (-L i) - 1 + L i))) =
      2 * b * ((∑ i, w i * Real.exp (-L i)) - ∑ i, w i + ∑ i, w i * L i) := by
    calc
      _ = 2 * b * ∑ i, (w i * Real.exp (-L i) - w i + w i * L i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib]
  rw [he, hlaplace, hunit] at hs
  simpa using hs

/-- The corresponding centered-variance statement. This theorem concerns
classical likelihood laws, not the spectral width of a noncommuting matrix. -/
theorem classical_variance_bound {I : Type*} [Fintype I]
    (w L : I → ℝ) (b : ℝ) (hb : 2 ≤ b)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hlaplace : ∑ i, w i * Real.exp (-L i) = 1) (hupper : ∀ i, L i ≤ b) :
    ∑ i, w i * (L i - ∑ j, w j * L j) ^ 2 ≤
      2 * b * (∑ i, w i * L i) - (∑ i, w i * L i) ^ 2 := by
  have hv : (∑ i, w i * (L i - ∑ j, w j * L j) ^ 2) =
      (∑ i, w i * L i ^ 2) - (∑ i, w i * L i) ^ 2 := by
    simp only [sub_sq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    have he : (∑ i, w i * (2 * L i * ∑ j, w j * L j)) =
        2 * (∑ i, w i * L i) ^ 2 := by
      calc
        _ = ∑ i, (w i * L i) * (2 * ∑ j, w j * L j) := by
          apply sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [← sum_mul]; ring
    rw [he, ← sum_mul, hunit]
    ring
  rw [hv]
  exact sub_le_sub_right (classical_second_moment_bound w L b hb hw hunit hlaplace hupper) _


end
end InformationUnification
