import InformationUnification.Quantum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.Convex.Jensen

/-!
# Actual classical-to-quantum ensembles

The reference state is the actual average output. Operator concavity of the
actual CFC logarithm transfers pairwise physical log-contrast bounds to every
row against this average. The quantum resource theorems then bound the joint
information variance and every positive-order Petz moment.

The prior is arbitrary and may contain zero weights. Thus the results apply
in particular to capacity-achieving priors when such a prior is supplied;
no coding theorem or capacity-optimality assumption is built into this module.
-/

namespace InformationUnification.Channel
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]

def averageState (p : X → ℝ) (ρ : X → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ x, p x • ρ x

theorem averageState_posDef (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1) (hρ : ∀ x, (ρ x).PosDef) :
    (averageState p ρ).PosDef := by
  apply Matrix.isStrictlyPositive_iff_posDef.mp
  have hc : Convex ℝ {A : Matrix n n ℂ | IsStrictlyPositive A} := CFC.concaveOn_log.1
  exact hc.sum_mem (t := univ) (w := p) (z := ρ)
    (fun x _ => hp x) hunit (fun x _ => (hρ x).isStrictlyPositive)

omit [DecidableEq n] in
theorem averageState_trace (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hunit : ∑ x, p x = 1) (htrace : ∀ x, (ρ x).trace = 1) :
    (averageState p ρ).trace = 1 := by
  simp only [averageState, Matrix.trace_sum, Matrix.trace_smul, htrace]
  rw [← sum_smul, hunit, one_smul]

/-- Operator Jensen inequality at the actual average output. -/
theorem logarithm_average_lower (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1) (hρ : ∀ x, (ρ x).PosDef) :
    (∑ x, p x • CFC.log (ρ x)) ≤ CFC.log (averageState p ρ) := by
  exact CFC.concaveOn_log.le_map_sum
    (fun x _ => hp x) hunit (fun x _ => (hρ x).isStrictlyPositive)

/-- Pairwise log-contrast controls each row against the mixture. This step
uses log concavity, never a false operator-monotonicity claim for exp. -/
theorem row_contrast_of_pairwise (p : X → ℝ) (ρ : X → Matrix n n ℂ) (Δ : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1) (hρ : ∀ x, (ρ x).PosDef)
    (hpair : ∀ x y, CFC.log (ρ x)-CFC.log (ρ y) ≤ algebraMap ℝ (Matrix n n ℂ) Δ)
    (x : X) :
    CFC.log (ρ x)-CFC.log (averageState p ρ) ≤ algebraMap ℝ (Matrix n n ℂ) Δ := by
  have hj := logarithm_average_lower p ρ hp hunit hρ
  have he : CFC.log (ρ x) - ∑ y, p y • CFC.log (ρ y) =
      ∑ y, p y • (CFC.log (ρ x)-CFC.log (ρ y)) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hunit, one_smul]
  calc
    _ ≤ CFC.log (ρ x) - ∑ y, p y • CFC.log (ρ y) := sub_le_sub_left hj _
    _ = _ := he
    _ ≤ ∑ y, p y • algebraMap ℝ (Matrix n n ℂ) Δ :=
      sum_le_sum (fun y _ => smul_le_smul_of_nonneg_left (hpair x y) (hp y))
    _ = _ := by rw [← sum_smul, hunit, one_smul]

/-- The ensemble Holevo information, expressed through actual row relative
entropies against the actual average output. -/
def information (p : X → ℝ) (ρ : X → Matrix n n ℂ) : ℝ :=
  ∑ x, p x * Quantum.relativeEntropy (ρ x) (averageState p ρ)

def entropy (ρ : Matrix n n ℂ) : ℝ := -(ρ * CFC.log ρ).trace.re

omit [DecidableEq n] in
theorem trace_average_mul (p : X → ℝ) (ρ : X → Matrix n n ℂ) (A : Matrix n n ℂ) :
    (averageState p ρ * A).trace.re = ∑ x, p x * (ρ x * A).trace.re := by
  simp only [averageState, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul,
    Complex.re_sum, Complex.real_smul, Complex.re_ofReal_mul]

/-- The row-relative-entropy definition equals the ordinary Holevo entropy
difference of the actual output ensemble. -/
theorem information_eq_entropy_difference (p : X → ℝ) (ρ : X → Matrix n n ℂ) :
    information p ρ = entropy (averageState p ρ) - ∑ x, p x * entropy (ρ x) := by
  simp only [information, Quantum.relativeEntropy, mul_sub, trace_sub, Complex.sub_re,
    mul_sub, sum_sub_distrib, entropy, mul_neg, sum_neg_distrib]
  rw [← trace_average_mul p ρ (CFC.log (averageState p ρ))]
  ring

/-- Joint information variance, retaining both within-row fluctuations and
the fluctuation of the row means. -/
def informationVariance (p : X → ℝ) (ρ : X → Matrix n n ℂ) : ℝ :=
  (∑ x, p x * (Quantum.relativeVariance (ρ x) (averageState p ρ) +
    Quantum.relativeEntropy (ρ x) (averageState p ρ)^2)) - information p ρ ^ 2

theorem informationVariance_eq_secondMoment (p : X → ℝ) (ρ : X → Matrix n n ℂ) :
    informationVariance p ρ =
      (∑ x, p x * (ρ x * (CFC.log (ρ x)-CFC.log (averageState p ρ))^2).trace.re) -
        information p ρ ^ 2 := by
  simp only [informationVariance, Quantum.relativeVariance, sub_add_cancel]

def petzMoment (p : X → ℝ) (ρ : X → Matrix n n ℂ) (t : ℝ) : ℝ :=
  ∑ x, p x * ((ρ x)^(1+t) * (averageState p ρ)^(-t)).trace.re

/-- Fully quantum ensemble resource bound, valid for every prior. -/
theorem information_variance_bound (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (a : X → ℝ) (B Δ : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosDef) (htrace : ∀ x, (ρ x).trace = 1)
    (hlower : ∀ x, algebraMap ℝ (Matrix n n ℂ) (a x) ≤ CFC.log (ρ x))
    (hupper : ∀ x, CFC.log (ρ x) ≤ algebraMap ℝ (Matrix n n ℂ) (a x+B))
    (hpair : ∀ x y, CFC.log (ρ x)-CFC.log (ρ y) ≤ algebraMap ℝ (Matrix n n ℂ) Δ) :
    informationVariance p ρ ≤
      SharpScalar.coefficient (B+Δ) * information p ρ - information p ρ ^ 2 := by
  have hs : ∀ x, Quantum.relativeVariance (ρ x) (averageState p ρ) +
      Quantum.relativeEntropy (ρ x) (averageState p ρ)^2 ≤
      SharpScalar.coefficient (B+Δ) * Quantum.relativeEntropy (ρ x) (averageState p ρ) := by
    intro x
    have hv := Quantum.faithful_state_variance_bound (hρ x)
      (averageState_posDef p ρ hp hunit hρ) (a x) B Δ (htrace x)
      (averageState_trace p ρ hunit htrace) (hlower x) (hupper x)
      (row_contrast_of_pairwise p ρ Δ hp hunit hρ hpair x)
    linarith
  have hb := sum_le_sum (s := (univ : Finset X)) (fun x _ =>
    mul_le_mul_of_nonneg_left (hs x) (hp x))
  have he : (∑ x, p x * (SharpScalar.coefficient (B+Δ) *
      Quantum.relativeEntropy (ρ x) (averageState p ρ))) =
      SharpScalar.coefficient (B+Δ) * information p ρ := by
    unfold information
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  rw [he] at hb
  exact sub_le_sub_right hb (information p ρ ^ 2)

/-- Fully quantum positive-order ensemble envelope, valid also for t>1. -/
theorem petz_moment_bound (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (a : X → ℝ) (B Δ t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosDef) (htrace : ∀ x, (ρ x).trace = 1)
    (hlower : ∀ x, algebraMap ℝ (Matrix n n ℂ) (a x) ≤ CFC.log (ρ x))
    (hupper : ∀ x, CFC.log (ρ x) ≤ algebraMap ℝ (Matrix n n ℂ) (a x+B))
    (hpair : ∀ x y, CFC.log (ρ x)-CFC.log (ρ y) ≤ algebraMap ℝ (Matrix n n ℂ) Δ) :
    petzMoment p ρ t ≤
      1 + SharpScalar.exponentialCoefficient t (B+Δ) * information p ρ := by
  have hs (x : X) := Quantum.faithful_state_petz_moment_bound (hρ x)
    (averageState_posDef p ρ hp hunit hρ) (a x) B Δ t ht (htrace x)
    (averageState_trace p ρ hunit htrace) (hlower x) (hupper x)
    (row_contrast_of_pairwise p ρ Δ hp hunit hρ hpair x)
  have hb := sum_le_sum (s := (univ : Finset X)) (fun x _ =>
    mul_le_mul_of_nonneg_left (hs x) (hp x))
  have he : (∑ x, p x * (1 + SharpScalar.exponentialCoefficient t (B+Δ) *
      Quantum.relativeEntropy (ρ x) (averageState p ρ))) =
      1 + SharpScalar.exponentialCoefficient t (B+Δ) * information p ρ := by
    simp only [mul_add, mul_one, sum_add_distrib, hunit, information]
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    ring
  rw [he] at hb
  exact hb

end
end InformationUnification.Channel
