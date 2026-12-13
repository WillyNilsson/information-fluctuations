import InformationUnification.Capacity
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# From actual Shannon optimality to the balanced certificate

An interior maximizing prior has equal row divergences. The proof uses a
two-sided feasible affine path and Fermat's theorem on the entropy form
of mutual information. No stationarity equation is assumed.
-/

namespace InformationUnification.CapacityOptimality

open Finset Real Filter
open scoped Topology
open InformationUnification.Capacity Extensions.Dispersion

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

private def rowLog (W : X → Y → ℝ) (i : X) : ℝ :=
  ∑ j, W i j * log (W i j)

private def entropyForm (p : X → ℝ) (W : X → Y → ℝ) : ℝ :=
  (∑ i, p i * rowLog W i) - ∑ j, outputLaw p W j * log (outputLaw p W j)

omit [Fintype X] in
private lemma row_divergence_eq (W : X → Y → ℝ) (q : Y → ℝ)
    (hq : ∀ j, 0 < q j) (i : X) :
    (∑ j, W i j * log (W i j / q j)) =
      rowLog W i - ∑ j, W i j * log (q j) := by
  unfold rowLog
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hw : W i j = 0
  · simp [hw]
  · rw [log_div hw (hq j).ne', mul_sub]

private lemma mutualInformation_eq_entropyForm (p : X → ℝ) (W : X → Y → ℝ)
    (hq : ∀ j, 0 < outputLaw p W j) :
    mutualInformation p W = entropyForm p W := by
  unfold mutualInformation
  calc
    _ = ∑ i, p i * (rowLog W i - ∑ j, W i j * log (outputLaw p W j)) := by
      simp_rw [mul_assoc, ← mul_sum, row_divergence_eq W _ hq]
    _ = entropyForm p W := by
      simp only [mul_sub, sum_sub_distrib]
      unfold entropyForm
      congr 1
      simp_rw [mul_sum, ← mul_assoc]
      rw [sum_comm]
      simp_rw [← sum_mul]
      rfl

private def path (p : X → ℝ) (x : X) (t : ℝ) (i : X) : ℝ := by
  classical
  exact (1-t)*p i + t*(if i=x then 1 else 0)

omit [Fintype X] in
private lemma path_zero (p : X → ℝ) (x : X) : path p x 0 = p := by
  classical
  funext i
  simp [path]

private lemma path_sum (p : X → ℝ) (hp : ∑ i, p i = 1) (x : X) (t : ℝ) :
    (∑ i, path p x t i) = 1 := by
  classical
  simp [path, sum_add_distrib, ← mul_sum, hp]

omit [Fintype Y] in
private lemma path_output (p : X → ℝ) (W : X → Y → ℝ) (x : X) (t : ℝ) (j : Y) :
    outputLaw (path p x t) W j = (1-t)*outputLaw p W j + t*W x j := by
  classical
  unfold outputLaw path
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  simp

omit [Fintype X] in
private lemma path_derivative [DecidableEq X] (p : X → ℝ) (x i : X) :
    HasDerivAt (fun t => path p x t i) ((if i=x then 1 else 0)-p i) 0 := by
  classical
  convert! (((hasDerivAt_id' (0:ℝ)).const_sub 1).mul_const (p i)).add
    ((hasDerivAt_id' (0:ℝ)).mul_const (if i=x then 1 else 0)) using 1
  · funext t
    by_cases hi : i=x <;> simp [path, hi]
  · ring

private def lineInformation (p : X → ℝ) (W : X → Y → ℝ) (x : X) (t : ℝ) : ℝ :=
  (1-t)*(∑ i, p i * rowLog W i) + t*rowLog W x -
    ∑ j, ((1-t)*outputLaw p W j+t*W x j) * log ((1-t)*outputLaw p W j+t*W x j)

private lemma lineInformation_eq_entropyForm (p : X → ℝ) (W : X → Y → ℝ)
    (x : X) (t : ℝ) : lineInformation p W x t = entropyForm (path p x t) W := by
  classical
  unfold lineInformation entropyForm
  simp_rw [path_output]
  congr 1
  unfold path
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  simp

private lemma lineInformation_zero (p : X → ℝ) (W : X → Y → ℝ)
    (hq : ∀ j, 0 < outputLaw p W j) (x : X) :
    lineInformation p W x 0 = mutualInformation p W := by
  rw [lineInformation_eq_entropyForm, path_zero, mutualInformation_eq_entropyForm p W hq]

omit [Fintype Y] in
private lemma output_path_derivative (p : X → ℝ) (W : X → Y → ℝ) (x : X) (j : Y) :
    HasDerivAt (fun t : ℝ => (1-t)*outputLaw p W j+t*W x j)
      (W x j-outputLaw p W j) 0 := by
  convert! (((hasDerivAt_id' (0:ℝ)).const_sub 1).mul_const (outputLaw p W j)).add
    ((hasDerivAt_id' (0:ℝ)).mul_const (W x j)) using 1
  ring

private lemma lineInformation_derivative (p : X → ℝ) (W : X → Y → ℝ)
    (hq : ∀ j, 0 < outputLaw p W j) (x : X) :
    HasDerivAt (lineInformation p W x)
      (rowLog W x - (∑ i, p i*rowLog W i) -
        ∑ j, (log (outputLaw p W j)+1)*(W x j-outputLaw p W j)) 0 := by
  have hrow := (((hasDerivAt_id' (0:ℝ)).const_sub 1).mul_const
    (∑ i, p i * rowLog W i)).add ((hasDerivAt_id' (0:ℝ)).mul_const (rowLog W x))
  have hs : HasDerivAt
      (fun t : ℝ => ∑ j, ((1-t)*outputLaw p W j+t*W x j) *
        log ((1-t)*outputLaw p W j+t*W x j))
      (∑ j, (log (outputLaw p W j)+1)*(W x j-outputLaw p W j)) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    have hp : (1-(0:ℝ))*outputLaw p W j+0*W x j ≠ 0 := by simpa using (hq j).ne'
    have hh := (Real.hasDerivAt_mul_log hp).comp 0 (output_path_derivative p W x j)
    convert! hh using 1
    simp
  convert! hrow.sub hs using 1
  ring

/-- Actual global maximization implies equal row divergences when the prior
is strictly positive and the induced output has no unused symbols. -/
theorem balanced_of_interior_optimizer (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 < p i) (hps : ∑ i, p i = 1)
    (hwn : ∀ i j, 0 ≤ W i j) (hws : ∀ i, ∑ j, W i j = 1)
    (hq : ∀ j, 0 < outputLaw p W j)
    (hopt : ∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i = 1) →
      mutualInformation r W ≤ mutualInformation p W) :
    Balanced p W (outputLaw p W) (mutualInformation p W) := by
  classical
  have hqs : (∑ j, outputLaw p W j) = 1 := by
    unfold outputLaw
    rw [sum_comm]
    simp_rw [← mul_sum, hws, mul_one]
    exact hps
  refine ⟨fun i => (hp i).le, hps, hwn, hws, hq, hqs, fun _ => rfl, ?_⟩
  intro x
  have hprior : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < path p x t i := by
    apply eventually_all.mpr
    intro i
    apply continuousAt_const.eventually_lt (path_derivative p x i).continuousAt
    simpa [path] using hp i
  have houtput : ∀ᶠ t : ℝ in 𝓝 0, ∀ j,
      0 < (1-t)*outputLaw p W j+t*W x j := by
    apply eventually_all.mpr
    intro j
    apply continuousAt_const.eventually_lt (output_path_derivative p W x j).continuousAt
    simpa using hq j
  have hm : IsLocalMax (lineInformation p W x) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, lineInformation p W x t ≤ lineInformation p W x 0
    filter_upwards [hprior, houtput] with t hpt hqt
    rw [lineInformation_zero p W hq x, lineInformation_eq_entropyForm]
    have hqt' : ∀ j, 0 < outputLaw (path p x t) W j := by
      intro j
      rw [path_output]
      exact hqt j
    rw [← mutualInformation_eq_entropyForm _ _ hqt']
    exact hopt (path p x t) (fun i => (hpt i).le) (path_sum p hps x t)
  have hz := hm.hasDerivAt_eq_zero (lineInformation_derivative p W hq x)
  have he : (∑ j, (log (outputLaw p W j)+1)*(W x j-outputLaw p W j)) =
      (∑ j, W x j * log (outputLaw p W j)) -
        ∑ j, outputLaw p W j * log (outputLaw p W j) := by
    simp_rw [add_mul, mul_sub, one_mul, sum_add_distrib, sum_sub_distrib]
    rw [hws, hqs]
    simp_rw [mul_comm (log _)]
    ring
  rw [he] at hz
  rw [row_divergence_eq W _ hq, mutualInformation_eq_entropyForm p W hq]
  unfold entropyForm
  linarith

/-- The strict finite order-two envelope for a true Shannon-maximizing
interior prior, without a supplied row-balance certificate. -/
theorem capacity_envelope_of_interior_optimizer (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 < p i) (hps : ∑ i, p i = 1)
    (hwn : ∀ i j, 0 ≤ W i j) (hws : ∀ i, ∑ j, W i j = 1)
    (hq : ∀ j, 0 < outputLaw p W j)
    (hopt : ∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i = 1) →
      mutualInformation r W ≤ mutualInformation p W)
    (hc : 0 < mutualInformation p W) :
    orderTwoMoment p W (outputLaw p W) < 1 + mutualInformation p W *
      (((min (Fintype.card X) (Fintype.card Y) : ℕ)-1 : ℝ)^2 /
        phi (min (Fintype.card X) (Fintype.card Y) : ℕ)) :=
  finite_classical_capacity_envelope
    (balanced_of_interior_optimizer p W hp hps hwn hws hq hopt) hc

end
end InformationUnification.CapacityOptimality
