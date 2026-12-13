import InformationUnification.CapacityOptimality

/-!
# Arbitrary capacity-achieving priors, including unused symbols

This module restricts a finite channel to the positive support of its
maximizing prior and induced output. All sums, competing priors, mutual
information, and the order-two moment are transported explicitly. The
interior optimality theorem then supplies row balance on the restriction.
-/

namespace InformationUnification.CapacitySupport

open Finset Real
open InformationUnification.Capacity InformationUnification.CapacityOptimality
open Extensions.Dispersion

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Inputs actually used by the specified prior. -/
abbrev Active (p : X → ℝ) := {i : X // 0 < p i}

/-- Outputs actually used by the specified prior and channel. -/
abbrev Used (p : X → ℝ) (W : X → Y → ℝ) := {j : Y // 0 < outputLaw p W j}

def restrictedPrior (p : X → ℝ) (i : Active p) : ℝ := p i

def restrictedChannel (p : X → ℝ) (W : X → Y → ℝ)
    (i : Active p) (j : Used p W) : ℝ := W i j

/-- Extend a competitor on the active input alphabet by zero. -/
def extendedPrior (p : X → ℝ) (r : Active p → ℝ) (i : X) : ℝ :=
  if h : 0 < p i then r ⟨i, h⟩ else 0

private lemma sum_subtype_support {A : Type*} [Fintype A] (s : A → Prop)
    [DecidablePred s] (f : A → ℝ) (hz : ∀ a, ¬s a → f a = 0) :
    (∑ a : {a // s a}, f a) = ∑ a, f a := by
  have hh := Fintype.sum_subtype_add_sum_subtype s f
  have he : (∑ a : {a // ¬s a}, f a) = 0 :=
    sum_eq_zero (fun a _ => hz a a.property)
  simpa only [he, add_zero] using hh

omit [Fintype X] in
private lemma zero_of_inactive (p : X → ℝ) (hp : ∀ i, 0 ≤ p i)
    (i : X) (hi : ¬0 < p i) : p i = 0 :=
  le_antisymm (le_of_not_gt hi) (hp i)

omit [Fintype X] in
theorem extendedPrior_on_active (p : X → ℝ) (r : Active p → ℝ) (i : Active p) :
    extendedPrior p r i = r i := by
  simp [extendedPrior, i.property]

omit [Fintype X] in
theorem extended_restricted_prior (p : X → ℝ) (hp : ∀ i, 0 ≤ p i) :
    extendedPrior p (restrictedPrior p) = p := by
  funext i
  by_cases hi : 0 < p i
  · simp [extendedPrior, hi, restrictedPrior]
  · simp [extendedPrior, zero_of_inactive p hp i hi]

theorem extendedPrior_sum (p : X → ℝ) (r : Active p → ℝ) :
    (∑ i, extendedPrior p r i) = ∑ i, r i := by
  have hh := sum_subtype_support (fun i => 0 < p i) (extendedPrior p r)
    (fun i hi => by simp [extendedPrior, hi])
  simpa only [extendedPrior_on_active] using hh.symm

omit [Fintype X] in
theorem extendedPrior_nonneg (p : X → ℝ) (r : Active p → ℝ)
    (hr : ∀ i, 0 ≤ r i) : ∀ i, 0 ≤ extendedPrior p r i := by
  intro i
  by_cases hi : 0 < p i
  · simpa [extendedPrior, hi] using hr ⟨i, hi⟩
  · simp [extendedPrior, hi]

theorem restrictedPrior_sum (p : X → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hps : ∑ i, p i = 1) : (∑ i, restrictedPrior p i) = 1 := by
  exact (sum_subtype_support (fun i => 0 < p i) p
    (zero_of_inactive p hp)).trans hps

omit [Fintype Y] in
/-- An active row cannot assign positive mass to an unused output. -/
theorem transition_zero_on_unused (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, 0 ≤ W i j)
    (i : Active p) (j : Y) (hj : ¬0 < outputLaw p W j) : W i j = 0 := by
  have hcell : p i * W i j ≤ outputLaw p W j :=
    single_le_sum (fun k _ => mul_nonneg (hp k) (hw k j)) (mem_univ i.val)
  have hle : p i * W i j ≤ 0 := hcell.trans (le_of_not_gt hj)
  have hwle : W i j ≤ 0 :=
    le_of_not_gt (fun h => (not_lt_of_ge hle) (mul_pos i.property h))
  exact le_antisymm hwle (hw i j)

theorem restrictedChannel_rows (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, 0 ≤ W i j)
    (hws : ∀ i, ∑ j, W i j = 1) (i : Active p) :
    (∑ j, restrictedChannel p W i j) = 1 := by
  exact (sum_subtype_support (fun j => 0 < outputLaw p W j) (W i)
    (transition_zero_on_unused p W hp hw i)).trans (hws i)

omit [Fintype Y] in
/-- Output probabilities commute with restriction and zero extension. -/
theorem restricted_output_extended (p : X → ℝ) (W : X → Y → ℝ)
    (r : Active p → ℝ) (j : Used p W) :
    outputLaw r (restrictedChannel p W) j = outputLaw (extendedPrior p r) W j := by
  have hh := sum_subtype_support (fun i => 0 < p i)
    (fun i => extendedPrior p r i * W i j)
    (fun i hi => by simp [extendedPrior, hi])
  simpa only [outputLaw, restrictedChannel, extendedPrior_on_active] using hh

omit [Fintype Y] in
theorem restricted_output (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (j : Used p W) :
    outputLaw (restrictedPrior p) (restrictedChannel p W) j = outputLaw p W j := by
  rw [restricted_output_extended, extended_restricted_prior p hp]

/-- Generic joint-law sums are preserved by deleting inactive inputs and unused outputs. -/
theorem restricted_joint_sum (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, 0 ≤ W i j)
    (r : Active p → ℝ) (f : X → Y → ℝ) :
    (∑ i : Active p, ∑ j : Used p W, r i * W i j * f i j) =
      ∑ i, ∑ j, extendedPrior p r i * W i j * f i j := by
  calc
    _ = ∑ i : Active p, ∑ j : Y, extendedPrior p r i * W i j * f i j := by
      apply sum_congr rfl
      intro i _
      rw [extendedPrior_on_active]
      apply sum_subtype_support (fun j => 0 < outputLaw p W j)
        (fun j => r i * W i j * f i j)
      intro j hj
      rw [transition_zero_on_unused p W hp hw i j hj]
      ring
    _ = _ := by
      apply sum_subtype_support (fun i => 0 < p i)
        (fun i => ∑ j, extendedPrior p r i * W i j * f i j)
      intro i hi
      simp [extendedPrior, hi]

/-- Every competing active prior has exactly the same information after
zero extension to the original channel. -/
theorem mutualInformation_restriction (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, 0 ≤ W i j) (r : Active p → ℝ) :
    mutualInformation r (restrictedChannel p W) =
      mutualInformation (extendedPrior p r) W := by
  unfold mutualInformation
  simp_rw [restricted_output_extended]
  exact restricted_joint_sum p W hp hw r
    (fun i j => log (W i j / outputLaw (extendedPrior p r) W j))

theorem mutualInformation_restricted_prior (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, 0 ≤ W i j) :
    mutualInformation (restrictedPrior p) (restrictedChannel p W) = mutualInformation p W := by
  rw [mutualInformation_restriction p W hp hw, extended_restricted_prior p hp]

/-- The order-two moment is unchanged by deleting zero-probability symbols. -/
theorem orderTwoMoment_restriction (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, 0 ≤ W i j) :
    orderTwoMoment (restrictedPrior p) (restrictedChannel p W)
      (outputLaw (restrictedPrior p) (restrictedChannel p W)) =
        orderTwoMoment p W (outputLaw p W) := by
  unfold orderTwoMoment
  simp_rw [restricted_output_extended]
  have hh := restricted_joint_sum p W hp hw (restrictedPrior p)
    (fun i j => W i j / outputLaw (extendedPrior p (restrictedPrior p)) W j)
  rw [extended_restricted_prior p hp] at hh ⊢
  exact hh

/-- Actual global optimality survives restriction to active inputs and used
outputs, and hence supplies the full balanced certificate there. -/
theorem balanced_restriction_of_optimizer (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hps : ∑ i, p i = 1)
    (hw : ∀ i j, 0 ≤ W i j) (hws : ∀ i, ∑ j, W i j = 1)
    (hopt : ∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i = 1) →
      mutualInformation r W ≤ mutualInformation p W) :
    Balanced (restrictedPrior p) (restrictedChannel p W)
      (outputLaw (restrictedPrior p) (restrictedChannel p W)) (mutualInformation p W) := by
  have hred := balanced_of_interior_optimizer (restrictedPrior p) (restrictedChannel p W)
    (fun i => i.property) (restrictedPrior_sum p hp hps)
    (fun i j => hw i j) (restrictedChannel_rows p W hp hw hws)
    (fun j => by rw [restricted_output p W hp]; exact j.property)
    (fun r hr hrs => by
      rw [mutualInformation_restriction p W hp hw,
        mutualInformation_restricted_prior p W hp hw]
      apply hopt (extendedPrior p r) (extendedPrior_nonneg p r hr)
      rw [extendedPrior_sum, hrs])
  rw [mutualInformation_restricted_prior p W hp hw] at hred
  exact hred

/-- Strict order-two finite-capacity envelope for any actual maximizing
prior. Zero input weights and unused outputs are fully covered. -/
theorem capacity_envelope_of_optimizer (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hps : ∑ i, p i = 1)
    (hw : ∀ i j, 0 ≤ W i j) (hws : ∀ i, ∑ j, W i j = 1)
    (hopt : ∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i = 1) →
      mutualInformation r W ≤ mutualInformation p W)
    (hc : 0 < mutualInformation p W) :
    orderTwoMoment p W (outputLaw p W) < 1 + mutualInformation p W *
      (((min (Fintype.card X) (Fintype.card Y) : ℕ)-1 : ℝ)^2 /
        phi (min (Fintype.card X) (Fintype.card Y) : ℕ)) := by
  have hb := balanced_restriction_of_optimizer p W hp hps hw hws hopt
  have hsizes := positive_capacity_alphabets hb hc
  have hdle : min (Fintype.card (Active p)) (Fintype.card (Used p W)) ≤
      min (Fintype.card X) (Fintype.card Y) :=
    min_le_min (Fintype.card_subtype_le _) (Fintype.card_subtype_le _)
  have hd : (1:ℝ) < (min (Fintype.card X) (Fintype.card Y) : ℕ) := by
    exact_mod_cast (lt_of_lt_of_le (lt_min hsizes.1 hsizes.2) hdle)
  have hm : (∑ i, ∑ j,
      ((restrictedPrior p i) * charge
        (outputLaw (restrictedPrior p) (restrictedChannel p W)) (restrictedChannel p W) i j) *
        ((restrictedChannel p W i j) /
          (outputLaw (restrictedPrior p) (restrictedChannel p W) j))) <
      (min (Fintype.card (Active p)) (Fintype.card (Used p W)) : ℕ) * mutualInformation p W := by
    rcases le_total (Fintype.card (Active p)) (Fintype.card (Used p W)) with h | h
    · rw [min_eq_left h]
      exact input_cost_moment_strict hb hc hsizes.1
    · rw [min_eq_right h]
      let _ : Nonempty (Used p W) := Fintype.card_pos_iff.mp (lt_trans Nat.zero_lt_one hsizes.2)
      exact output_cost_moment_strict hb hc
  have hdle' : ((min (Fintype.card (Active p)) (Fintype.card (Used p W)) : ℕ) : ℝ) ≤
      ((min (Fintype.card X) (Fintype.card Y) : ℕ) : ℝ) := by exact_mod_cast hdle
  have hm' := hm.trans_le (mul_le_mul_of_nonneg_right hdle' hc.le)
  have he := orderTwo_strict_bound_from_cost hb hd hm'
  rw [orderTwoMoment_restriction p W hp hw] at he
  exact he

/-- The zero-capacity endpoint is also preserved across all support changes. -/
theorem orderTwo_zero_capacity_of_optimizer (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hps : ∑ i, p i = 1)
    (hw : ∀ i j, 0 ≤ W i j) (hws : ∀ i, ∑ j, W i j = 1)
    (hopt : ∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i = 1) →
      mutualInformation r W ≤ mutualInformation p W)
    (hc : mutualInformation p W = 0) :
    orderTwoMoment p W (outputLaw p W) = 1 := by
  have hb := balanced_restriction_of_optimizer p W hp hps hw hws hopt
  have he := orderTwo_zero_capacity hb hc
  rw [orderTwoMoment_restriction p W hp hw] at he
  exact he

/-- The complete non-strict envelope, including capacity zero and arbitrary
unused symbols. No positivity or balance hypotheses beyond probability-law
normalization and actual global optimality are supplied. -/
theorem capacity_envelope_of_optimizer_le (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hps : ∑ i, p i = 1)
    (hw : ∀ i j, 0 ≤ W i j) (hws : ∀ i, ∑ j, W i j = 1)
    (hopt : ∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i = 1) →
      mutualInformation r W ≤ mutualInformation p W) :
    orderTwoMoment p W (outputLaw p W) ≤ 1 + mutualInformation p W *
      (((min (Fintype.card X) (Fintype.card Y) : ℕ)-1 : ℝ)^2 /
        phi (min (Fintype.card X) (Fintype.card Y) : ℕ)) := by
  have hn := capacity_nonneg (balanced_restriction_of_optimizer p W hp hps hw hws hopt)
  rcases hn.eq_or_lt with hc | hc
  · have hz := orderTwo_zero_capacity_of_optimizer p W hp hps hw hws hopt hc.symm
    rw [hz, ← hc]
    simp
  · exact (capacity_envelope_of_optimizer p W hp hps hw hws hopt hc).le

end
end InformationUnification.CapacitySupport
