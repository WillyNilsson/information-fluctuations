import InformationUnification.Capacity
import InformationUnification.SharpScalar
import Mathlib.Analysis.MeanInequalities

/-!
# Relative-entropy cost as the common resource measure

A finite reference law `q` and a nonnegative likelihood ratio `r` represent
the compared law `q*r`. Zero ratios are allowed: their reference mass has a
nonzero relative-entropy cost and must not disappear from the cost measure.
Theorems here connect bounded likelihood support, average cost budgets and
rare-event bounds. They make no assertion of novelty for the change of measure.
-/

namespace InformationUnification.InformationBudget
open Finset Real Extensions.Dispersion
noncomputable section

variable {I : Type*} [Fintype I]

structure LikelihoodLaw (q r : I → ℝ) : Prop where
  reference_nonneg : ∀ i, 0 ≤ q i
  ratio_nonneg : ∀ i, 0 ≤ r i
  reference_sum : ∑ i, q i = 1
  compared_sum : ∑ i, q i * r i = 1

def information (q r : I → ℝ) : ℝ := ∑ i, q i * phi (r i)
def costWeight (q r : I → ℝ) (i : I) : ℝ := q i * phi (r i) / information q r
def costRatioMoment (q r : I → ℝ) : ℝ := ∑ i, q i * phi (r i) * r i
def orderTwo (q r : I → ℝ) : ℝ := ∑ i, q i * r i ^ 2
def moment (q r : I → ℝ) (t : ℝ) : ℝ := ∑ i, q i * r i * (r i) ^ t

theorem information_nonneg {q r : I → ℝ} (h : LikelihoodLaw q r) :
    0 ≤ information q r :=
  sum_nonneg fun i _ => mul_nonneg (h.reference_nonneg i) (phi_nonneg _ (h.ratio_nonneg i))

theorem information_eq_relativeEntropy {q r : I → ℝ} (h : LikelihoodLaw q r) :
    information q r = ∑ i, q i * r i * log (r i) := by
  unfold information phi
  simp_rw [mul_add, mul_sub, mul_assoc]
  rw [sum_add_distrib, sum_sub_distrib]
  simp only [mul_one, h.reference_sum, h.compared_sum]
  ring

theorem costWeight_nonneg {q r : I → ℝ} (h : LikelihoodLaw q r) (i : I) :
    0 ≤ costWeight q r i :=
  div_nonneg (mul_nonneg (h.reference_nonneg i) (phi_nonneg _ (h.ratio_nonneg i)))
    (information_nonneg h)

theorem costWeight_sum {q r : I → ℝ} (hD : 0 < information q r) :
    ∑ i, costWeight q r i = 1 := by
  unfold costWeight
  rw [← sum_div]
  exact div_self hD.ne'

omit [Fintype I] in
/-- Even a zero-probability event under the compared law can have positive
cost under its reference law. This is the boundary case lost by naively
writing every cost as `P * (exp(-log r)-1+log r)`. -/
theorem zero_ratio_cost {q r : I → ℝ} {i : I} (hi : r i = 0) :
    q i * phi (r i) = q i := by simp [hi, phi]

theorem costWeight_ratio_moment {q r : I → ℝ} :
    ∑ i, costWeight q r i * r i = costRatioMoment q r / information q r := by
  simp only [costWeight, costRatioMoment, div_mul_eq_mul_div, sum_div]

/-- Exact change of measure for every divergence integrand vanishing at
likelihood ratio one. The continuous value of the quotient at one is
irrelevant because that atom has zero cost weight. -/
theorem cost_transfer_identity {q r : I → ℝ} (h : LikelihoodLaw q r)
    (hD : 0 < information q r) (f : ℝ → ℝ) (hf : f 1 = 0) :
    (∑ i, q i * f (r i)) = information q r *
      ∑ i, costWeight q r i * (f (r i) / phi (r i)) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hz : phi (r i) = 0
  · have hr : r i = 1 := (Capacity.phi_eq_zero_iff (h.ratio_nonneg i)).mp hz
    simp [hr, hf, phi, costWeight]
  · unfold costWeight
    field_simp [hz, hD.ne']

theorem second_moment_cost_identity {q r : I → ℝ} (h : LikelihoodLaw q r)
    (hD : 0 < information q r) :
    (∑ i, q i * r i * (log (r i))^2) = information q r *
      ∑ i, costWeight q r i * (r i * (log (r i))^2 / phi (r i)) := by
  simpa only [mul_assoc] using cost_transfer_identity h hD
    (fun z => z * (log z)^2) (by simp)

theorem variance_eq_cost_average {q r : I → ℝ} (h : LikelihoodLaw q r)
    (hD : 0 < information q r) :
    (∑ i, q i * r i * (log (r i) - information q r)^2) =
      information q r * (∑ i, costWeight q r i *
        (r i * (log (r i))^2 / phi (r i))) - information q r ^ 2 := by
  have he : (∑ i, q i * r i * (log (r i) - information q r)^2) =
      (∑ i, q i * r i * (log (r i))^2) - information q r ^ 2 := by
    have hp : (∑ i, q i * r i * (log (r i) - information q r)^2) =
        (∑ i, q i * r i * (log (r i))^2) -
          2 * information q r * (∑ i, q i * r i * log (r i)) +
          information q r ^ 2 * (∑ i, q i * r i) := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [hp, ← information_eq_relativeEntropy h, h.compared_sum]
    ring
  rw [he, second_moment_cost_identity h hD]

theorem orderTwo_eq_one_add {q r : I → ℝ} (h : LikelihoodLaw q r) :
    orderTwo q r = 1 + ∑ i, q i * (r i - 1)^2 := by
  have he : (∑ i, q i * (r i - 1)^2) =
      orderTwo q r - 2 * (∑ i, q i * r i) + ∑ i, q i := by
    unfold orderTwo
    simp_rw [sub_sq, mul_add, mul_sub, one_pow, mul_one]
    rw [sum_add_distrib, sum_sub_distrib, mul_sum]
    congr 1
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  rw [he, h.compared_sum, h.reference_sum]
  ring

/-- The same proved affine majorant used for capacity applies to any
likelihood law with this relative-entropy cost budget. -/
theorem orderTwo_bound_from_cost {q r : I → ℝ} (h : LikelihoodLaw q r)
    {d : ℝ} (hd : 1 < d) (hbudget : costRatioMoment q r ≤ information q r * d) :
    orderTwo q r ≤ 1 + information q r * ((d-1)^2 / phi d) := by
  obtain ⟨a,b,hb,hab,hs⟩ := Capacity.exists_chiSquare_majorant hd
  have hv := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
    mul_le_mul_of_nonneg_left (hs (r i) (h.ratio_nonneg i)) (h.reference_nonneg i))
  have he : (∑ i, q i * ((a + b*r i) * phi (r i))) =
      a * information q r + b * costRatioMoment q r := by
    unfold information costRatioMoment
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he] at hv
  rw [orderTwo_eq_one_add h]
  have hb' := mul_le_mul_of_nonneg_left hbudget hb.le
  have ht : a * information q r + b * (information q r * d) =
      information q r * ((d-1)^2 / phi d) := by rw [← hab]; ring
  linarith

theorem support_implies_cost_budget {q r : I → ℝ} (h : LikelihoodLaw q r)
    {d : ℝ} (hr : ∀ i, r i ≤ d) :
    costRatioMoment q r ≤ information q r * d := by
  unfold costRatioMoment information
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i)
    (mul_nonneg (h.reference_nonneg i) (phi_nonneg _ (h.ratio_nonneg i)))

/-- The log-likelihood representation of the physical argument induces
exactly the same nonnegative relative-entropy cost. -/
theorem exp_cost_identity (p u : ℝ) :
    (p * exp (-u)) * phi (exp u) = p * SharpScalar.remainder u := by
  have he : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
  unfold phi SharpScalar.remainder
  rw [log_exp]
  calc
    _ = p * (exp (-u) * exp u) * u - p * (exp (-u) * exp u) + p * exp (-u) := by ring
    _ = _ := by rw [he]; ring

theorem likelihoodLaw_of_logLikelihood (p U : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hnorm : ∑ i, p i * exp (-U i) = 1) :
    LikelihoodLaw (fun i => p i * exp (-U i)) (fun i => exp (U i)) := by
  refine ⟨fun i => mul_nonneg (hp i) (exp_pos _).le, fun i => (exp_pos _).le, hnorm, ?_⟩
  convert hp1 using 1
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, ← exp_add]
  simp

theorem logLikelihood_information (p U : I → ℝ)
    (hp1 : ∑ i, p i = 1) (hnorm : ∑ i, p i * exp (-U i) = 1) :
    information (fun i => p i * exp (-U i)) (fun i => exp (U i)) =
      ∑ i, p i * U i := by
  unfold information
  simp only [exp_cost_identity, SharpScalar.remainder, mul_add, mul_sub, mul_one,
    sum_add_distrib, sum_sub_distrib, hnorm, hp1, sub_self, zero_add]

/-- A finite-event information tail bound with no positive-cell hypothesis. -/
theorem information_tail_bound {q r : I → ℝ} (h : LikelihoodLaw q r)
    (s : Finset I) {k : ℝ} (hk : 1 < k) (hs : ∀ i ∈ s, k ≤ log (r i)) :
    ∑ i ∈ s, q i * r i ≤ information q r / (k-1) := by
  have hpoint : ∀ i ∈ s, q i * r i * (k-1) ≤ q i * phi (r i) := by
    intro i hi
    calc
      _ = q i * (r i * (k-1)) := by ring
      _ ≤ q i * phi (r i) := by
        apply mul_le_mul_of_nonneg_left _ (h.reference_nonneg i)
        have hh := mul_le_mul_of_nonneg_left (hs i hi) (h.ratio_nonneg i)
        unfold phi
        linarith
  have hb := sum_le_sum hpoint
  have htotal : (∑ i ∈ s, q i * phi (r i)) ≤ information q r :=
    sum_le_univ_sum_of_nonneg (fun i => mul_nonneg (h.reference_nonneg i)
      (phi_nonneg _ (h.ratio_nonneg i)))
  apply (le_div_iff₀ (by linarith : 0 < k-1)).mpr
  rw [sum_mul]
  exact hb.trans htotal

omit [Fintype I] in
/-- Weighted Hölder interpolation, stated in the variables used by the
information-law argument. This includes the endpoint `t = 1`. -/
theorem fractional_event_bound (w r : I → ℝ) (s : Finset I)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∑ i ∈ s, w i * (r i)^t ≤
      (∑ i ∈ s, w i)^(1-t) * (∑ i ∈ s, w i * r i)^t := by
  have hh := Real.inner_le_weight_mul_Lp_of_nonneg s
    ((one_le_inv₀ ht).mpr ht1) w (fun i => (r i)^t) hw
    (fun i => Real.rpow_nonneg (hr i) t)
  simp only [inv_inv] at hh
  convert hh using 2
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← Real.rpow_mul (hr i), mul_inv_cancel₀ ht.ne', Real.rpow_one]

/-- A finite nonasymptotic bound from information and an order-two budget.
It is the complete scalar upper-bound step behind the quantum asymptotic
envelope; no capacity-optimality assumption is used. -/
theorem fractional_moment_bound {q r : I → ℝ} (h : LikelihoodLaw q r)
    {t k d : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hk : 1 < k)
    (hsecond : orderTwo q r ≤ d) :
    moment q r t ≤ (exp k)^t +
      (information q r / (k-1))^(1-t) * d^t := by
  classical
  let s : Finset I := univ.filter (fun i => k ≤ log (r i))
  let u : Finset I := univ.filter (fun i => ¬ k ≤ log (r i))
  let w : I → ℝ := fun i => q i * r i
  have hw : ∀ i, 0 ≤ w i := fun i => mul_nonneg (h.reference_nonneg i) (h.ratio_nonneg i)
  have htail := information_tail_bound h s hk (fun i hi => (mem_filter.mp hi).2)
  have hsecond' : (∑ i ∈ s, w i * r i) ≤ d := by
    have hh := sum_le_univ_sum_of_nonneg (s := s)
      (fun i => mul_nonneg (hw i) (h.ratio_nonneg i))
    have he : (∑ i, w i * r i) = orderTwo q r := by
      apply sum_congr rfl
      intro i _
      dsimp [w]
      ring
    rw [he] at hh
    exact hh.trans hsecond
  have hs : (∑ i ∈ s, w i * (r i)^t) ≤
      (information q r / (k-1))^(1-t) * d^t := by
    apply (fractional_event_bound w r s hw h.ratio_nonneg ht ht1).trans
    apply mul_le_mul
    · exact Real.rpow_le_rpow (sum_nonneg fun i _ => hw i) htail (by linarith)
    · exact Real.rpow_le_rpow (sum_nonneg fun i _ => mul_nonneg (hw i) (h.ratio_nonneg i))
        hsecond' ht.le
    · exact Real.rpow_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) (h.ratio_nonneg i)) _
    · exact Real.rpow_nonneg (div_nonneg (information_nonneg h) (by linarith)) _
  have hu : (∑ i ∈ u, w i * (r i)^t) ≤ (exp k)^t := by
    have hi : ∀ i ∈ u, r i ≤ exp k := by
      intro i hi
      by_cases hz : r i = 0
      · rw [hz]; exact (exp_pos k).le
      have hr : 0 < r i := lt_of_le_of_ne (h.ratio_nonneg i) (Ne.symm hz)
      have hlog : log (r i) < k := lt_of_not_ge (mem_filter.mp hi).2
      calc r i = exp (log (r i)) := (exp_log hr).symm
           _ ≤ exp k := exp_le_exp.mpr hlog.le
    have hh := sum_le_sum (s := u) fun i hi' =>
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h.ratio_nonneg i) (hi i hi') ht.le) (hw i)
    rw [← sum_mul] at hh
    have hw1 : (∑ i ∈ u, w i) ≤ 1 := by
      exact (sum_le_univ_sum_of_nonneg hw).trans_eq h.compared_sum
    exact hh.trans ((mul_le_mul_of_nonneg_right hw1 (Real.rpow_nonneg (exp_pos k).le t)).trans_eq (one_mul _))
  have hsplit : moment q r t = (∑ i ∈ s, w i * (r i)^t) +
      (∑ i ∈ u, w i * (r i)^t) := by
    exact (sum_filter_add_sum_filter_not univ (fun i => k ≤ log (r i))
      (fun i => w i * (r i)^t)).symm
  rw [hsplit]
  linarith

end
end InformationUnification.InformationBudget
