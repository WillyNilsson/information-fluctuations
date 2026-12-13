import InformationUnification.ClassicalAsymptotics
import InformationUnification.QuantumSupport

/-!
# Small-information moment bounds with the dimension-minus-one budget

An elementary Hellinger/KL comparison controls the second moment below a
likelihood threshold. Subtracting that compulsory unit contribution from
the dimension budget gives the sharp `d-1` leading resource for small
information. No Pinsker inequality or assumed concentration statement is
used.
-/

namespace InformationUnification.SmallCapacity
open Finset Real Filter Extensions.Dispersion
open scoped Topology
open InformationUnification.InformationBudget InformationUnification.CapacityFractional
noncomputable section

theorem phi_sqrt_bound {r : ℝ} (hr : 0 ≤ r) : (sqrt r-1)^2 ≤ phi r := by
  have he : phi r-(sqrt r-1)^2=2*sqrt r*phi (sqrt r) := by
    calc
      _ = (r-(sqrt r)^2)*(log r-1)+2*sqrt r*phi (sqrt r) := by
        unfold phi
        rw [log_sqrt hr]
        ring
      _ = _ := by rw [sq_sqrt hr]; ring
  have hn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (sqrt_nonneg r))
    (phi_nonneg (sqrt r) (sqrt_nonneg r))
  linarith

/-- A pointwise form of the compulsory unit second-moment contribution. -/
theorem first_le_second_add_cost {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    r ≤ r^2+δ+phi r/δ := by
  have hstep : r-r^2 ≤ 2*(1-sqrt r) := by
    nlinarith [sq_nonneg (r-1),sq_nonneg (sqrt r-1),sq_sqrt hr]
  have hm := mul_le_mul_of_nonneg_left hstep hδ.le
  have hlast : 2*δ*(1-sqrt r) ≤ δ^2+phi r := by
    nlinarith [phi_sqrt_bound hr,sq_nonneg (sqrt r-1+δ)]
  have he : r^2+δ+phi r/δ=(δ*r^2+δ^2+phi r)/δ := by
    field_simp [hδ.ne']
  rw [he]
  apply (le_div_iff₀ hδ).mpr
  nlinarith

theorem powerRemainder_nonneg {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    0 ≤ powerRemainder t r := by
  have hh := one_add_mul_self_le_rpow_one_add
    (s := r-1) (by linarith : -1 ≤ r-1) (p := 1+t) (by linarith : 1 ≤ 1+t)
  rw [show 1+(r-1)=r by ring] at hh
  unfold powerRemainder
  linarith

variable {I : Type*} [Fintype I] {q r : I → ℝ}

theorem event_first_le_second_add_cost (h : LikelihoodLaw q r)
    (u : Finset I) {δ : ℝ} (hδ : 0 < δ) :
    (∑ i ∈ u, q i*r i) ≤ (∑ i ∈ u, q i*r i^2)+δ+information q r/δ := by
  have hpoint := sum_le_sum (s := u) fun i _ => mul_le_mul_of_nonneg_left
    (first_le_second_add_cost (h.ratio_nonneg i) hδ) (h.reference_nonneg i)
  have href : (∑ i ∈ u, q i) ≤ 1 :=
    (sum_le_univ_sum_of_nonneg h.reference_nonneg).trans_eq h.reference_sum
  have hcost : (∑ i ∈ u, q i*phi (r i)) ≤ information q r :=
    sum_le_univ_sum_of_nonneg (fun i => mul_nonneg (h.reference_nonneg i)
      (phi_nonneg _ (h.ratio_nonneg i)))
  have he : (∑ i ∈ u, q i*(r i^2+δ+phi (r i)/δ)) =
      (∑ i ∈ u, q i*r i^2)+δ*(∑ i ∈ u, q i)+(∑ i ∈ u, q i*phi (r i))/δ := by
    simp_rw [mul_add,← mul_div_assoc]
    rw [sum_add_distrib,sum_add_distrib,← sum_div,← sum_mul]
    ring
  rw [he] at hpoint
  have hb := mul_le_mul_of_nonneg_left href hδ.le
  have hd := div_le_div_of_nonneg_right hcost hδ.le
  linarith

theorem ratio_ge_exp_of_log (h : LikelihoodLaw q r) {i : I} {k : ℝ}
    (hk : 0 < k) (hi : k ≤ log (r i)) : exp k ≤ r i := by
  have hr0 : r i ≠ 0 := by
    intro hz
    rw [hz,log_zero] at hi
    linarith
  have hr : 0 < r i := lt_of_le_of_ne (h.ratio_nonneg i) (Ne.symm hr0)
  calc
    exp k ≤ exp (log (r i)) := exp_le_exp.mpr hi
    _ = r i := exp_log hr

theorem reference_tail_bound (h : LikelihoodLaw q r) (s : Finset I)
    {k : ℝ} (hk : 1 < k) (hs : ∀ i ∈ s, k ≤ log (r i)) :
    (∑ i ∈ s, q i) ≤ information q r/(k-1)/exp k := by
  have hh := sum_le_sum (s := s) fun i hi =>
    mul_le_mul_of_nonneg_left (ratio_ge_exp_of_log h (zero_lt_one.trans hk) (hs i hi))
      (h.reference_nonneg i)
  have ht := information_tail_bound h s hk hs
  apply (le_div_iff₀ (exp_pos k)).mpr
  rw [sum_mul]
  exact hh.trans ht

def tailSecondBudget (d C k δ : ℝ) : ℝ := d-1+δ+C/δ+C/(k-1)

theorem tail_second_bound (h : LikelihoodLaw q r) {d k δ : ℝ}
    (hk : 1 < k) (hδ : 0 < δ) (hsecond : orderTwo q r ≤ d) :
    (∑ i ∈ univ.filter (fun i => k ≤ log (r i)), q i*r i^2) ≤
      tailSecondBudget d (information q r) k δ := by
  classical
  let s := univ.filter (fun i => k ≤ log (r i))
  let u := univ.filter (fun i => ¬ k ≤ log (r i))
  have hf : (∑ i ∈ s, q i*r i)+(∑ i ∈ u, q i*r i)=1 :=
    (sum_filter_add_sum_filter_not univ (fun i => k ≤ log (r i))
      (fun i => q i*r i)).trans h.compared_sum
  have hs : (∑ i ∈ s, q i*r i^2)+(∑ i ∈ u, q i*r i^2)=orderTwo q r :=
    sum_filter_add_sum_filter_not univ (fun i => k ≤ log (r i)) (fun i => q i*r i^2)
  have ht := information_tail_bound h s hk (fun i hi => (mem_filter.mp hi).2)
  have hhead := event_first_le_second_add_cost h u hδ
  change (∑ i ∈ s, q i*r i^2) ≤ tailSecondBudget d (information q r) k δ
  unfold tailSecondBudget
  linarith

theorem likelihood_remainder_identity (h : LikelihoodLaw q r) {t : ℝ} (ht : 0 ≤ t) :
    InformationBudget.moment q r t-1 = ∑ i, q i*powerRemainder t (r i) := by
  have he : ∀ i, q i*powerRemainder t (r i)=
      q i*r i*(r i)^t-(1+t)*(q i*r i)+t*q i := by
    intro i
    unfold powerRemainder
    rw [Real.rpow_add_of_nonneg (h.ratio_nonneg i) zero_le_one ht,Real.rpow_one]
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,h.compared_sum,h.reference_sum]
  unfold InformationBudget.moment
  ring

/-- A full finite excess bound with the corrected tail second-moment
budget. The positive scalar majorant and finite Hölder inequality are
proved inputs, not assumed analytic conclusions. -/
theorem finite_excess_bound (h : LikelihoodLaw q r) {d k δ t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hk : 1 < k) (hδ : 0 < δ)
    (hsecond : orderTwo q r ≤ d) :
    InformationBudget.moment q r t-1 ≤
      information q r*coefficient t (exp k)+
      (information q r/(k-1))^(1-t)*(tailSecondBudget d (information q r) k δ)^t+
      t*(information q r/(k-1)/exp k) := by
  classical
  let s := univ.filter (fun i => k ≤ log (r i))
  let u := univ.filter (fun i => ¬ k ≤ log (r i))
  let w : I → ℝ := fun i => q i*r i
  have hw (i : I) : 0 ≤ w i := mul_nonneg (h.reference_nonneg i) (h.ratio_nonneg i)
  have hslog (i : I) (hi : i ∈ s) : k ≤ log (r i) := (mem_filter.mp hi).2
  have htail := information_tail_bound h s hk hslog
  have hsecond' := tail_second_bound h hk hδ hsecond
  have hsecondw : (∑ i ∈ s, w i*r i) ≤ tailSecondBudget d (information q r) k δ := by
    convert hsecond' using 1
    apply sum_congr rfl
    intro i _
    dsimp [w]
    ring
  have hA : 0 ≤ tailSecondBudget d (information q r) k δ :=
    (sum_nonneg (fun i _ => mul_nonneg (hw i) (h.ratio_nonneg i))).trans hsecondw
  have htailMoment : (∑ i ∈ s, w i*(r i)^t) ≤
      (information q r/(k-1))^(1-t)*(tailSecondBudget d (information q r) k δ)^t := by
    apply (fractional_event_bound w r s hw h.ratio_nonneg ht ht1).trans
    apply mul_le_mul
    · exact Real.rpow_le_rpow (sum_nonneg (fun i _ => hw i)) htail (by linarith)
    · exact Real.rpow_le_rpow (sum_nonneg (fun i _ => mul_nonneg (hw i) (h.ratio_nonneg i)))
        hsecondw ht.le
    · exact Real.rpow_nonneg (sum_nonneg (fun i _ => mul_nonneg (hw i) (h.ratio_nonneg i))) t
    · exact Real.rpow_nonneg (div_nonneg (information_nonneg h) (by linarith)) (1-t)
  have htailF : (∑ i ∈ s, q i*powerRemainder t (r i)) ≤
      (information q r/(k-1))^(1-t)*(tailSecondBudget d (information q r) k δ)^t+
        t*(information q r/(k-1)/exp k) := by
    have hp : (∑ i ∈ s, q i*powerRemainder t (r i)) ≤
        (∑ i ∈ s, w i*(r i)^t)+t*(∑ i ∈ s, q i) := by
      calc
        _ ≤ ∑ i ∈ s, (w i*(r i)^t+t*q i) := by
          apply sum_le_sum
          intro i _
          unfold powerRemainder
          rw [Real.rpow_add_of_nonneg (h.ratio_nonneg i) zero_le_one ht.le,Real.rpow_one]
          have hn := mul_nonneg (h.reference_nonneg i)
            (mul_nonneg (by linarith : 0 ≤ 1+t) (h.ratio_nonneg i))
          dsimp [w]
          nlinarith
        _ = _ := by rw [sum_add_distrib,mul_sum]
    have hq := mul_le_mul_of_nonneg_left (reference_tail_bound h s hk hslog) ht.le
    linarith
  have hexp : 1 < exp k := by simpa using exp_lt_exp.mpr (zero_lt_one.trans hk)
  obtain ⟨a,b,hb,hab,hscalar⟩ := exists_scalar_majorant ht ht1 hexp
  have hcoef : 0 ≤ coefficient t (exp k) :=
    div_nonneg (powerRemainder_nonneg ht.le (exp_pos _).le) (phi_nonneg _ (exp_pos _).le)
  have hhead : (∑ i ∈ u, q i*powerRemainder t (r i)) ≤
      information q r*coefficient t (exp k) := by
    have hp : (∑ i ∈ u, q i*powerRemainder t (r i)) ≤
        coefficient t (exp k)*(∑ i ∈ u, q i*phi (r i)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have hr : r i ≤ exp k := by
        by_cases hz : r i=0
        · rw [hz]; exact (exp_pos _).le
        have hr0 : 0 < r i := lt_of_le_of_ne (h.ratio_nonneg i) (Ne.symm hz)
        have hlog : log (r i) < k := lt_of_not_ge (mem_filter.mp hi).2
        exact (exp_log hr0).symm.trans_le (exp_le_exp.mpr hlog.le)
      have hs := hscalar (r i) (h.ratio_nonneg i)
      have hline : a+b*r i ≤ coefficient t (exp k) := by rw [← hab]; nlinarith
      have hh := hs.trans (mul_le_mul_of_nonneg_right hline (phi_nonneg _ (h.ratio_nonneg i)))
      simpa only [mul_assoc,mul_left_comm] using
        mul_le_mul_of_nonneg_left hh (h.reference_nonneg i)
    have hc : (∑ i ∈ u, q i*phi (r i)) ≤ information q r :=
      sum_le_univ_sum_of_nonneg (fun i => mul_nonneg (h.reference_nonneg i)
        (phi_nonneg _ (h.ratio_nonneg i)))
    exact hp.trans ((mul_le_mul_of_nonneg_left hc hcoef).trans_eq (mul_comm _ _))
  rw [likelihood_remainder_identity h ht.le]
  have hsplit := sum_filter_add_sum_filter_not univ (fun i => k ≤ log (r i))
    (fun i => q i*powerRemainder t (r i))
  change (∑ i ∈ s, q i*powerRemainder t (r i))+
    (∑ i ∈ u, q i*powerRemainder t (r i)) = _ at hsplit
  linarith

end
end InformationUnification.SmallCapacity
