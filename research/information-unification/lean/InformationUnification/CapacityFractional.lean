import InformationUnification.CapacitySupport
import InformationUnification.CapacityIntegral

/-!
# Finite-channel aggregation for fractional likelihood moments

The channel definitions retain arbitrary input priors and zero transition
probabilities. The supporting-affine aggregation is an explicit intermediate
lemma; the final scalar theorem is supplied by the separately proved real
Stieltjes integral argument.
-/

namespace InformationUnification.CapacityFractional
open Finset Real Extensions.Dispersion
open InformationUnification.Capacity InformationUnification.CapacitySupport
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Positive-order likelihood moment under the actual channel joint law. -/
def moment (p : X → ℝ) (W : X → Y → ℝ) (q : Y → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, p i*W i j*(W i j/q j)^t

def powerRemainder (t r : ℝ) : ℝ := r^(1+t)-(1+t)*r+t

def coefficient (t d : ℝ) : ℝ := powerRemainder t d/phi d

def remainderMoment (p : X → ℝ) (W : X → Y → ℝ) (q : Y → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, p i*q j*powerRemainder t (W i j/q j)

variable {p : X → ℝ} {W : X → Y → ℝ} {q : Y → ℝ} {C : ℝ}

theorem moment_one : moment p W q 1 = orderTwoMoment p W q := by
  simp [moment, orderTwoMoment]

theorem moment_eq_one_add_remainder (h : Balanced p W q C)
    {t : ℝ} (ht : 0 ≤ t) : moment p W q t = 1+remainderMoment p W q t := by
  have he : remainderMoment p W q t = moment p W q t-1 := by
    calc
      _ = ∑ i, ∑ j, (p i*W i j*(W i j/q j)^t -
          (1+t)*(p i*W i j)+t*(p i*q j)) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        unfold powerRemainder
        rw [Real.rpow_add_of_nonneg (div_nonneg (h.wn i j) (h.qp j).le)
          zero_le_one ht, Real.rpow_one]
        field_simp [(h.qp j).ne']
      _ = _ := by
        unfold moment
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
        simp_rw [h.ws, h.qs]
        simp only [mul_one, h.ps]
        ring
  linarith

theorem remainder_affine_bound (h : Balanced p W q C) {t a b : ℝ}
    (hs : ∀ r : ℝ, 0 ≤ r → powerRemainder t r ≤ (a+b*r)*phi r) :
    remainderMoment p W q t ≤ a*C+b*
      (∑ i, ∑ j, (p i*charge q W i j)*(W i j/q j)) := by
  calc
    _ ≤ ∑ i, ∑ j, (a*(p i*charge q W i j)+b*((p i*charge q W i j)*(W i j/q j))) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hh := mul_le_mul_of_nonneg_left
        (hs (W i j/q j) (div_nonneg (h.wn i j) (h.qp j).le))
        (mul_nonneg (h.pn i) (h.qp j).le)
      exact hh.trans_eq (by unfold charge; ring)
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum]
      have htotal := total_cost h
      simp only [← mul_sum] at htotal
      rw [htotal]

/-- An algebraic aggregation step. Its affine inequality is explicitly a
premise here; unconditional exports use the proved scalar majorant. -/
theorem moment_bound_from_affine (h : Balanced p W q C) {t d a b : ℝ}
    (ht : 0 ≤ t) (hb : 0 ≤ b) (hab : a+b*d=coefficient t d)
    (hs : ∀ r : ℝ, 0 ≤ r → powerRemainder t r ≤ (a+b*r)*phi r)
    (hm : (∑ i, ∑ j, (p i*charge q W i j)*(W i j/q j)) ≤ d*C) :
    moment p W q t ≤ 1+C*coefficient t d := by
  have hh := (remainder_affine_bound h hs).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hb))
  rw [moment_eq_one_add_remainder h ht, ← hab]
  linarith

/-- Every real-order moment is exactly one at zero balanced capacity. -/
theorem zero_capacity_moment (h : Balanced p W q C) (hC : C=0) (t : ℝ) :
    moment p W q t=1 := by
  have hr : ∀ i j, W i j/q j=1 := by
    intro i j
    have hs : (∑ k, charge q W i k)=0 := (row_cost h i).trans hC
    have hz := (sum_eq_zero_iff_of_nonneg (fun k _ => cost_nonneg h i k)).mp hs j (mem_univ j)
    have hp : phi (W i j/q j)=0 := by
      unfold charge at hz
      exact (mul_eq_zero.mp hz).resolve_left (h.qp j).ne'
    exact (phi_eq_zero_iff (div_nonneg (h.wn i j) (h.qp j).le)).mp hp
  simp only [moment, hr, Real.one_rpow, mul_one, ← mul_sum, h.ws, h.ps]

theorem moment_restriction (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, 0 ≤ W i j) (t : ℝ) :
    moment (restrictedPrior p) (restrictedChannel p W)
      (outputLaw (restrictedPrior p) (restrictedChannel p W)) t =
        moment p W (outputLaw p W) t := by
  unfold moment
  simp_rw [restricted_output_extended]
  have hh := restricted_joint_sum p W hp hw (restrictedPrior p)
    (fun i j => (W i j/outputLaw (extendedPrior p (restrictedPrior p)) W j)^t)
  rw [extended_restricted_prior p hp] at hh ⊢
  exact hh

theorem cost_moment_le_min_alphabet (h : Balanced p W q C) :
    (∑ i, ∑ j, (p i*charge q W i j)*(W i j/q j)) ≤
      (min (Fintype.card X) (Fintype.card Y) : ℕ)*C := by
  rcases le_total (Fintype.card X) (Fintype.card Y) with hXY | hYX
  · rw [min_eq_left hXY]
    exact input_moment h
  · rw [min_eq_right hYX]
    exact tilted_moment h

/-- Full optimizer and support transport for any valid affine scalar
majorant. The final analytic envelope is obtained by instantiating it with
the proved supporting line, rather than assuming row balance. -/
theorem optimizer_bound_from_affine (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hunit : ∑ i, p i=1)
    (hW : ∀ i j, 0 ≤ W i j) (hrows : ∀ i, ∑ j, W i j=1)
    (hopt : ∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i=1) →
      mutualInformation r W ≤ mutualInformation p W)
    {t d a b : ℝ} (ht : 0 ≤ t)
    (hd : ((min (Fintype.card X) (Fintype.card Y) : ℕ):ℝ) ≤ d)
    (hb : 0 ≤ b) (hab : a+b*d=coefficient t d)
    (hs : ∀ r : ℝ, 0 ≤ r → powerRemainder t r ≤ (a+b*r)*phi r) :
    moment p W (outputLaw p W) t ≤ 1+mutualInformation p W*coefficient t d := by
  have hbal := balanced_restriction_of_optimizer p W hp hunit hW hrows hopt
  have hC := capacity_nonneg hbal
  have hc := cost_moment_le_min_alphabet hbal
  have hcard : min (Fintype.card (Active p)) (Fintype.card (Used p W)) ≤
      min (Fintype.card X) (Fintype.card Y) :=
    min_le_min (Fintype.card_subtype_le _) (Fintype.card_subtype_le _)
  have hcard' : ((min (Fintype.card (Active p)) (Fintype.card (Used p W)) : ℕ):ℝ) ≤ d := by
    have hreal : ((min (Fintype.card (Active p)) (Fintype.card (Used p W)) : ℕ):ℝ) ≤
        ((min (Fintype.card X) (Fintype.card Y) : ℕ):ℝ) := by exact_mod_cast hcard
    exact hreal.trans hd
  have hcost := hc.trans (mul_le_mul_of_nonneg_right hcard' hC)
  have hh := moment_bound_from_affine hbal ht hb hab hs hcost
  rw [moment_restriction p W hp hW] at hh
  exact hh

theorem coefficient_one (d : ℝ) : coefficient 1 d=(d-1)^2/phi d := by
  unfold coefficient powerRemainder
  norm_num [Real.rpow_two]
  congr 1
  ring

private theorem powerRemainder_one (r : ℝ) : powerRemainder 1 r=(r-1)^2 := by
  unfold powerRemainder
  norm_num [Real.rpow_two]
  ring

/-- The complete scalar majorant, including order two and zero likelihoods.
Its fractional-order branch is the proved real Stieltjes integral theorem. -/
theorem exists_scalar_majorant {t d : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hd : 1 < d) :
    ∃ a b : ℝ, 0 ≤ b ∧ a+b*d=coefficient t d ∧
      ∀ r : ℝ, 0 ≤ r → powerRemainder t r ≤ (a+b*r)*phi r := by
  by_cases he : t=1
  · subst t
    obtain ⟨a,b,hb,hab,hs⟩ := exists_chiSquare_majorant hd
    refine ⟨a,b,hb.le,?_,?_⟩
    · rw [coefficient_one]
      exact hab
    · intro r hr
      rw [powerRemainder_one]
      exact hs r hr
  · have hlt : t < 1 := lt_of_le_of_ne ht1 he
    simpa only [coefficient, powerRemainder, phi] using
      CapacityIntegral.power_remainder_affine_majorant t d ⟨ht,hlt⟩ hd

/-- End-to-end fractional envelope from the exact KL-cost moment.
No scalar analytic inequality is assumed. -/
theorem fractional_bound_from_cost (h : Balanced p W q C)
    {t d : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hd : 1 < d)
    (hm : (∑ i, ∑ j, (p i*charge q W i j)*(W i j/q j)) ≤ d*C) :
    moment p W q t ≤ 1+C*coefficient t d := by
  obtain ⟨a,b,hb,hab,hs⟩ := exists_scalar_majorant ht ht1 hd
  exact moment_bound_from_affine h ht.le hb hab hs hm

/-- The full `0<t≤1` finite classical envelope, including capacity zero. -/
theorem finite_classical_capacity_envelope (h : Balanced p W q C)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    moment p W q t ≤ 1+C*coefficient t (min (Fintype.card X) (Fintype.card Y) : ℕ) := by
  have hn := capacity_nonneg h
  rcases hn.eq_or_lt with hC | hC
  · rw [zero_capacity_moment h hC.symm, ← hC]
    simp
  · have hsizes := positive_capacity_alphabets h hC
    have hd : (1:ℝ) < (min (Fintype.card X) (Fintype.card Y) : ℕ) := by
      exact_mod_cast lt_min hsizes.1 hsizes.2
    exact fractional_bound_from_cost h ht ht1 hd (cost_moment_le_min_alphabet h)

/-- Full fractional envelope for every actual finite-channel capacity
maximizer. Zero prior weights and unused outputs are allowed; row balance,
support conditions, and the analytic majorant are all derived. -/
theorem capacity_envelope_of_optimizer (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hunit : ∑ i, p i=1)
    (hW : ∀ i j, 0 ≤ W i j) (hrows : ∀ i, ∑ j, W i j=1)
    (hopt : ∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i=1) →
      mutualInformation r W ≤ mutualInformation p W)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    moment p W (outputLaw p W) t ≤ 1+mutualInformation p W*
      coefficient t (min (Fintype.card X) (Fintype.card Y) : ℕ) := by
  have hbal := balanced_restriction_of_optimizer p W hp hunit hW hrows hopt
  have hn := capacity_nonneg hbal
  rcases hn.eq_or_lt with hC | hC
  · have hz := zero_capacity_moment hbal hC.symm t
    rw [moment_restriction p W hp hW] at hz
    rw [hz, ← hC]
    simp
  · have hsizes := positive_capacity_alphabets hbal hC
    have hcard : min (Fintype.card (Active p)) (Fintype.card (Used p W)) ≤
        min (Fintype.card X) (Fintype.card Y) :=
      min_le_min (Fintype.card_subtype_le _) (Fintype.card_subtype_le _)
    have hd : (1:ℝ)<(min (Fintype.card X) (Fintype.card Y) : ℕ) := by
      exact_mod_cast (lt_min hsizes.1 hsizes.2).trans_le hcard
    obtain ⟨a,b,hb,hab,hs⟩ := exists_scalar_majorant ht ht1 hd
    exact optimizer_bound_from_affine p W hp hunit hW hrows hopt ht.le le_rfl hb hab hs

end
end InformationUnification.CapacityFractional
