import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Entropy controls every coordinate, including on the boundary of the simplex. -/

namespace InformationUnification.Renyi
open Real Finset

/-- Supporting line for the Shannon entropy summand at a positive point. -/
theorem entropy_tangent {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    -(x * log x) ≤ c - (1 + log c) * x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simpa using hc.le
  have ht := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hc h)) hx
  rw [log_div hc.ne' h.ne', sub_mul (c / x), div_mul_cancel₀ _ h.ne'] at ht
  linarith

/-- A distribution at least as entropic as the one-small-coordinate
distribution with entries a,b,...,b has no coordinate smaller than a. -/
theorem entropy_floor {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hm : a + (Fintype.card ι - 1 : ℝ) * b = 1)
    (hH : -(a * log a) - (Fintype.card ι - 1 : ℝ) * (b * log b) ≤
      -∑ i, p i * log (p i)) (i : ι) : a ≤ p i := by
  classical
  have hi := entropy_tangent (hp i) ha
  have hr := sum_le_sum (s := univ.erase i)
    (fun j _ => entropy_tangent (hp j) (ha.trans hab))
  have hc : ((univ.erase i).card : ℝ) = (Fintype.card ι - 1 : ℝ) := by
    rw [card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  rw [sum_neg_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hc, ← mul_sum,
    sum_erase_eq_sub (mem_univ i), sum_erase_eq_sub (mem_univ i), hs] at hr
  by_contra! h
  have hlt := mul_pos (sub_pos.mpr (log_lt_log ha hab)) (sub_pos.mpr h)
  linarith only [hi, hr, hH, hm, congrArg (fun x : ℝ => x * log b) hm, hlt]

end InformationUnification.Renyi

namespace RenyiSupport
open Real Set

private theorem secant {f g : ℝ → ℝ} (hf : ∀ x, 0 < x → HasDerivAt f (g x) x)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ c ∈ Ioo u v, g c = (f v - f u) / (v - u) :=
  exists_hasDerivAt_eq_slope f g huv
    (fun x hx => (hf x (hu.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hf x (hu.trans hx.1))

/-- If x f'' is strictly increasing, a zero followed by a double zero
forces nonnegativity on the entire right half-line from the first zero. -/
theorem support {f g h : ℝ → ℝ} (hf : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (hg : ∀ x, 0 < x → HasDerivAt g (h x) x)
    (hh : ∀ u v, 0 < u → u < v → u * h u < v * h v)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (fa : f a = 0) (fb : f b = 0)
    (gb : g b = 0) {x : ℝ} (hx : a ≤ x) : 0 ≤ f x := by
  have peak (u v w : ℝ) (hu : 0 < u) (uv : u < v) (vw : v < w)
      (lo : g u ≤ g v) (hi : g w ≤ g v) : False := by
    obtain ⟨i,hi',ei⟩ := secant hg hu uv
    obtain ⟨j,hj,ej⟩ := secant hg (hu.trans uv) vw
    have ip := hu.trans hi'.1
    have ij := hi'.2.trans hj.1
    have i0 : 0 ≤ h i := ei.symm ▸ div_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr uv.le)
    have j0 : h j ≤ 0 := by
      rw [ej]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (sub_nonneg.mpr vw.le)
    exact (hh i j ip ij).not_ge ((mul_nonpos_of_nonneg_of_nonpos (ip.trans ij).le j0).trans
      (mul_nonneg ip.le i0))
  by_contra! hneg
  rcases hx.eq_or_lt with rfl | ax
  · exact hneg.ne fa
  rcases lt_trichotomy x b with xb | rfl | bx
  · obtain ⟨u,hu,eu⟩ := secant hf ha ax
    obtain ⟨v,hv,ev⟩ := secant hf (ha.trans ax) xb
    rw [fa, sub_zero] at eu
    rw [fb, zero_sub] at ev
    have gu := div_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr ax.le)
    have gv := div_nonneg (neg_nonneg.mpr hneg.le) (sub_nonneg.mpr xb.le)
    exact peak u v b (ha.trans hu.1) (hu.2.trans hv.1) hv.2
      (by rw [eu, ev]; exact gu.trans gv) (by rwa [gb, ev])
  · exact hneg.ne fb
  · obtain ⟨u,hu,eu⟩ := secant hf ha hab
    obtain ⟨v,hv,ev⟩ := secant hf (ha.trans hab) bx
    rw [fb, fa, sub_self, zero_div] at eu
    rw [fb, sub_zero] at ev
    exact peak u b v (ha.trans hu.1) hu.2 hv.1 (by rw [eu, gb])
      (by rw [gb, ev]; exact div_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr bx.le))

end RenyiSupport

namespace RenyiSupport
open Real

theorem majorant {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hr : r < 0) :
    ∃ A B k : ℝ, 0 < k ∧ A + B*a + k*(a*log a) = a^r ∧
      A + B*b + k*(b*log b) = b^r ∧
      ∀ x : ℝ, a ≤ x → x^r ≤ A + B*x + k*(x*log x) := by
  have hb := ha.trans hab
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => y * log y) (1 + log x) x := by
    intro x hx
    rw [show 1 + log x = 1 * log x + x * x⁻¹ by simp [hx.ne', add_comm]]
    exact (hasDerivAt_id' x).mul (hasDerivAt_log hx.ne')
  have hp : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => y^r) (r*x^(r-1)) x :=
    fun _ hx => hasDerivAt_rpow_const (Or.inl hx.ne')
  have den : 0 < a*log a - b*log b - (1+log b)*(a-b) := by
    obtain ⟨u,hu,eu⟩ := secant hd ha hab
    have hu' := log_lt_log (ha.trans hu.1) hu.2
    rw [eq_div_iff (sub_pos.mpr hab).ne'] at eu
    linarith only [eu, mul_pos (sub_pos.mpr hu') (sub_pos.mpr hab)]
  have num : 0 < a^r - b^r - r*b^(r-1)*(a-b) := by
    obtain ⟨u,hu,eu⟩ := secant hp ha hab
    have hu' := mul_lt_mul_of_neg_left
      (rpow_lt_rpow_of_neg (ha.trans hu.1) hu.2 (show r-1 < 0 by linarith)) hr
    rw [eq_div_iff (sub_pos.mpr hab).ne'] at eu
    linarith only [eu, mul_pos (sub_pos.mpr hu') (sub_pos.mpr hab)]
  let k := (a^r - b^r - r*b^(r-1)*(a-b)) / (a*log a - b*log b - (1+log b)*(a-b))
  let B := r*b^(r-1) - k*(1+log b)
  let A := b^r - B*b - k*(b*log b)
  have ea : A + B*a + k*(a*log a) = a^r := by
    have ek := div_mul_cancel₀ (a^r - b^r - r*b^(r-1)*(a-b)) den.ne'
    unfold A B k
    linarith only [ek]
  have eb : A + B*b + k*(b*log b) = b^r := by unfold A; ring
  refine ⟨A,B,k,div_pos num den,ea,eb,?_⟩
  let f := fun x : ℝ => A + B*x + k*(x*log x) - x^r
  let g := fun x : ℝ => B + k*(1+log x) - r*x^(r-1)
  let h := fun x : ℝ => k*x⁻¹ - r*((r-1)*x^(r-1-1))
  have hf : ∀ x, 0 < x → HasDerivAt f (g x) x := by
    intro x hx
    have lin := (hasDerivAt_id' x).const_mul B
    rw [mul_one] at lin
    exact ((lin.const_add A).add
      ((hd x hx).const_mul k)).sub (hp x hx)
  have hg : ∀ x, 0 < x → HasDerivAt g (h x) x := by
    intro x hx
    exact ((((hasDerivAt_log hx.ne').const_add 1).const_mul k).const_add B).sub
      ((hasDerivAt_rpow_const (p := r-1) (Or.inl hx.ne')).const_mul r)
  have scale (x : ℝ) (hx : 0 < x) : x*h x = k - r*(r-1)*x^(r-1) := by
    unfold h
    rw [rpow_sub_one hx.ne']
    field_simp
  have hh : ∀ u v, 0 < u → u < v → u*h u < v*h v := by
    intro u v hu huv
    rw [scale u hu, scale v (hu.trans huv)]
    have hr' : r-1 < 0 := by linarith
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg hu huv hr')
      (mul_pos_of_neg_of_neg hr hr')) _
  intro x hx
  exact sub_nonneg.mp (support hf hg hh ha hab (sub_eq_zero.mpr ea) (sub_eq_zero.mpr eb)
    (by unfold g B; ring) hx)

end RenyiSupport

namespace InformationUnification.Renyi
open Real Finset

/-- An entropy constraint gives the sharp negative power sum bound, without a
Lagrange multiplier argument. The one-small-entry vector realizes equality. -/
theorem power_envelope {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht : 1 < t)
    (hm : a + (Fintype.card ι - 1 : ℝ) * b = 1)
    (hH : -(a * log a) - (Fintype.card ι - 1 : ℝ) * (b * log b) ≤
      -∑ i, p i * log (p i)) :
    ∑ i, (p i)^(1-t) ≤ a^(1-t) + (Fintype.card ι - 1 : ℝ) * b^(1-t) := by
  obtain ⟨A,B,k,hk,ea,eb,hall⟩ := RenyiSupport.majorant ha hab (sub_neg.mpr ht)
  have ss := sum_le_sum (s := univ) (fun i _ =>
    hall (p i) (entropy_floor p hp hs ha hab hm hH i))
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, ← mul_sum, hs] at ss
  refine ss.trans ?_
  rw [← ea, ← eb]
  have h := mul_le_mul_of_nonneg_left hH hk.le
  have e := congrArg (fun z : ℝ => B*z) hm
  linarith only [h,e]

end InformationUnification.Renyi