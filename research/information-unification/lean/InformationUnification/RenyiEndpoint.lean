import InformationUnification.RenyiSharp
import InformationUnification.QuantumClassical

namespace InformationUnification.Renyi
open Real Finset QuantumDimension
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n X : Type*} [Fintype n] [Fintype X]

theorem uniform_of_max_entropy (p : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (he : log (Fintype.card n) ≤ -∑ i, p i * log (p i))
    (i : n) : p i = (Fintype.card n : ℝ)⁻¹ := by
  let d : ℝ := Fintype.card n
  have hd : 0 < d := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hc := inv_pos.mpr hd
  by_contra hne
  have lt : -(p i * log (p i)) < d⁻¹ - (1 + log d⁻¹) * p i := by
    rcases (hp i).eq_or_lt with hz | hz
    · simpa [← hz] using hc
    have ne : d⁻¹ / p i ≠ 1 := fun e => hne ((div_eq_one_iff_eq hz.ne').mp e).symm
    have ht := mul_lt_mul_of_pos_right (log_lt_sub_one_of_pos (div_pos hc hz) ne) hz
    rw [log_div hc.ne' hz.ne', sub_mul (d⁻¹ / p i), div_mul_cancel₀ _ hz.ne'] at ht
    linarith
  have hh := sum_lt_sum (s := univ) (fun j _ => entropy_tangent (hp j) hc)
    ⟨i,mem_univ i,lt⟩
  rw [sum_neg_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    ← mul_sum, hs, mul_one, log_inv] at hh
  change _ < d * d⁻¹ - (1 + -log d) at hh
  rw [mul_inv_cancel₀ hd.ne'] at hh
  change log d ≤ _ at he
  linarith

variable [DecidableEq n]

/-- At information log d the average spectrum is uniform. -/
theorem quantum_endpoint (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosSemidef) (htrace : ∀ x, (ρ x).trace = 1)
    {t : ℝ} (ht : 1 < t) (hc : log (Fintype.card n) ≤ Channel.information p ρ) :
    Channel.petzMoment p ρ t ≤ (Fintype.card n : ℝ)^t := by
  let σ := Channel.averageState p ρ
  have hσ : σ.PosSemidef := QuantumBudgetPSD.averageState_posSemidef p ρ hp hρ
  have trace : σ.trace = 1 := Channel.averageState_trace p ρ hunit htrace
  have mass : (∑ i, hσ.isHermitian.eigenvalues i) = 1 := by
    have e := congrArg Complex.re hσ.isHermitian.trace_eq_sum_eigenvalues
    simpa [trace] using e.symm
  have hrow (x : X) : 0 ≤ Channel.entropy (ρ x) := by
    rw [entropy_eigs (hρ x)]
    apply neg_nonneg.mpr
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos ((hρ x).eigenvalues_nonneg i)
      (log_nonpos ((hρ x).eigenvalues_nonneg i)
        (QuantumBudgetPSD.eigenvalue_le_one (hρ x) (htrace x) i))
  have hi : Channel.information p ρ ≤ Channel.entropy σ := by
    rw [Channel.information_eq_entropy_difference]
    exact sub_le_self _ (sum_nonneg fun x _ => mul_nonneg (hp x) (hrow x))
  rw [entropy_eigs hσ] at hi
  have hH := hc.trans hi
  have hu := uniform_of_max_entropy _ hσ.eigenvalues_nonneg mass hH
  have hh := sum_le_sum (s := (univ : Finset X)) (fun x _ =>
    mul_le_mul_of_nonneg_left (linear_bound (hρ x) hσ (htrace x) ht) (hp x))
  rw [← Channel.trace_average_mul p ρ] at hh
  have hid : cfc (fun x : ℝ => x) σ = σ := cfc_id ℝ σ hσ.isHermitian.isSelfAdjoint
  have he : σ * σ^(-t) = cfc (fun x : ℝ => x * x^(-t)) σ := by
    rw [cfc_mul _ _ σ (σ.finite_real_spectrum.continuousOn _)
      (σ.finite_real_spectrum.continuousOn _), hid, CFC.rpow_eq_cfc_real hσ.nonneg]
  refine hh.trans (le_of_eq ?_)
  change (σ * σ^(-t)).trace.re = _
  rw [he, trace_cfc hσ.isHermitian]
  conv_rhs => rw [← one_mul ((Fintype.card n : ℝ)^t), ← mass, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [hu, inv_rpow (by positivity : 0 ≤ (Fintype.card n : ℝ)), rpow_neg (by positivity), inv_inv]

end InformationUnification.Renyi

namespace InformationUnification.Renyi
open Capacity CapacityFractional ClassicalSymmetric QuantumClassical Real Finset
open scoped ComplexOrder

theorem classical_endpoint {X n : Type*} [Fintype X] [Fintype n]
    (p : X → ℝ) (W : X → n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hw : ∀ i j, 0 ≤ W i j) (hr : ∀ i, ∑ j, W i j = 1)
    {t : ℝ} (ht : 1 < t) (hc : log (Fintype.card n) ≤ mutualInformation p W) :
    moment p W (outputLaw p W) t ≤ (Fintype.card n : ℝ)^t := by
  classical
  rw [← petzMoment_eq_moment p W hp hw t (by linarith)]
  rw [← information_eq_mutualInformation p W hp hw] at hc
  exact quantum_endpoint p (state W) hp hs (state_posSemidef W hw) (state_trace W hr) ht hc

/-- The noiseless channel and its diagonal embedding attain both bounds. -/
theorem endpoint_attained (N : ℕ) [NeZero N] {t : ℝ} (ht : 1 < t) :
    ∃ (p : Fin N → ℝ) (W : Fin N → Fin N → ℝ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j, W i j = 1) ∧
      mutualInformation p W = log N ∧
      (∀ r : Fin N → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i = 1) →
        mutualInformation r W ≤ log N) ∧
      moment p W (outputLaw p W) t = (N : ℝ)^t ∧
      (∀ i, (state W i).PosSemidef) ∧ (∀ i, (state W i).trace = 1) ∧
      Channel.information p (state W) = log N ∧
      (∀ r : Fin N → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i = 1) →
        Channel.information r (state W) ≤ log N) ∧
      Channel.petzMoment p (state W) t = (N : ℝ)^t := by
  have hb := balanced (N := N) 1 ⟨zero_le_one, le_rfl⟩
  rw [rowCapacity_one] at hb
  let p := ClassicalErasure.prior (N := N)
  let W := channel (N := N) 1
  have val : moment p W (outputLaw p W) t = (N : ℝ)^t := by
    have out (i : Fin N) : outputLaw p W i = 1 / N := hb.output i
    have row (i : Fin N) :
        (∑ j, p i * W i j * (W i j / outputLaw p W j)^t) = p i * (N : ℝ)^t := by
      rw [sum_eq_single i]
      · simp [out, W, channel, diagonalProbability]
      · intro j _ hji
        simp [W, channel, hji.symm, offProbability]
      · simp
    unfold moment
    simp_rw [row]
    rw [← sum_mul, show ∑ i, p i = 1 from hb.ps, one_mul]
  refine ⟨p,W,hb.pn,hb.ps,hb.wn,hb.ws,balanced_mutualInformation hb,
    balanced_maximizes_mutualInformation hb,val,state_posSemidef W hb.wn,state_trace W hb.ws,
    ?_,?_,?_⟩
  · rw [information_eq_mutualInformation p W hb.pn hb.wn]
    exact balanced_mutualInformation hb
  · intro r hr hr1
    rw [information_eq_mutualInformation r W hr hb.wn]
    exact balanced_maximizes_mutualInformation hb r hr hr1
  · rw [petzMoment_eq_moment p W hb.pn hb.wn t (by linarith)]
    exact val

end InformationUnification.Renyi

namespace InformationUnification.Renyi
open Real

/-- Two tangent bounds force the first coordinate of any equally entropic
competitor to be at least that of the one-small-coordinate distribution. -/
theorem parameter_floor {d a b x y : ℝ} (hd : 1 < d)
    (ha : 0 < a) (hab : a < b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : a + (d-1)*b = 1) (hn : x + (d-1)*y = 1)
    (he : -(a*log a) - (d-1)*(b*log b) ≤ -(x*log x) - (d-1)*(y*log y)) :
    a ≤ x := by
  have tx := entropy_tangent hx ha
  have ty := mul_le_mul_of_nonneg_left (entropy_tangent hy (ha.trans hab)) (sub_nonneg.mpr hd.le)
  have e : (a + (d-1)*b)*log b = (x + (d-1)*y)*log b := by rw [hm, hn]
  by_contra! h
  have ht := mul_pos (sub_pos.mpr (log_lt_log ha hab)) (sub_pos.mpr h)
  linarith only [tx, ty, he, e, hm, hn, ht]

/-- Uniqueness of both parameters on the interior branch. -/
theorem parameters_unique {d a b x y : ℝ} (hd : 1 < d)
    (ha : 0 < a) (hab : a < b) (hx : 0 < x) (hxy : x < y)
    (hm : a + (d-1)*b = 1) (hn : x + (d-1)*y = 1)
    (he : -(a*log a) - (d-1)*(b*log b) = -(x*log x) - (d-1)*(y*log y)) :
    a = x ∧ b = y := by
  have h := le_antisymm (parameter_floor hd ha hab hx.le (hx.trans hxy).le hm hn he.le)
    (parameter_floor hd hx hxy ha.le (ha.trans hab).le hn hm he.ge)
  subst x
  exact ⟨rfl,mul_left_cancel₀ (sub_pos.mpr hd).ne' (add_left_cancel (hm.trans hn.symm))⟩

end InformationUnification.Renyi
