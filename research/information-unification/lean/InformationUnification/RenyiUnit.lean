import InformationUnification.RenyiDeficit
import InformationUnification.CapacityJensen
namespace InformationUnification.Renyi
open Real Finset Extensions.Dispersion Capacity CapacitySupport CapacityFractional CapacityJensen
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {W : X → Y → ℝ} {q : Y → ℝ} {C : ℝ}

private theorem side (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hs : b ≤ 1 ∨ 1 ≤ a) :
    2*phi b-(b-1)^2 < 2*phi a-(a-1)^2 := by
  let f := fun x : ℝ => 2*phi x-(x-1)^2
  have ct : Continuous f := by
    unfold f phi
    fun_prop
  have hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (2*(log x-(x-1))) x := by
    intro x hx
    have h := (hasDerivAt_id' x).mul (hasDerivAt_log (ha.trans_lt hx.1).ne')
    have g := ((((h.sub (hasDerivAt_id' x)).add_const 1).const_mul 2).sub
      (((hasDerivAt_id' x).sub_const 1).pow 2))
    have eq : 2*(log x-(x-1)) = 2*(1*log x+x*x⁻¹-1)-2*(x-1)^(2-1:ℕ)*(1) := by
      rw [mul_inv_cancel₀ (ha.trans_lt hx.1).ne']
      norm_num
      ring
    rw [eq]
    norm_num only [Nat.cast_ofNat] at g
    exact g
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f _ hab ct.continuousOn hd
  have hn : x ≠ 1 := hs.elim (fun h => (hx.2.trans_le h).ne) (fun h => (h.trans_lt hx.1).ne')
  have hh := log_lt_sub_one_of_pos (ha.trans_lt hx.1) hn
  have neg : (f b - f a)/(b-a) < 0 := by rw [← he]; linarith
  exact sub_neg.mp (by simpa using (div_lt_iff₀ (sub_pos.mpr hab)).mp neg)

theorem unit_row [Nonempty Y] (h : Balanced p W q C) (hc : 0 < C) (i : X) :
    C < ∑ j, (W i j / q j) * (C - charge q W i j) := by
  classical
  let r := fun j => W i j / q j
  let k := charge q W i
  have rn (j) : 0 ≤ r j := div_nonneg (h.wn i j) (h.qp j).le
  have kn (j) : 0 ≤ k j := cost_nonneg h i j
  have ks : ∑ j, k j = C := row_cost h i
  obtain ⟨j,_,hj⟩ := exists_max_image univ r univ_nonempty
  have clog : C ≤ log (r j) := by
    calc
      C = ∑ y, W i y * log (r y) := (h.row i).symm
      _ ≤ ∑ y, W i y * log (r j) := by
        apply sum_le_sum
        intro y _
        rcases (h.wn i y).eq_or_lt with hy|hy
        · rw [← hy,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (log_le_log (div_pos hy (h.qp y)) (hj y (mem_univ y))) hy.le
      _ = _ := by rw [← sum_mul,h.ws,one_mul]
  have r1 : 1 < r j := lt_of_not_ge fun bad =>
    hc.not_ge (clog.trans (log_nonpos (rn j) bad))
  let E := univ.erase j
  let S := ∑ y ∈ E, r y
  let K := C-k j
  have ek : (∑ y ∈ E, k y) = K := by rw [show E = univ.erase j from rfl,sum_erase_eq_sub (mem_univ j),ks]
  have kp : 0 < K := sub_pos.mpr (row_cost_strict h hc i j)
  have rest : S*k j ≤ ∑ y ∈ E, r y * (C-k y) := by
    unfold S
    rw [sum_mul]
    apply sum_le_sum
    intro y hy
    have hy' : k y ≤ C-k j := (single_le_sum (fun z _ => kn z) hy).trans_eq ek
    exact mul_le_mul_of_nonneg_left (by linarith) (rn y)
  change C < ∑ y, r y * (C-k y)
  rw [← add_sum_erase _ _ (mem_univ j)]
  refine lt_of_lt_of_le ?_ (add_le_add (le_refl _) rest)
  suffices (1-S)*k j < (r j-1)*K by unfold K at this; linarith
  by_cases hs : 1 ≤ S
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (kn j))
      (mul_pos (sub_pos.mpr r1) kp)
  have eq : ∑ y ∈ E, (q y-W i y) = q j*(r j-1) := by
    unfold E
    rw [sum_sub_distrib,sum_erase_eq_sub (mem_univ j),sum_erase_eq_sub (mem_univ j), h.qs,h.ws,
      mul_sub,show q j*r j = W i j from mul_div_cancel₀ _ (h.qp j).ne']
    ring
  have lo : (1-S)*(q j*(r j-1)) ≤ 2*K := by
    rw [← eq,← ek,mul_sum,mul_sum]
    apply sum_le_sum
    intro y hy
    have hys : r y ≤ S := single_le_sum (fun z _ => rn z) hy
    have hy1 := hys.trans_lt (lt_of_not_ge hs)
    have hphi := side _ _ (rn y) hy1 (Or.inl le_rfl)
    rw [show phi 1 = 0 by simp [phi]] at hphi
    have hb : (1-S)*(1-r y) ≤ 2*phi (r y) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hys) (sub_nonneg.mpr hy1.le)]
    change _ ≤ 2*(q y*phi (r y))
    rw [show q y-W i y = q y*(1-r y) by
      rw [mul_sub,mul_one,show q y*r y = W i y from mul_div_cancel₀ _ (h.qp y).ne']]
    linarith only [mul_le_mul_of_nonneg_left hb (h.qp y).le]
  have up := side 1 _ zero_le_one r1 (Or.inr le_rfl)
  rw [show phi 1 = 0 by simp [phi]] at up
  have hu : 2*phi (r j) < (r j-1)^2 := by linarith
  change (1-S)*(q j*phi (r j)) < _
  linarith only [mul_lt_mul_of_pos_left hu (mul_pos (sub_pos.mpr (lt_of_not_ge hs)) (h.qp j)),
    mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr r1.le)]

theorem unit_cost [Nonempty Y] (h : Balanced p W q C) (hc : 0 < C) :
    (∑ i, ∑ j, p i * charge q W i j * (W i j/q j)) < (Fintype.card Y - 1 : ℝ)*C := by
  have total : (∑ i, ∑ j, p i*(W i j/q j)*C) = (Fintype.card Y : ℝ)*C := by
    rw [sum_comm]
    have col (j : Y) : (∑ i, p i*(W i j/q j)) = 1 := by
      simp_rw [div_eq_mul_inv,← mul_assoc]
      rw [← sum_mul,h.output,mul_inv_cancel₀ (h.qp j).ne']
    simp_rw [← sum_mul,col]
    simp
  obtain ⟨i,hi,hip⟩ := (sum_pos_iff_of_nonneg (fun x _ => h.pn x)).mp
    (show 0 < ∑ x, p x by rw [h.ps]; norm_num)
  have he : ∑ x, p x*C < ∑ x, p x*(∑ j, W x j/q j*(C-charge q W x j)) :=
    sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (unit_row h hc x).le (h.pn x))
      ⟨i,hi,mul_lt_mul_of_pos_left (unit_row h hc i) hip⟩
  have cell (i : X) (j : Y) : p i * (W i j/q j * (C-charge q W i j)) =
      p i*(W i j/q j)*C - p i*charge q W i j*(W i j/q j) := by ring
  rw [← sum_mul,h.ps,one_mul] at he
  simp_rw [mul_sum,cell,sum_sub_distrib] at he
  rw [total] at he
  linarith

open Filter
open scoped Topology

theorem strict_at_one {t r : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hr : 0 ≤ r) (hr1 : r < 1) :
    extendedCoefficient t r < extendedCoefficient t 1 := by
  let g := extendedCoefficient t
  have gt : g 1 < g 2 := by
    simpa [g,extendedCoefficient] using
      (extendedCoefficient_lt_at_budget ht ht1 (by norm_num : (1:ℝ)<2) zero_le_one (by norm_num))
  have hs : ∀ᶠ d : ℝ in 𝓝[>] 1, (2-d)*g r+(d-r)*g 2 ≤ (2-r)*g d := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with d hd hd2
    change 1 < d at hd
    change d < 2 at hd2
    obtain ⟨a,b,_,hab,hm⟩ := CapacityStrict.exists_positive_scalar_majorant ht ht1 hd
    have gr : g r ≤ a+b*r := extendedCoefficient_le_affine ht hm hr
    have g2 : g 2 ≤ a+b*2 := extendedCoefficient_le_affine ht hm (by norm_num)
    have gd : g d = a+b*d := by simp [g,extendedCoefficient,hd.ne',hab]
    rw [gd]
    linarith only [mul_le_mul_of_nonneg_left gr (sub_nonneg.mpr hd2.le),
      mul_le_mul_of_nonneg_left g2 (sub_nonneg.mpr (hr1.trans hd).le)]
  have ct : ContinuousAt g 1 := extendedCoefficient_continuousAt ht zero_le_one
  have cl : ContinuousAt (fun d : ℝ => (2-d)*g r+(d-r)*g 2) 1 := by fun_prop
  have cr : ContinuousAt (fun d : ℝ => (2-r)*g d) 1 := continuousAt_const.mul ct
  have h := le_of_tendsto_of_tendsto (cl.tendsto.mono_left nhdsWithin_le_nhds)
    (cr.tendsto.mono_left nhdsWithin_le_nhds) hs
  change g r < g 1
  linarith only [h, mul_pos (sub_pos.mpr hr1) (sub_pos.mpr gt)]

theorem unit_envelope (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hw : ∀ i j, 0 ≤ W i j) (hr : ∀ i, ∑ j, W i j = 1)
    (ho : ∀ a : X → ℝ, (∀ i, 0 ≤ a i) → (∑ i, a i=1) →
      mutualInformation a W ≤ mutualInformation p W)
    (hc : 0 < mutualInformation p W) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {d : ℕ} (hy : Fintype.card Y ≤ d) :
    moment p W (outputLaw p W) t < 1+mutualInformation p W*extendedCoefficient t ((d:ℝ)-1) := by
  have h := balanced_restriction_of_optimizer p W hp hs hw hr ho
  have sz := (positive_capacity_alphabets h hc).2
  let _ : Nonempty (Used p W) := Fintype.card_pos_iff.mp (Nat.zero_lt_one.trans sz)
  have hcard : Fintype.card (Used p W) ≤ d := (Fintype.card_subtype_le _).trans hy
  have hd : (2:ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (sz.trans_le hcard)
  rw [← moment_restriction p W hp hw t]
  have hu := (unit_cost h hc).trans_le (mul_le_mul_of_nonneg_right
    (sub_le_sub (Nat.cast_le.mpr hcard) le_rfl) hc.le)
  rw [← costMoment_eq_charge h] at hu
  have hlt := (div_lt_iff₀ hc).mpr hu
  have hn := div_nonneg (costMoment_nonneg h) hc.le
  refine lt_of_le_of_lt (cost_mean_bound h hc ht ht1) ?_
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_left _ hc
  rcases (show (1:ℝ) ≤ d-1 by linarith).eq_or_lt with he|he
  · rw [← he] at hlt ⊢
    exact strict_at_one ht ht1 hn hlt
  · rw [show extendedCoefficient t ((d:ℝ)-1) = coefficient t ((d:ℝ)-1) by
      simp [extendedCoefficient,he.ne']]
    exact extendedCoefficient_lt_at_budget ht ht1 he hn hlt
end
end InformationUnification.Renyi
