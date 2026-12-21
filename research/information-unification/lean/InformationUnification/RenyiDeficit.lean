import InformationUnification.RenyiCompact
import Mathlib.Analysis.Complex.ExponentialBounds

namespace InformationUnification.Renyi
open Real Finset Extensions.Dispersion Capacity CapacitySupport CapacityFractional
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {W : X → Y → ℝ} {q : Y → ℝ} {C : ℝ}

private theorem tangent_lower (r : ℝ) (hr : 0 ≤ r) : 3/5-r ≤ phi r := by
  have he : exp (-1) ≤ 2/5 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith [exp_one_gt_d9]
  have h := entropy_tangent hr (exp_pos (-1))
  rw [log_exp] at h
  unfold phi
  linarith

theorem row_deficit [Nonempty Y] (h : Balanced p W q C) (hc : 0 < C) (i : X) :
    C/2 ≤ ∑ j, (W i j / q j) * (C - charge q W i j) := by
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
  have cap : C ≤ r j * (1-q j) := by
    have le := (single_le_sum (f := W i) (fun y _ => h.wn i y) (mem_univ j)).trans_eq (h.ws i)
    have hmul : r j * q j = W i j := div_mul_cancel₀ _ (h.qp j).ne'
    linarith [log_le_sub_one_of_pos (zero_lt_one.trans r1)]
  let E := univ.erase j
  let S := ∑ y ∈ E, r y
  let s := min S (3/5)
  let K := C-k j
  have ek : (∑ y ∈ E, k y) = K := by rw [show E = univ.erase j from rfl,sum_erase_eq_sub (mem_univ j),ks]
  have kn' : 0 ≤ K := ek ▸ sum_nonneg (fun y _ => kn y)
  have sn : 0 ≤ s := le_min (sum_nonneg fun y _ => rn y) (by norm_num)
  have sl : s ≤ 3/5 := min_le_right _ _
  have low : (1-q j)*(3/5-s) ≤ K := by
    have qe : (∑ y ∈ E, q y) = 1-q j := (sum_erase_eq_sub (mem_univ j)).trans (by rw [h.qs])
    rw [← qe,← ek,sum_mul]
    apply sum_le_sum
    intro y hy
    change q y * _ ≤ q y * phi (r y)
    apply mul_le_mul_of_nonneg_left _ (h.qp y).le
    rcases le_total S (3/5) with hs|hs
    · have hys : r y ≤ S := single_le_sum (fun z _ => rn z) hy
      rw [show s = S from min_eq_left hs]
      exact (sub_le_sub_left hys _).trans (tangent_lower _ (rn y))
    · rw [show s = 3/5 from min_eq_right hs,sub_self]
      exact phi_nonneg _ (rn y)
  have rk : C*(3/5-s) ≤ r j*K := by
    refine (mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr sl)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left low (rn j)
  have rest : s*k j ≤ ∑ y ∈ E, r y * (C-k y) := by
    refine (mul_le_mul_of_nonneg_right (min_le_left S (3/5)) (kn j)).trans ?_
    unfold S
    rw [sum_mul]
    apply sum_le_sum
    intro y hy
    have hy' : k y ≤ C-k j := (single_le_sum (fun z _ => kn z) hy).trans_eq ek
    exact mul_le_mul_of_nonneg_left (by linarith) (rn y)
  change C/2 ≤ ∑ y, r y * (C-k y)
  rw [← add_sum_erase _ _ (mem_univ j)]
  refine le_trans ?_ (add_le_add (le_refl _) rest)
  have t1 := mul_le_mul_of_nonneg_left rk (show 0 ≤ 1-s by linarith)
  have t2 := mul_nonneg (mul_nonneg sn (sub_nonneg.mpr r1.le)) kn'
  have t3 := mul_nonneg hc.le (sq_nonneg (s-3/10))
  unfold K at t1 t2
  linarith only [t1,t2,t3,hc]

theorem half_cost [Nonempty Y] (h : Balanced p W q C) (hc : 0 < C) :
    (∑ i, ∑ j, p i * charge q W i j * (W i j/q j)) ≤ (Fintype.card Y - 1/2 : ℝ)*C := by
  have total : (∑ i, ∑ j, p i*(W i j/q j)*C) = (Fintype.card Y : ℝ)*C := by
    rw [sum_comm]
    have col (j : Y) : (∑ i, p i*(W i j/q j)) = 1 := by
      simp_rw [div_eq_mul_inv,← mul_assoc]
      rw [← sum_mul,h.output,mul_inv_cancel₀ (h.qp j).ne']
    simp_rw [← sum_mul,col]
    simp
  have he := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (row_deficit h hc i) (h.pn i))
  have cell (i : X) (j : Y) : p i * (W i j/q j * (C-charge q W i j)) =
      p i*(W i j/q j)*C - p i*charge q W i j*(W i j/q j) := by ring
  rw [← sum_mul,h.ps,one_mul] at he
  simp_rw [mul_sum,cell,sum_sub_distrib] at he
  rw [total] at he
  linarith

theorem half_envelope (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hw : ∀ i j, 0 ≤ W i j) (hr : ∀ i, ∑ j, W i j = 1)
    (ho : ∀ a : X → ℝ, (∀ i, 0 ≤ a i) → (∑ i, a i=1) →
      mutualInformation a W ≤ mutualInformation p W)
    (hc : 0 < mutualInformation p W) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {d : ℕ} (hy : Fintype.card Y ≤ d) :
    moment p W (outputLaw p W) t ≤ 1+mutualInformation p W*coefficient t ((d:ℝ)-1/2) := by
  have h := balanced_restriction_of_optimizer p W hp hs hw hr ho
  have sz := (positive_capacity_alphabets h hc).2
  let _ : Nonempty (Used p W) := Fintype.card_pos_iff.mp (Nat.zero_lt_one.trans sz)
  have hcard : Fintype.card (Used p W) ≤ d := (Fintype.card_subtype_le _).trans hy
  have hd : (2:ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (sz.trans_le hcard)
  rw [← moment_restriction p W hp hw t]
  apply fractional_bound_from_cost h ht ht1 (by linarith)
  exact (half_cost h hc).trans (mul_le_mul_of_nonneg_right
    (sub_le_sub (Nat.cast_le.mpr hcard) le_rfl) hc.le)

end
end InformationUnification.Renyi
