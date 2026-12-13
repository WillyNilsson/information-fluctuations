import Extensions.Dispersion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# A finite classical capacity envelope

All logarithms are natural. `Balanced` explicitly supplies the equal row
divergences of an active capacity-achieving channel. No assertion identifying
an arbitrary channel input as optimal is hidden in the formal statement.

The scalar argument uses an integral of positive affine reciprocals. Its
supporting affine function is proved by integrating a square, rather than
assuming concavity of the logarithmic quotient.
-/

namespace InformationUnification.Capacity

open Finset Real MeasureTheory Set
open Extensions.Dispersion

noncomputable section

private def denominator (r s : ℝ) : ℝ := 1 - s + s * r

private lemma denominator_pos {r s : ℝ} (hr : 0 < r) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < denominator r s := by
  unfold denominator
  by_cases h : s = 0
  · simp [h]
  have hsr : 0 < s * r := mul_pos (lt_of_le_of_ne hs.1 (Ne.symm h)) hr
  linarith [hs.2]

private def kernel (r s : ℝ) : ℝ := (1 - s) / denominator r s

private lemma kernel_continuous {r : ℝ} (hr : 0 < r) :
    ContinuousOn (kernel r) (Icc 0 1) := by
  apply ContinuousOn.div (continuousOn_const.sub continuousOn_id)
    (continuousOn_const.sub continuousOn_id |>.add (continuousOn_id.mul continuousOn_const))
  intro s hs
  exact (denominator_pos hr hs).ne'

private lemma kernel_integrable {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (kernel r) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  simpa only [Set.uIcc_of_le zero_le_one] using kernel_continuous hr

private def reciprocalIntegral (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, kernel r s

private lemma reciprocalIntegral_pos {r : ℝ} (hr : 0 < r) :
    0 < reciprocalIntegral r := by
  apply intervalIntegral.integral_pos zero_lt_one (kernel_continuous hr)
  · intro s hs
    exact div_nonneg (sub_nonneg.mpr hs.2) (denominator_pos hr ⟨hs.1.le, hs.2⟩).le
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    norm_num [kernel, denominator]

/-- The integral representation is valid also at `r = 1`, without dividing
by the removable factor `(r - 1)^2`. -/
private lemma reciprocalIntegral_identity {r : ℝ} (hr : 0 < r) :
    (r - 1)^2 * reciprocalIntegral r = phi r := by
  let f : ℝ → ℝ := fun s => r * log (denominator r s) - (r - 1) * s
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt f ((r - 1)^2 * kernel r s) s := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using hs
    have hp := denominator_pos hr hs'
    have dd : HasDerivAt (denominator r) (r - 1) s := by
      convert! ((hasDerivAt_id' s).const_sub 1).add ((hasDerivAt_id' s).mul_const r) using 1
      ring
    have h := (dd.log hp.ne').const_mul r
    have h' := h.sub ((hasDerivAt_id' s).const_mul (r - 1))
    convert! h' using 1
    unfold kernel
    field_simp [hp.ne']
    unfold denominator
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((kernel_integrable hr).const_mul ((r - 1)^2))
  rw [intervalIntegral.integral_const_mul] at hi
  dsimp [f, denominator] at hi
  simp only [sub_self, zero_add, one_mul, sub_zero, zero_mul, add_zero, log_one, mul_zero] at hi
  unfold reciprocalIntegral phi
  linarith

private def slopeIntegral (d : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s) * s / (denominator d s)^2

private lemma slope_continuous {d : ℝ} (hd : 0 < d) :
    ContinuousOn (fun s => (1 - s) * s / (denominator d s)^2) (Icc 0 1) := by
  apply ContinuousOn.div ((continuousOn_const.sub continuousOn_id).mul continuousOn_id)
    ((continuousOn_const.sub continuousOn_id |>.add
      (continuousOn_id.mul continuousOn_const)).pow 2)
  intro s hs
  exact pow_ne_zero 2 (denominator_pos hd hs).ne'

private lemma slope_integrable {d : ℝ} (hd : 0 < d) :
    IntervalIntegrable (fun s => (1 - s) * s / (denominator d s)^2) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  simpa only [Set.uIcc_of_le zero_le_one] using slope_continuous hd

private lemma slopeIntegral_pos {d : ℝ} (hd : 0 < d) :
    0 < slopeIntegral d := by
  apply intervalIntegral.integral_pos zero_lt_one (slope_continuous hd)
  · intro s hs
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hs.1.le) (sq_nonneg _)
  · refine ⟨1/2, by norm_num, ?_⟩
    exact div_pos (by norm_num) (sq_pos_of_pos (denominator_pos hd (by norm_num)))

private lemma reciprocal_cauchy {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    (reciprocalIntegral d)^2 ≤ reciprocalIntegral r *
      (reciprocalIntegral d + (r - d) * slopeIntegral d) := by
  have hpoly : ∀ z : ℝ, 0 ≤ reciprocalIntegral r * (z * z) +
      (-2 * reciprocalIntegral d) * z +
      (reciprocalIntegral d + (r - d) * slopeIntegral d) := by
    intro z
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..1,
        (1 - s) * (denominator r s - z * denominator d s)^2 /
          (denominator r s * (denominator d s)^2) := by
      apply intervalIntegral.integral_nonneg zero_le_one
      intro s hs
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg _))
        (mul_nonneg (denominator_pos hr hs).le (sq_nonneg _))
    have heq : (∫ s in (0 : ℝ)..1,
        (1 - s) * (denominator r s - z * denominator d s)^2 /
          (denominator r s * (denominator d s)^2)) =
        reciprocalIntegral r * (z * z) + (-2 * reciprocalIntegral d) * z +
          (reciprocalIntegral d + (r - d) * slopeIntegral d) := by
      calc
        _ = ∫ s in (0 : ℝ)..1,
            z^2 * kernel r s - (2*z) * kernel d s +
              (kernel d s + (r-d) * ((1-s)*s/(denominator d s)^2)) := by
          apply intervalIntegral.integral_congr
          intro s hs
          have hs' : s ∈ Icc (0 : ℝ) 1 := by
            simpa only [Set.uIcc_of_le zero_le_one] using hs
          have hp := (denominator_pos hr hs').ne'
          have hq := (denominator_pos hd hs').ne'
          unfold kernel
          field_simp
          unfold denominator
          ring
        _ = _ := by
          rw [intervalIntegral.integral_add
            (((kernel_integrable hr).const_mul _).sub ((kernel_integrable hd).const_mul _))
            ((kernel_integrable hd).add ((slope_integrable hd).const_mul _)),
            intervalIntegral.integral_sub ((kernel_integrable hr).const_mul _)
              ((kernel_integrable hd).const_mul _),
            intervalIntegral.integral_add (kernel_integrable hd)
              ((slope_integrable hd).const_mul _)]
          simp only [intervalIntegral.integral_const_mul]
          unfold reciprocalIntegral slopeIntegral
          ring
    exact heq ▸ hnn
  have hh := discrim_le_zero hpoly
  unfold discrim at hh
  nlinarith

/-- A positive KL integrand vanishes exactly at likelihood ratio one. -/
theorem phi_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) : phi r = 0 ↔ r = 1 := by
  constructor
  · intro h
    by_contra hn
    have hh := Real.self_sub_one_lt_mul_log hr hn
    unfold phi at h
    linarith
  · rintro rfl
    norm_num [phi]

/-- The sharp supporting affine function for `(r-1)^2 / phi r` exists.
The scalar inequality includes zero cells and the removable point `r=1`.
No concavity or scalar comparison is assumed by this theorem. -/
theorem exists_chiSquare_majorant {d : ℝ} (hd : 1 < d) :
    ∃ a b : ℝ, 0 < b ∧ a + b*d = (d-1)^2 / phi d ∧
      ∀ r : ℝ, 0 ≤ r → (r-1)^2 ≤ (a + b*r) * phi r := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd
  let F := reciprocalIntegral d
  let S := slopeIntegral d
  have hF : 0 < F := reciprocalIntegral_pos hd0
  have hFne : F ≠ 0 := hF.ne'
  have hFsq : 0 < F^2 := sq_pos_of_pos hF
  have hphi : 0 < phi d := by
    have hp := Real.self_sub_one_lt_mul_log hd0.le (ne_of_gt hd)
    unfold phi
    linarith
  let a := (F - d*S) / F^2
  let b := S / F^2
  refine ⟨a, b, div_pos (slopeIntegral_pos hd0) hFsq, ?_, ?_⟩
  · have hid : (d-1)^2 * F = phi d := reciprocalIntegral_identity hd0
    rw [show a+b*d = 1/F by dsimp [a, b]; field_simp; ring]
    apply (div_eq_div_iff hFne hphi.ne').mpr
    simpa only [one_mul] using hid.symm
  · have hpos : ∀ r : ℝ, 0 < r → (r-1)^2 ≤ (a+b*r)*phi r := by
      intro r hr
      have hcs := reciprocal_cauchy hr hd0
      have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (r-1))
      have hid := reciprocalIntegral_identity hr
      have hmain : (r-1)^2 * F^2 ≤ phi r * (F+(r-d)*S) := by
        rw [← mul_assoc, hid] at hmul
        exact hmul
      have hdiv := (le_div_iff₀ hFsq).mpr hmain
      calc
        (r-1)^2 ≤ phi r * (F+(r-d)*S) / F^2 := hdiv
        _ = (a+b*r)*phi r := by dsimp [a, b]; ring
    have hc : Continuous (fun r : ℝ => (a+b*r)*phi r - (r-1)^2) := by
      unfold phi
      exact ((continuous_const.add (continuous_const.mul continuous_id)).mul
        ((Real.continuous_mul_log.sub continuous_id).add continuous_const)).sub
        ((continuous_id.sub continuous_const).pow 2)
    have hs : IsClosed {r : ℝ | 0 ≤ (a+b*r)*phi r - (r-1)^2} :=
      isClosed_le continuous_const hc
    have hsub : Ioi (0 : ℝ) ⊆ {r : ℝ | 0 ≤ (a+b*r)*phi r - (r-1)^2} := by
      intro r hr
      exact sub_nonneg.mpr (hpos r hr)
    have hcl := closure_minimal hsub hs
    rw [closure_Ioi] at hcl
    intro r hr
    exact sub_nonneg.mp (hcl hr)

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {W : X → Y → ℝ} {q : Y → ℝ} {C : ℝ}

/-- Total KL cost in a row is its prescribed divergence. -/
theorem row_cost (h : Balanced p W q C) (i : X) :
    (∑ j, charge q W i j) = C := by
  calc
    _ = ∑ j, (W i j * log (W i j / q j) - W i j + q j) := by
      refine sum_congr rfl fun j _ => ?_
      unfold charge phi
      have hp := h.qp j
      field_simp
    _ = C := by
      rw [sum_add_distrib, sum_sub_distrib, h.row, h.ws, h.qs]
      ring

theorem cost_nonneg (h : Balanced p W q C) (i : X) (j : Y) :
    0 ≤ charge q W i j :=
  mul_nonneg (h.qp j).le (phi_nonneg _ (div_nonneg (h.wn i j) (h.qp j).le))

/-- The KL-cost measure has total mass `C`; dividing by positive capacity
therefore gives a probability measure. -/
theorem total_cost (h : Balanced p W q C) :
    (∑ i, ∑ j, p i * charge q W i j) = C := by
  calc
    _ = ∑ i, p i * C := by
      exact sum_congr rfl fun i _ => by rw [← mul_sum, row_cost h]
    _ = C := by rw [← sum_mul, h.ps, one_mul]

/-- Positive-capacity row cost cannot be concentrated in just one output.
The row normalization rules out that apparent equality case. -/
theorem row_cost_strict (h : Balanced p W q C) (hc : 0 < C) (i : X) (j : Y) :
    charge q W i j < C := by
  classical
  have hle : charge q W i j ≤ C :=
    (single_le_sum (fun k _ => cost_nonneg h i k) (mem_univ j)).trans_eq (row_cost h i)
  by_contra hn
  have heq : charge q W i j = C := le_antisymm hle (le_of_not_gt hn)
  have hsum : (∑ k ∈ univ.erase j, charge q W i k) = 0 := by
    have hh := sum_erase_add univ (charge q W i) (mem_univ j)
    rw [row_cost h, heq] at hh
    linarith
  have hother : ∀ k : Y, k ≠ j → W i k = q k := by
    intro k hk
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun k _ => cost_nonneg h i k)).mp hsum k (mem_erase.mpr ⟨hk, mem_univ k⟩)
    have hp : phi (W i k / q k) = 0 := by
      unfold charge at hz
      exact (mul_eq_zero.mp hz).resolve_left (h.qp k).ne'
    have hr := (phi_eq_zero_iff (div_nonneg (h.wn i k) (h.qp k).le)).mp hp
    exact (div_eq_one_iff_eq (h.qp k).ne').mp hr
  have hm : (∑ k, (W i k - q k)) = W i j - q j := by
    apply sum_eq_single j
    · intro k _ hk
      rw [hother k hk, sub_self]
    · simp
  rw [sum_sub_distrib, h.ws, h.qs] at hm
  have hj : W i j = q j := by linarith
  have hz : charge q W i j = 0 := by
    unfold charge
    rw [hj, div_self (h.qp j).ne']
    norm_num [phi]
  linarith

private lemma prior_likelihood_le_one (h : Balanced p W q C) (i : X) (j : Y) :
    p i * (W i j / q j) ≤ 1 := by
  have hb : p i * W i j ≤ q j := by
    rw [← h.output]
    exact single_le_sum (fun k _ => mul_nonneg (h.pn k) (h.wn k j)) (mem_univ i)
  rw [← mul_div_assoc]
  exact (div_le_one (h.qp j)).mpr hb

private lemma cost_cell_le (h : Balanced p W q C) (i : X) (j : Y) :
    (p i * charge q W i j) * (W i j / q j) ≤ charge q W i j := by
  rw [mul_comm (p i), mul_assoc]
  exact mul_le_of_le_one_right (cost_nonneg h i j) (prior_likelihood_le_one h i j)

/-- Strict output-count bound for the KL-cost likelihood moment. -/
theorem output_cost_moment_strict [Nonempty Y] (h : Balanced p W q C) (hc : 0 < C) :
    (∑ i, ∑ j, (p i * charge q W i j) * (W i j / q j)) < Fintype.card Y * C := by
  rw [sum_comm]
  have hcol : ∀ j : Y,
      (∑ i, (p i * charge q W i j) * (W i j / q j)) < C := by
    intro j
    have he : (∑ i, p i * (W i j / q j)) = 1 := by
      simp_rw [div_eq_mul_inv, ← mul_assoc]
      rw [← sum_mul, h.output j, mul_inv_cancel₀ (h.qp j).ne']
    have hn : ∀ i : X, 0 ≤ p i * (W i j / q j) :=
      fun i => mul_nonneg (h.pn i) (div_nonneg (h.wn i j) (h.qp j).le)
    obtain ⟨i, hi, hip⟩ := (sum_pos_iff_of_nonneg (fun i _ => hn i)).mp
      (show 0 < ∑ i, p i * (W i j / q j) by rw [he]; norm_num)
    calc
      _ < ∑ i, C * (p i * (W i j / q j)) := by
        apply sum_lt_sum
        · intro i _
          rw [mul_comm (p i), mul_assoc]
          exact mul_le_mul_of_nonneg_right (row_cost_strict h hc i j).le (hn i)
        · refine ⟨i, hi, ?_⟩
          rw [mul_comm (p i), mul_assoc]
          exact mul_lt_mul_of_pos_right (row_cost_strict h hc i j) hip
      _ = C := by rw [← mul_sum, he, mul_one]
  calc
    _ < ∑ _ : Y, C := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => hcol j)
    _ = _ := by simp

/-- Strict input-count bound. Zero prior probabilities are allowed. -/
theorem input_cost_moment_strict (h : Balanced p W q C) (hc : 0 < C)
    (hn : 1 < Fintype.card X) :
    (∑ i, ∑ j, (p i * charge q W i j) * (W i j / q j)) < Fintype.card X * C := by
  classical
  obtain ⟨i₀, _, hp₀⟩ := (sum_pos_iff_of_nonneg (fun i _ => h.pn i)).mp
    (show 0 < ∑ i, p i by rw [h.ps]; norm_num)
  have htwo : ∃ i₁ : X, i₁ ≠ i₀ := by
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hn
    by_cases ha : a = i₀
    · exact ⟨b, by simpa [ha] using hab.symm⟩
    · exact ⟨a, ha⟩
  obtain ⟨i₁, hi₁⟩ := htwo
  have hwitness : ∃ i : X, ∃ j : Y, 0 < charge q W i j ∧ p i * (W i j / q j) < 1 := by
    by_cases hz : ∃ j : Y, W i₀ j = 0
    · obtain ⟨j, hj⟩ := hz
      refine ⟨i₀, j, ?_, ?_⟩
      · simpa [charge, hj, phi] using h.qp j
      · simp [hj]
    · have hpw : ∀ j : Y, 0 < W i₀ j := by
        intro j
        exact lt_of_le_of_ne (h.wn i₀ j) (Ne.symm (fun hj => hz ⟨j, hj⟩))
      obtain ⟨j, _, hj⟩ := (sum_pos_iff_of_nonneg (fun j _ => cost_nonneg h i₁ j)).mp
        (show 0 < ∑ j, charge q W i₁ j by rw [row_cost h]; exact hc)
      refine ⟨i₁, j, hj, ?_⟩
      have hsum := sum_erase_add univ (fun i => p i * W i j) (mem_univ i₁)
      rw [h.output] at hsum
      have hlo : p i₀ * W i₀ j ≤ ∑ i ∈ univ.erase i₁, p i * W i j :=
        single_le_sum (fun i _ => mul_nonneg (h.pn i) (h.wn i j))
          (mem_erase.mpr ⟨hi₁.symm, mem_univ i₀⟩)
      have hstrict : p i₁ * W i₁ j < q j := by
        have hp := mul_pos hp₀ (hpw j)
        linarith
      rw [← mul_div_assoc]
      exact (div_lt_one (h.qp j)).mpr hstrict
  obtain ⟨i, j, hk, hr⟩ := hwitness
  have hrows : ∀ i : X,
      (∑ j, (p i * charge q W i j) * (W i j / q j)) ≤ C := by
    intro i
    exact (sum_le_sum (fun j _ => cost_cell_le h i j)).trans_eq (row_cost h i)
  have hrow : (∑ j, (p i * charge q W i j) * (W i j / q j)) < C := by
    calc
      _ < ∑ j, charge q W i j := by
        apply sum_lt_sum (fun j _ => cost_cell_le h i j)
        refine ⟨j, mem_univ j, ?_⟩
        rw [mul_comm (p i), mul_assoc]
        exact mul_lt_of_lt_one_right hk hr
      _ = C := row_cost h i
  calc
    _ < ∑ _ : X, C := sum_lt_sum (fun i _ => hrows i) ⟨i, mem_univ i, hrow⟩
    _ = _ := by simp

/-- The output distribution induced by an arbitrary input distribution. -/
def outputLaw (r : X → ℝ) (W : X → Y → ℝ) (j : Y) : ℝ := ∑ i, r i * W i j

/-- Ordinary mutual information, with zero joint cells contributing zero.
Competitor priors may have zero probabilities and unused output symbols. -/
def mutualInformation (r : X → ℝ) (W : X → Y → ℝ) : ℝ :=
  ∑ i, ∑ j, r i * W i j * log (W i j / outputLaw r W j)

/-- Equal row divergences certify actual global Shannon optimality. This
includes all competing input priors, including boundary distributions. -/
theorem balanced_maximizes_mutualInformation (h : Balanced p W q C)
    (r : X → ℝ) (hr : ∀ i, 0 ≤ r i) (hrs : ∑ i, r i = 1) :
    mutualInformation r W ≤ C := by
  have hon : ∀ j, 0 ≤ outputLaw r W j :=
    fun j => sum_nonneg (fun i _ => mul_nonneg (hr i) (h.wn i j))
  have hos : (∑ j, outputLaw r W j) = 1 := by
    unfold outputLaw
    rw [sum_comm]
    simp_rw [← mul_sum, h.ws, mul_one]
    exact hrs
  have hcert : (∑ i, ∑ j, r i * W i j * log (W i j / q j)) = C := by
    simp_rw [mul_assoc, ← mul_sum, h.row]
    rw [← sum_mul, hrs, one_mul]
  have hcell : ∀ i j,
      r i * W i j * log (W i j / q j) =
        r i * W i j * log (W i j / outputLaw r W j) +
          r i * W i j * log (outputLaw r W j / q j) := by
    intro i j
    by_cases hz : r i * W i j = 0
    · simp [hz]
    have hp : 0 < r i * W i j :=
      lt_of_le_of_ne (mul_nonneg (hr i) (h.wn i j)) (Ne.symm hz)
    have hw : W i j ≠ 0 := by
      intro hw
      apply hz
      simp [hw]
    have ho : 0 < outputLaw r W j := hp.trans_le
      (single_le_sum (fun k _ => mul_nonneg (hr k) (h.wn k j)) (mem_univ i))
    rw [log_div hw (h.qp j).ne', log_div hw ho.ne', log_div ho.ne' (h.qp j).ne']
    ring
  have hdec : C = mutualInformation r W +
      ∑ j, outputLaw r W j * log (outputLaw r W j / q j) := by
    calc
      C = ∑ i, ∑ j, r i * W i j * log (W i j / q j) := hcert.symm
      _ = ∑ i, ∑ j, (r i * W i j * log (W i j / outputLaw r W j) +
          r i * W i j * log (outputLaw r W j / q j)) := by
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hcell i j
      _ = _ := by
        simp only [sum_add_distrib]
        congr 1
        rw [sum_comm]
        simp_rw [← sum_mul]
        rfl
  have hcost : 0 ≤ ∑ j, q j * phi (outputLaw r W j / q j) :=
    sum_nonneg (fun j _ => mul_nonneg (h.qp j).le
      (phi_nonneg _ (div_nonneg (hon j) (h.qp j).le)))
  have hcosteq : (∑ j, q j * phi (outputLaw r W j / q j)) =
      ∑ j, outputLaw r W j * log (outputLaw r W j / q j) := by
    calc
      _ = ∑ j, (outputLaw r W j * log (outputLaw r W j / q j) - outputLaw r W j + q j) := by
        refine sum_congr rfl fun j _ => ?_
        have hp := (h.qp j).ne'
        unfold phi
        field_simp
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, hos, h.qs]; ring
  rw [hcosteq] at hcost
  linarith

/-- The certified input attains the upper bound. -/
theorem balanced_mutualInformation (h : Balanced p W q C) :
    mutualInformation p W = C := by
  unfold mutualInformation outputLaw
  simp_rw [h.output, mul_assoc, ← mul_sum, h.row]
  rw [← sum_mul, h.ps, one_mul]

theorem capacity_nonneg (h : Balanced p W q C) : 0 ≤ C := by
  rw [← total_cost h]
  exact sum_nonneg (fun i _ => sum_nonneg (fun j _ => mul_nonneg (h.pn i) (cost_nonneg h i j)))

/-- Positive capacity itself forces both alphabets to contain at least two
letters. The final strict theorem needs no extra alphabet assumption. -/
theorem positive_capacity_alphabets (h : Balanced p W q C) (hc : 0 < C) :
    1 < Fintype.card X ∧ 1 < Fintype.card Y := by
  classical
  obtain ⟨i, _, _⟩ := (sum_pos_iff_of_nonneg (fun i _ => h.pn i)).mp
    (show 0 < ∑ i, p i by rw [h.ps]; norm_num)
  constructor
  · by_contra hn
    have hsub := Fintype.card_le_one_iff.mp (Nat.le_of_not_gt hn)
    have hout : ∀ j, W i j = q j := by
      intro j
      rw [← h.output]
      calc
        W i j = (∑ k, p k) * W i j := by rw [h.ps, one_mul]
        _ = ∑ k, p k * W k j := by
          rw [sum_mul]
          exact sum_congr rfl fun k _ => by rw [hsub k i]
    have hh := h.row i
    simp_rw [hout, div_self (h.qp _).ne', log_one, mul_zero] at hh
    simp only [sum_const_zero] at hh
    linarith
  · by_contra hn
    have hsub := Fintype.card_le_one_iff.mp (Nat.le_of_not_gt hn)
    obtain ⟨j, _, _⟩ := (sum_pos_iff_of_nonneg (fun j _ => (h.qp j).le)).mp
      (show 0 < ∑ j, q j by rw [h.qs]; norm_num)
    have heq : (∑ k, charge q W i k) = charge q W i j := by
      apply sum_eq_single j
      · intro k _ hkj
        exact False.elim (hkj (hsub k j))
      · simp
    rw [row_cost h] at heq
    have hh := row_cost_strict h hc i j
    linarith

/-- The ordinary order-two likelihood moment, under the channel joint law. -/
def orderTwoMoment (p : X → ℝ) (W : X → Y → ℝ) (q : Y → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * W i j * (W i j / q j)

/-- The Pearson divergence of the channel joint law from the product law. -/
def channelChiSquare (p : X → ℝ) (W : X → Y → ℝ) (q : Y → ℝ) : ℝ :=
  ∑ i, ∑ j, (p i * q j) * (W i j / q j - 1)^2

theorem orderTwoMoment_eq_one_add (h : Balanced p W q C) :
    orderTwoMoment p W q = 1 + channelChiSquare p W q := by
  have hc : channelChiSquare p W q = orderTwoMoment p W q - 1 := by
    calc
      _ = ∑ i, ∑ j, (p i * W i j * (W i j / q j) - 2 * p i * W i j + p i * q j) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        have hp := (h.qp j).ne'
        field_simp
        ring
      _ = orderTwoMoment p W q - 1 := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
        simp_rw [h.ws, h.qs]
        simp only [mul_one, ← mul_sum, h.ps]
        unfold orderTwoMoment
        ring
  linarith

/-- Zero capacity gives exactly unit likelihood moment. -/
theorem orderTwo_zero_capacity (h : Balanced p W q C) (hc : C = 0) :
    orderTwoMoment p W q = 1 := by
  have hr : ∀ i j, W i j / q j = 1 := by
    intro i j
    have hs : (∑ k, charge q W i k) = 0 := (row_cost h i).trans hc
    have hz := (sum_eq_zero_iff_of_nonneg (fun k _ => cost_nonneg h i k)).mp hs j (mem_univ j)
    have hp : phi (W i j / q j) = 0 := by
      unfold charge at hz
      exact (mul_eq_zero.mp hz).resolve_left (h.qp j).ne'
    exact (phi_eq_zero_iff (div_nonneg (h.wn i j) (h.qp j).le)).mp hp
  rw [orderTwoMoment_eq_one_add h]
  simp [channelChiSquare, hr]

private lemma chiSquare_affine_bound (h : Balanced p W q C) {a b : ℝ}
    (hs : ∀ r : ℝ, 0 ≤ r → (r-1)^2 ≤ (a+b*r)*phi r) :
    channelChiSquare p W q ≤ a*C + b*
      (∑ i, ∑ j, (p i * charge q W i j) * (W i j / q j)) := by
  calc
    _ ≤ ∑ i, ∑ j, (a * (p i * charge q W i j) +
        b * ((p i * charge q W i j) * (W i j / q j))) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hh := mul_le_mul_of_nonneg_left
        (hs (W i j / q j) (div_nonneg (h.wn i j) (h.qp j).le))
        (mul_nonneg (h.pn i) (h.qp j).le)
      exact hh.trans_eq (by unfold charge; ring)
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum]
      have htotal := total_cost h
      simp only [← mul_sum] at htotal
      rw [htotal]

/-- End-to-end finite order-two envelope from the exact KL-cost moment.
Its scalar comparison is proved above, not supplied as an input hypothesis. -/
theorem orderTwo_bound_from_cost (h : Balanced p W q C) {d : ℝ} (hd : 1 < d)
    (hm : (∑ i, ∑ j, (p i * charge q W i j) * (W i j / q j)) ≤ d*C) :
    orderTwoMoment p W q ≤ 1 + C * ((d-1)^2 / phi d) := by
  obtain ⟨a, b, hb, hab, hs⟩ := exists_chiSquare_majorant hd
  have hchi : channelChiSquare p W q ≤ a*C + b*(d*C) := by
    exact (chiSquare_affine_bound h hs).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hb.le))
  rw [orderTwoMoment_eq_one_add h]
  apply add_le_add_right
  calc
    channelChiSquare p W q ≤ a*C + b*(d*C) := hchi
    _ = C * ((d-1)^2 / phi d) := by rw [← hab]; ring

/-- A strict cost-moment deficit gives a strict envelope, since the
supporting affine slope is positive. -/
theorem orderTwo_strict_bound_from_cost (h : Balanced p W q C) {d : ℝ} (hd : 1 < d)
    (hm : (∑ i, ∑ j, (p i * charge q W i j) * (W i j / q j)) < d*C) :
    orderTwoMoment p W q < 1 + C * ((d-1)^2 / phi d) := by
  obtain ⟨a, b, hb, hab, hs⟩ := exists_chiSquare_majorant hd
  have hchi := chiSquare_affine_bound h hs
  have hmul := mul_lt_mul_of_pos_left hm hb
  rw [orderTwoMoment_eq_one_add h, ← hab]
  nlinarith

/-- A quantitative, channel-dependent gap. The positive slope is proved
to exist; its integral formula occurs in `exists_chiSquare_majorant`. -/
theorem exists_orderTwo_gap (h : Balanced p W q C) {d : ℝ} (hd : 1 < d) :
    ∃ b : ℝ, 0 < b ∧ orderTwoMoment p W q ≤
      1 + C * ((d-1)^2 / phi d) - b *
        (d*C - ∑ i, ∑ j, (p i * charge q W i j) * (W i j / q j)) := by
  obtain ⟨a, b, hb, hab, hs⟩ := exists_chiSquare_majorant hd
  refine ⟨b, hb, ?_⟩
  have hchi := chiSquare_affine_bound h hs
  rw [orderTwoMoment_eq_one_add h, ← hab]
  nlinarith

/-- The output-alphabet envelope allows arbitrary capacity-achieving priors. -/
theorem orderTwo_output_bound (h : Balanced p W q C) (hd : 1 < Fintype.card Y) :
    orderTwoMoment p W q ≤
      1 + C * (((Fintype.card Y : ℝ)-1)^2 / phi (Fintype.card Y)) :=
  orderTwo_bound_from_cost h (by exact_mod_cast hd) (tilted_moment h)

/-- The input-alphabet envelope allows arbitrary capacity-achieving priors. -/
theorem orderTwo_input_bound (h : Balanced p W q C) (hd : 1 < Fintype.card X) :
    orderTwoMoment p W q ≤
      1 + C * (((Fintype.card X : ℝ)-1)^2 / phi (Fintype.card X)) :=
  orderTwo_bound_from_cost h (by exact_mod_cast hd) (input_moment h)

/-- For positive capacity, equality in the finite output envelope is
impossible. No positivity assumption on the input prior is needed. -/
theorem orderTwo_output_bound_strict (h : Balanced p W q C) (hc : 0 < C)
    (hd : 1 < Fintype.card Y) :
    orderTwoMoment p W q <
      1 + C * (((Fintype.card Y : ℝ)-1)^2 / phi (Fintype.card Y)) := by
  let _ : Nonempty Y := Fintype.card_pos_iff.mp (lt_trans Nat.zero_lt_one hd)
  exact orderTwo_strict_bound_from_cost h (by exact_mod_cast hd) (output_cost_moment_strict h hc)

/-- For positive capacity, equality in the finite input envelope is
impossible, including priors containing zero probabilities. -/
theorem orderTwo_input_bound_strict (h : Balanced p W q C) (hc : 0 < C)
    (hd : 1 < Fintype.card X) :
    orderTwoMoment p W q <
      1 + C * (((Fintype.card X : ℝ)-1)^2 / phi (Fintype.card X)) :=
  orderTwo_strict_bound_from_cost h (by exact_mod_cast hd) (input_cost_moment_strict h hc hd)

/-- The smaller alphabet controls the order-two likelihood moment, strictly
at every positive capacity. This is the finite classical envelope. -/
theorem orderTwo_smaller_alphabet_strict (h : Balanced p W q C) (hc : 0 < C)
    (hd : 1 < min (Fintype.card X) (Fintype.card Y)) :
    orderTwoMoment p W q < 1 + C *
      (((min (Fintype.card X) (Fintype.card Y) : ℕ)-1 : ℝ)^2 /
        phi (min (Fintype.card X) (Fintype.card Y) : ℕ)) := by
  rcases le_total (Fintype.card X) (Fintype.card Y) with hh | hh
  · rw [min_eq_left hh] at hd ⊢
    exact orderTwo_input_bound_strict h hc hd
  · rw [min_eq_right hh] at hd ⊢
    exact orderTwo_output_bound_strict h hc hd

/-- Complete positive-capacity order-two envelope, in terms of the smaller
alphabet, with only the balanced-channel certificate and positive capacity
as hypotheses. All scalar and finite-channel steps are proved in this file. -/
theorem finite_classical_capacity_envelope (h : Balanced p W q C) (hc : 0 < C) :
    orderTwoMoment p W q < 1 + C *
      (((min (Fintype.card X) (Fintype.card Y) : ℕ)-1 : ℝ)^2 /
        phi (min (Fintype.card X) (Fintype.card Y) : ℕ)) := by
  have hd := positive_capacity_alphabets h hc
  exact orderTwo_smaller_alphabet_strict h hc (lt_min hd.1 hd.2)

/-- Equality in either count-based envelope occurs exactly at zero capacity. -/
theorem orderTwo_output_equality_iff (h : Balanced p W q C) (hd : 1 < Fintype.card Y) :
    orderTwoMoment p W q =
      1 + C * (((Fintype.card Y : ℝ)-1)^2 / phi (Fintype.card Y)) ↔ C = 0 := by
  constructor
  · intro he
    have hn := capacity_nonneg h
    by_contra hc
    have hp : 0 < C := lt_of_le_of_ne hn (Ne.symm hc)
    exact (orderTwo_output_bound_strict h hp hd).ne he
  · intro hc
    rw [orderTwo_zero_capacity h hc, hc]
    ring

/-! ## An exact nonuniform-prior witness

This familiar binary Z-channel is not claimed to be a new channel. It gives
a small exact counterexample to the false shortcut that capacity optimality
imposes the pointwise likelihood cap `R ≤ min(|X|, |Y|)`.
-/

def zPrior (i : Bool) : ℝ := if i then 2/5 else 3/5
def zChannel (i j : Bool) : ℝ := if i then 1/2 else if j then 0 else 1
def zOutput (j : Bool) : ℝ := if j then 1/5 else 4/5

theorem zChannel_balanced : Balanced zPrior zChannel zOutput (log (5/4)) := by
  have hl : log ((5:ℝ)/8) + log ((5:ℝ)/2) = 2 * log ((5:ℝ)/4) := by
    calc
      _ = log (((5:ℝ)/8) * ((5:ℝ)/2)) := (log_mul (by norm_num) (by norm_num)).symm
      _ = log (((5:ℝ)/4)^2) := by congr 1; norm_num
      _ = _ := by rw [log_pow]; norm_num
  constructor
  · intro i; cases i <;> norm_num [zPrior]
  · norm_num [zPrior, Fintype.sum_bool]
  · intro i j; cases i <;> cases j <;> norm_num [zChannel]
  · intro i; cases i <;> norm_num [zChannel, Fintype.sum_bool]
  · intro j; cases j <;> norm_num [zOutput]
  · norm_num [zOutput, Fintype.sum_bool]
  · intro j; cases j <;> norm_num [zPrior, zChannel, zOutput, Fintype.sum_bool]
  · intro i
    cases i
    · norm_num [zChannel, zOutput, Fintype.sum_bool]
    · norm_num [zChannel, zOutput, Fintype.sum_bool]
      linarith

theorem zChannel_capacity : mutualInformation zPrior zChannel = log (5/4) ∧
    ∀ r : Bool → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i = 1) →
      mutualInformation r zChannel ≤ log (5/4) :=
  ⟨balanced_mutualInformation zChannel_balanced,
    fun r hr hrs => balanced_maximizes_mutualInformation zChannel_balanced r hr hrs⟩

theorem zChannel_likelihood_exceeds_alphabet :
    zChannel true true / zOutput true = 5/2 ∧
      (Fintype.card Bool : ℝ) < zChannel true true / zOutput true := by
  norm_num [zChannel, zOutput]

theorem zChannel_orderTwo_exact : orderTwoMoment zPrior zChannel zOutput = 11/8 := by
  norm_num [orderTwoMoment, zPrior, zChannel, zOutput, Fintype.sum_bool]

theorem zChannel_obeys_strict_envelope :
    (11:ℝ)/8 < 1 + log (5/4) / (2*log 2 - 1) := by
  have hc : 0 < log ((5:ℝ)/4) := log_pos (by norm_num)
  have hh := orderTwo_input_bound_strict zChannel_balanced hc (by decide)
  rw [zChannel_orderTwo_exact] at hh
  norm_num [phi] at hh
  rw [show 2*log 2 - 2 + 1 = 2*log 2 - 1 by ring] at hh
  simpa [div_eq_mul_inv] using hh

end
end InformationUnification.Capacity
