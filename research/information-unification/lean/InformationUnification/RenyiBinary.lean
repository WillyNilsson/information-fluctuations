import InformationUnification.RenyiDeficit
import InformationUnification.CapacityJensen
namespace InformationUnification.Renyi
open Real Finset Extensions.Dispersion Capacity CapacitySupport CapacityFractional CapacityJensen
open ClassicalSymmetric
noncomputable section

/-- All sufficiently small positive capacities admit a binary optimizer
whose normalized moment excess exceeds any smaller coefficient. -/
theorem binary_lower {t b : ℝ} (ht : 0 < t) (hb : b < t*(1+t)) :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 < C → C ≤ c →
      ∃ (p : Fin 2 → ℝ) (W : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → ℝ),
        Balanced p W q C ∧ 1+C*b ≤ moment p W q t := by
  have hc := extendedCoefficient_continuousAt ht (show (0:ℝ) ≤ 1 by norm_num)
  have he : b < extendedCoefficient t 1 := by simpa [extendedCoefficient] using hb
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (lt_mem_nhds he))
  let a := min (δ/2) 1
  have ha : 0 < a := lt_min (by positivity) zero_lt_one
  have ha1 : a ≤ 1 := min_le_right _ _
  have had : a < δ := (min_le_left _ _).trans_lt (by linarith)
  have h := balanced (N := 2) a ⟨ha.le,ha1⟩
  have hp : 0 < rowCapacity 2 a := by
    have hh := row_cost h 0
    rw [← hh]
    apply sum_pos'
    · exact fun j _ => cost_nonneg h 0 j
    refine ⟨0,mem_univ _,?_⟩
    unfold charge
    apply mul_pos (h.qp 0)
    have hn := div_nonneg (h.wn 0 0) (h.qp 0).le
    apply lt_of_le_of_ne (phi_nonneg _ hn)
    intro heq
    have h1 := (phi_eq_zero_iff hn).mp heq.symm
    norm_num [channel,diagonalProbability] at h1
    linarith
  refine ⟨rowCapacity 2 a,hp,?_⟩
  intro C hC hca
  obtain ⟨s,hs,heq⟩ := intermediate_value_Icc ha.le (rowCapacity_continuous 2).continuousOn
    (show C ∈ Set.Icc (rowCapacity 2 0) (rowCapacity 2 a) by
      rw [rowCapacity_zero]; exact ⟨hC.le,hca⟩)
  have hs0 := hs.1
  have hsd := hs.2.trans_lt had
  have H := balanced (N := 2) s ⟨hs0,hs.2.trans ha1⟩
  rw [heq] at H
  refine ⟨_,_,_,H,?_⟩
  rw [moment_eq_one_add_remainder H ht.le]
  apply add_le_add_right
  conv_lhs => rw [← total_cost H]
  simp only [remainderMoment,sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let r := channel s i j / (1/(↑(2:ℕ):ℝ))
  have hr : 0 ≤ r := div_nonneg (H.wn i j) (H.qp j).le
  have hdist : dist r 1 < δ := by
    rw [Real.dist_eq,abs_lt]
    unfold r channel diagonalProbability offProbability
    split <;> norm_num <;> constructor <;> linarith
  have hg : b < extendedCoefficient t r := hd hdist
  have hv : phi r*b ≤ powerRemainder t r := by
    by_cases h1 : r=1
    · simp [h1,powerRemainder,phi]
    have hp' : 0 < phi r := lt_of_le_of_ne (phi_nonneg _ hr)
      (fun hh => h1 ((phi_eq_zero_iff hr).mp hh.symm))
    rw [extendedCoefficient,if_neg h1,coefficient] at hg
    rw [mul_comm]
    exact ((lt_div_iff₀ hp').mp hg).le
  unfold charge
  rw [← mul_assoc, mul_assoc _ (phi _)]
  exact mul_le_mul_of_nonneg_left hv (mul_nonneg (H.pn i) (H.qp j).le)
end
end InformationUnification.Renyi
