import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith

namespace InformationUnification.Renyi
open Real

/-- Existence in the open finite range. -/
theorem parameters {d C : ℝ} (hd : 1 < d) (lo : log (d-1) < C) (hi : C < log d) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ a + (d-1)*b = 1 ∧
      -(a*log a) - (d-1)*(b*log b) = C := by
  have hd0 : 0 < d := by linarith
  have hm := sub_pos.mpr hd
  let F := fun x : ℝ => negMulLog x + (d-1)*negMulLog ((1-x)/(d-1))
  have cont : Continuous F := by
    exact continuous_negMulLog.add (continuous_const.mul
      (continuous_negMulLog.comp ((continuous_const.sub continuous_id').div_const _)))
  have left : F 0 = log (d-1) := by
    simp only [F,negMulLog,zero_mul,neg_zero,zero_add,sub_zero,one_div,log_inv]
    field_simp
  have right : F d⁻¹ = log d := by
    have e : (1-d⁻¹)/(d-1) = d⁻¹ := by field_simp
    unfold F
    rw [e]
    simp only [negMulLog,log_inv]
    field_simp
    ring
  obtain ⟨a,ha,eq⟩ := intermediate_value_Icc (inv_pos.mpr hd0).le cont.continuousOn
    (show C ∈ Set.Icc (F 0) (F d⁻¹) by rw [left,right]; exact ⟨lo.le,hi.le⟩)
  have ap : 0 < a := ha.1.lt_of_ne (by intro h; rw [← h,left] at eq; exact lo.ne eq)
  have au : a < d⁻¹ := ha.2.lt_of_ne (by intro h; rw [h,right] at eq; exact hi.ne eq.symm)
  refine ⟨a,(1-a)/(d-1),ap,?_,?_,?_⟩
  · rw [lt_div_iff₀ hm]
    rw [← one_div,lt_div_iff₀ hd0] at au
    linarith
  · rw [mul_div_cancel₀ _ hm.ne']
    ring
  · unfold F negMulLog at eq
    linarith only [eq]

end InformationUnification.Renyi
