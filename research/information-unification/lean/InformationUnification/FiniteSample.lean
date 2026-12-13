import InformationUnification.TensorTesting
import InformationUnification.QubitNoGo
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Actual finite-copy tests for the bounded-contrast qubit family

The error is minimized over every complex binary POVM on the full tensor
register. The pure-state formula and comparison are proved from matrices.
-/

namespace InformationUnification.FiniteSample
open Matrix Finset TensorTesting
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "R₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "C₂" => Matrix (Fin 2) (Fin 2) ℂ

def realProjector (c s : ℝ) : R₂ := (1/2:ℝ) • (1+Qubit.pauli c s)
def projector (c s : ℝ) : C₂ := QubitNoGo.complexify (realProjector c s)
def faithfulState (B c s : ℝ) : C₂ := QubitNoGo.complexify (Qubit.state B c s)

theorem complexify_real_smul (t : ℝ) (A : R₂) :
    QubitNoGo.complexify (t • A)=t • QubitNoGo.complexify A := by
  ext i j
  simp [QubitNoGo.complexify, Matrix.smul_apply, smul_eq_mul]

theorem realProjector_entries (c s : ℝ) :
    realProjector c s = ![![(1+c)/2,s/2],![s/2,(1-c)/2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realProjector, Qubit.pauli, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem realProjector_hermitian (c s : ℝ) : (realProjector c s).IsHermitian := by
  exact (isHermitian_one.add (Qubit.pauli_selfAdjoint c s).isHermitian).smul
    (IsSelfAdjoint.all _)

theorem realProjector_square (c s : ℝ) (h : c^2+s^2=1) :
    realProjector c s*realProjector c s=realProjector c s := by
  rw [realProjector_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith

theorem realProjector_trace (c s : ℝ) : (realProjector c s).trace=1 := by
  rw [realProjector_entries]
  simp [trace, Matrix.diag, Fin.sum_univ_succ]
  ring

theorem realProjector_sandwich (c s : ℝ) (h : c^2+s^2=1) :
    realProjector c s*realProjector c (-s)*realProjector c s = c^2 • realProjector c s := by
  have hc := congrArg (fun x : ℝ => c*x) h
  have hs := congrArg (fun x : ℝ => s*x) h
  simp only [realProjector_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply, smul_eq_mul] <;>
      nlinarith

theorem realProjector_complement (c s : ℝ) :
    realProjector (-c) (-s)=1-realProjector c s := by
  simp only [realProjector_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem projector_pair (c s : ℝ) (h : c^2+s^2=1) :
    PurePair (projector c s) (projector c (-s)) (c^2) := by
  have hneg : c^2+(-s)^2=1 := by simpa using h
  constructor
  · exact (QubitNoGo.complexify_selfAdjoint _ (realProjector_hermitian c s).isSelfAdjoint).isHermitian
  · exact (QubitNoGo.complexify_selfAdjoint _ (realProjector_hermitian c (-s)).isSelfAdjoint).isHermitian
  · rw [projector, ← map_mul, realProjector_square c s h]
  · rw [projector, ← map_mul, realProjector_square c (-s) hneg]
  · rw [projector, QubitNoGo.complexify_trace, realProjector_trace]
    rfl
  · rw [projector, QubitNoGo.complexify_trace, realProjector_trace]
    rfl
  · simp only [projector, ← map_mul, realProjector_sandwich c s h, complexify_real_smul]
  · have hh := realProjector_sandwich c (-s) hneg
    simp only [neg_neg] at hh
    simp only [projector, ← map_mul, hh, complexify_real_smul]

theorem projector_complement (c s : ℝ) : projector (-c) (-s)=1-projector c s := by
  simp only [projector, realProjector_complement, map_sub, map_one]

theorem complement_projector_pair (c s : ℝ) (h : c^2+s^2=1) :
    PurePair (1-projector c s) (1-projector c (-s)) (c^2) := by
  have hh : (-c)^2+(-s)^2=1 := by simpa using h
  have hp := projector_pair (-c) (-s) hh
  rw [← projector_complement c s, ← projector_complement c (-s)]
  simpa only [neg_neg, neg_sq] using hp

theorem faithfulState_posDef (B c s : ℝ) : (faithfulState B c s).PosDef :=
  QubitNoGo.complexify_posDef _ (Qubit.state_posDef B c s)

theorem faithfulState_trace (B c s : ℝ) (h : c^2+s^2=1) :
    (faithfulState B c s).trace=1 := by
  rw [faithfulState, QubitNoGo.complexify_trace, Qubit.state_trace B c s h]
  rfl

theorem faithfulState_logContrast_spectrum (B c s : ℝ) :
    spectrum ℝ (CFC.log (faithfulState B c s)-CFC.log (faithfulState B c (-s))) =
      {-(B*s),B*s} := by
  simp only [faithfulState]
  rw [QubitNoGo.complexify_log _ (Qubit.state_posDef B c s),
    QubitNoGo.complexify_log _ (Qubit.state_posDef B c (-s)), ← map_sub,
    QubitNoGo.complexify_spectrum, Qubit.log_difference_spectrum]

theorem faithfulState_log_spectrum (B c s : ℝ) (h : c^2+s^2=1) :
    spectrum ℝ (CFC.log (faithfulState B c s)) =
      {Qubit.logCenter B-B/2,Qubit.logCenter B+B/2} := by
  rw [faithfulState, QubitNoGo.complexify_log _ (Qubit.state_posDef B c s),
    QubitNoGo.complexify_spectrum, Qubit.state_log_spectrum B c s h]

theorem faithfulState_mixture (B c s : ℝ) (h : c^2+s^2=1) :
    faithfulState B c s=(1-gibbsSmall B) • projector c s+
      gibbsSmall B • (1-projector c s) := by
  have he : Qubit.state B c s=(1-gibbsSmall B) • realProjector c s+
      gibbsSmall B • (1-realProjector c s) := by
    rw [Qubit.state_entries B c s h, realProjector_entries, QubitNoGo.polarization_gibbs]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, smul_eq_mul] <;> ring
  simp only [faithfulState, he, map_add, complexify_real_smul, map_sub, map_one, projector]

theorem faithfulState_pureMixture (B c s : ℝ) (hB : 0 ≤ B) (h : c^2+s^2=1) :
    PureMixture (c^2) (faithfulState B c s) (faithfulState B c (-s)) := by
  have hneg : c^2+(-s)^2=1 := by simpa using h
  have he0 := (gibbs_small_positive B).le
  have he1 : gibbsSmall B ≤ 1 := (gibbs_small_at_most_half B hB).trans (by norm_num)
  rw [faithfulState_mixture B c s h, faithfulState_mixture B c (-s) hneg]
  exact .convex _ he0 he1 (.atom (projector_pair c s h))
    (.atom (complement_projector_pair c s h))

theorem faithfulState_dominates (B c s : ℝ) (h : c^2+s^2=1) :
    (faithfulState B c s-(1-gibbsSmall B) • projector c s).PosSemidef := by
  rw [faithfulState_mixture B c s h, add_sub_cancel_left]
  exact (complement_projector_pair c s h).left_positive.smul (gibbs_small_positive B).le

theorem tensor_faithfulState_dominates (B c s : ℝ) (hB : 0 ≤ B)
    (h : c^2+s^2=1) (n : ℕ) :
    (tensorPower (faithfulState B c s) n-
      (1-gibbsSmall B)^n • tensorPower (projector c s) n).PosSemidef := by
  have he1 : gibbsSmall B ≤ 1 := (gibbs_small_at_most_half B hB).trans (by norm_num)
  have hh := tensorPower_dominance
    ((projector_pair c s h).left_positive.smul (sub_nonneg.mpr he1))
    (faithfulState_posDef B c s).posSemidef (faithfulState_dominates B c s h) n
  rwa [tensorPower_smul] at hh

/-- Optimal equal-prior error allowing arbitrary joint complex POVMs on
all `n` copies of the actual faithful matrix-exponential states. -/
def copyError (n : ℕ) (B c s : ℝ) : ℝ :=
  optimalError (tensorPower (faithfulState B c s) n)
    (tensorPower (faithfulState B c (-s)) n)

/-- Exact finite-copy mixed/pure comparison. Every matrix, tensor product,
normalization, and optimal binary measurement is part of the proof. -/
theorem finite_copy_comparison (B c s : ℝ) (hB : 0 ≤ B) (h : c^2+s^2=1)
    (hs : s ≠ 0) (n : ℕ) (hn : 0 < n) :
    0 ≤ copyError n B c s-(1-Real.sqrt (1-(c^2)^n))/2 ∧
      copyError n B c s-(1-Real.sqrt (1-(c^2)^n))/2 ≤
        1-(1-gibbsSmall B)^n := by
  have hneg : c^2+(-s)^2=1 := by simpa using h
  have hcs : c^2 < 1 := by nlinarith [sq_pos_of_ne_zero hs]
  have hcn : (c^2)^n < 1 := pow_lt_one₀ (sq_nonneg c) hcs hn.ne'
  have hp := (projector_pair c s h).tensorPower n
  have hm := (faithfulState_pureMixture B c s hB h).tensorPower n
  have hlo := hm.optimalError_lower hcn
  have he0 := (gibbs_small_positive B).le
  have he1 : gibbsSmall B ≤ 1 := (gibbs_small_at_most_half B hB).trans (by norm_num)
  have hw : (1-gibbsSmall B)^n ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr he1) (by linarith)
  have ht (c s : ℝ) (hc : c^2+s^2=1) :
      (tensorPower (faithfulState B c s) n).trace.re=1 := by
    rw [tensorPower_trace, faithfulState_trace B c s hc, one_pow]
    rfl
  have hhi := optimalError_dominance_upper hw hp.left_positive hp.right_positive
    (tensorPower_positive (faithfulState_posDef B c s).posSemidef n)
    (tensorPower_positive (faithfulState_posDef B c (-s)).posSemidef n)
    (ht c s h) (ht c (-s) hneg) hp.left_trace hp.right_trace
    (tensor_faithfulState_dominates B c s hB h n)
    (tensor_faithfulState_dominates B c (-s) hB hneg n)
  rw [hp.optimalError hcn] at hhi
  change (1-Real.sqrt (1-(c^2)^n))/2 ≤ copyError n B c s at hlo
  change copyError n B c s ≤ (1-Real.sqrt (1-(c^2)^n))/2+
    (1-(1-gibbsSmall B)^n) at hhi
  constructor <;> linarith

theorem residual_mass_bound (B : ℝ) (hB : 0 ≤ B) (n : ℕ) :
    1-(1-gibbsSmall B)^n ≤ (n:ℝ)*gibbsSmall B ∧
      (n:ℝ)*gibbsSmall B ≤ (n:ℝ)*Real.exp (-B) := by
  have he1 := gibbs_small_at_most_half B hB
  have hb := one_add_mul_le_pow (a := -gibbsSmall B) (by linarith : -2 ≤ -gibbsSmall B) n
  rw [show 1+-gibbsSmall B=1-gibbsSmall B by ring] at hb
  have he : gibbsSmall B ≤ Real.exp (-B) := by
    rw [gibbsSmall, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos B) (by linarith)
  exact ⟨by linarith, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)⟩

def physicalCopyError (n : ℕ) (B a : ℝ) : ℝ :=
  copyError n B (Real.sqrt (1-(a/B)^2)) (a/B)

/-- The finite-copy theorem in the physical parameters of the manuscript:
fixed log-contrast `2a`, background log-width `B`, and exact finite-copy
error within `n exp(-B)` of the pure-state formula. -/
theorem physical_finite_copy_bound (a B : ℝ) (ha : 0 < a) (hB : a < B)
    (n : ℕ) (hn : 0 < n) :
    0 ≤ physicalCopyError n B a-(1-Real.sqrt (1-(1-a^2/B^2)^n))/2 ∧
      physicalCopyError n B a-(1-Real.sqrt (1-(1-a^2/B^2)^n))/2 ≤
        1-(1-gibbsSmall B)^n ∧
      1-(1-gibbsSmall B)^n ≤ (n:ℝ)*gibbsSmall B ∧
      (n:ℝ)*gibbsSmall B ≤ (n:ℝ)*Real.exp (-B) := by
  have hb : 0 < B := ha.trans hB
  have hs : 0 < a/B := div_pos ha hb
  have hs1 : a/B < 1 := (div_lt_one hb).mpr hB
  have hsq : 0 ≤ 1-(a/B)^2 := by nlinarith
  have hc : (Real.sqrt (1-(a/B)^2))^2+(a/B)^2=1 := by rw [Real.sq_sqrt hsq]; ring
  have hh := finite_copy_comparison B (Real.sqrt (1-(a/B)^2)) (a/B) hb.le hc hs.ne' n hn
  rw [Real.sq_sqrt hsq, div_pow] at hh
  simpa only [physicalCopyError, div_pow] using
    And.intro hh.1 (And.intro hh.2 (residual_mass_bound B hb.le n))

open Filter Topology

/-- A triangular-array binomial limit used for the actual tensor overlaps. -/
theorem binomial_triangular_limit (x : ℕ → ℝ) (N : ℕ → ℕ) (rate : ℝ)
    (hx : Tendsto x atTop (𝓝 0))
    (hpos : ∀ᶠ k in atTop, 0 < x k ∧ x k < 1)
    (hscale : Tendsto (fun k => (N k:ℝ)*x k) atTop (𝓝 rate)) :
    Tendsto (fun k => (1-x k)^(N k)) atTop (𝓝 (Real.exp (-rate))) := by
  have hd : HasDerivAt (fun t : ℝ => Real.log (1-t)) (-1) 0 := by
    convert ((hasDerivAt_id (0:ℝ)).const_sub 1).log (by norm_num) using 1 <;> norm_num
  have hxn : Tendsto x atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx,hpos.mono (fun _ hk => hk.1.ne')⟩
  have hr : Tendsto (fun k => Real.log (1-x k)/x k) atTop (𝓝 (-1:ℝ)) := by
    have hh := hd.tendsto_slope_zero.comp hxn
    simpa only [Function.comp_def, zero_add, sub_zero, Real.log_one, smul_eq_mul,
      div_eq_mul_inv, mul_comm]
      using hh
  have hm : Tendsto (fun k => ((N k:ℝ)*x k)*(Real.log (1-x k)/x k))
      atTop (𝓝 (-rate)) := by simpa using hscale.mul hr
  have he := Real.continuous_exp.continuousAt.tendsto.comp hm
  apply he.congr'
  filter_upwards [hpos] with k hk
  have hi : ((N k:ℝ)*x k)*(Real.log (1-x k)/x k) =
      (N k:ℝ)*Real.log (1-x k) := by field_simp [hk.1.ne']
  dsimp only [Function.comp_def]
  rw [hi, Real.exp_nat_mul, Real.exp_log (sub_pos.mpr hk.2)]

/-- The proved quantum observation-scale limit. Both the sample size and
the faithful quantum states vary, and arbitrary joint measurements are allowed. -/
theorem physical_observation_scale_limit (a τ : ℝ) (ha : 0 < a)
    (B : ℕ → ℝ) (N : ℕ → ℕ)
    (hB : Tendsto B atTop atTop)
    (hN : Tendsto (fun k => (N k:ℝ)/(B k)^2) atTop (𝓝 τ))
    (hn : ∀ᶠ k in atTop, 0 < N k) :
    Tendsto (fun k => physicalCopyError (N k) (B k) a) atTop
      (𝓝 ((1-Real.sqrt (1-Real.exp (-τ*a^2)))/2)) := by
  have hBa : ∀ᶠ k in atTop, a < B k := hB.eventually (eventually_gt_atTop a)
  have hB2 : Tendsto (fun k => (B k)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hB
  have hx : Tendsto (fun k => a^2/(B k)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hB2
  have hpos : ∀ᶠ k in atTop, 0 < a^2/(B k)^2 ∧ a^2/(B k)^2 < 1 := by
    filter_upwards [hBa] with k hk
    have hb : 0 < B k := ha.trans hk
    have hd : 0 < a/(B k) := div_pos ha hb
    have hd1 : a/(B k) < 1 := (div_lt_one hb).mpr hk
    rw [← div_pow]
    constructor <;> nlinarith
  have hs : Tendsto (fun k => (N k:ℝ)*(a^2/(B k)^2)) atTop (𝓝 (τ*a^2)) := by
    convert hN.mul_const (a^2) using 1
    ext k
    ring
  have hl := binomial_triangular_limit (fun k => a^2/(B k)^2) N (τ*a^2) hx hpos hs
  have hpure : Tendsto (fun k => (1-Real.sqrt (1-(1-a^2/(B k)^2)^(N k)))/2)
      atTop (𝓝 ((1-Real.sqrt (1-Real.exp (-τ*a^2)))/2)) := by
    have hone : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hh := (hone.sub ((hone.sub hl).sqrt)).div_const 2
    simpa only [neg_mul] using hh
  have he : Tendsto (fun k => (B k)^2*Real.exp (-(B k))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hB
  have hrem : Tendsto (fun k => (N k:ℝ)*Real.exp (-(B k))) atTop (𝓝 0) := by
    have hh : Tendsto (fun k => ((N k:ℝ)/(B k)^2)*
        ((B k)^2*Real.exp (-(B k)))) atTop (𝓝 0) := by simpa using hN.mul he
    apply hh.congr'
    filter_upwards [hBa] with k hk
    have hb : B k ≠ 0 := (ha.trans hk).ne'
    field_simp [hb]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hpure
    (by simpa using hpure.add hrem)
  · filter_upwards [hBa,hn] with k hk hnk
    have hh := (physical_finite_copy_bound a (B k) ha hk (N k) hnk).1
    linarith
  · filter_upwards [hBa,hn] with k hk hnk
    have hh := physical_finite_copy_bound a (B k) ha hk (N k) hnk
    linarith [hh.2.1,hh.2.2.1,hh.2.2.2]

end
end InformationUnification.FiniteSample
