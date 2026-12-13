import InformationUnification.CapacityStrict
import Mathlib.Data.Fintype.Option

/-!
# Actual erasure channels attain the classical leading asymptotic

The uniform input globally maximizes mutual information. The successful
transmission probability is chosen to give exactly the target capacity,
and the complete likelihood-moment formula is computed from the channel.
-/

namespace InformationUnification.ClassicalErasure
open Finset Real Filter Extensions.Dispersion
open scoped Topology
open InformationUnification.Capacity InformationUnification.CapacityFractional
noncomputable section

variable {N : ℕ} [NeZero N]

def prior : Fin N → ℝ := fun _ => 1/N

def channel (e : ℝ) (i : Fin N) : Option (Fin N) → ℝ
  | none => 1-e
  | some j => if i=j then e else 0

def output (e : ℝ) : Option (Fin N) → ℝ
  | none => 1-e
  | some _ => e/N

omit [NeZero N] in
theorem prior_nonneg : ∀ i : Fin N, 0 ≤ prior i := by
  intro i
  unfold prior
  positivity

theorem prior_sum : ∑ i : Fin N, prior i=1 := by
  simp [prior, NeZero.ne (N:ℝ)]

theorem balanced {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    Balanced (prior (N := N)) (channel e) (output e) (e*log N) := by
  classical
  have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  have hden : 0 < 1-e := sub_pos.mpr he1
  have hratio : e/(e/N)=(N:ℝ) := by field_simp [he.ne',hN.ne']
  have hcell (i j : Fin N) :
      channel e i (some j)*log (channel e i (some j)/output e (some j)) =
        if i=j then e*log N else 0 := by
    by_cases hij : i=j <;> simp [channel,output,hij,hratio]
  refine ⟨prior_nonneg,prior_sum,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    cases j with
    | none => exact hden.le
    | some j => by_cases hij : i=j <;> simp [channel,hij,he.le]
  · intro i
    simp [Fintype.sum_option,channel]
  · intro j
    cases j with
    | none => exact hden
    | some j => exact div_pos he hN
  · simp [Fintype.sum_option,output]
    field_simp [hN.ne']
    ring
  · intro j
    cases j with
    | none =>
        simp [prior,channel,output]
        field_simp [hN.ne']
    | some j =>
        simp [prior,channel,output,mul_ite]
        ring
  · intro i
    rw [Fintype.sum_option]
    simp_rw [hcell]
    simp [channel,output,div_self hden.ne']

theorem capacity {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    mutualInformation (prior (N := N)) (channel e)=e*log N ∧
      ∀ p : Fin N → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i=1) →
        mutualInformation p (channel e) ≤ e*log N :=
  ⟨balanced_mutualInformation (balanced he he1),
    balanced_maximizes_mutualInformation (balanced he he1)⟩

theorem moment_formula {e : ℝ} (he : 0 < e) (he1 : e < 1) (t : ℝ) :
    moment (prior (N := N)) (channel e)
      (outputLaw prior (channel e)) t=1-e+e*(N:ℝ)^t := by
  classical
  have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  have hden : 0 < 1-e := sub_pos.mpr he1
  have hratio : e/(e/N)=(N:ℝ) := by field_simp [he.ne',hN.ne']
  have houtput : outputLaw prior (channel (N := N) e)=output e :=
    funext (balanced he he1).output
  rw [houtput]
  have hcell (i j : Fin N) :
      channel e i (some j)*(channel e i (some j)/output e (some j))^t =
        if i=j then e*(N:ℝ)^t else 0 := by
    by_cases hij : i=j <;> simp [channel,output,hij,hratio]
  have hrow (i : Fin N) :
      (∑ j, channel e i j*(channel e i j/output e j)^t)=1-e+e*(N:ℝ)^t := by
    rw [Fintype.sum_option]
    simp_rw [hcell]
    simp [channel,output,div_self hden.ne']
  unfold moment
  simp_rw [mul_assoc, ← mul_sum, hrow]
  rw [← sum_mul,prior_sum,one_mul]

def normalizedMoment (C t d : ℝ) : ℝ :=
  (1-C/log d+C/log d*d^t)*log d/(C*d^t)

theorem normalizedMoment_tendsto (C t : ℝ) (hC : 0 < C) (ht : 0 < t) :
    Tendsto (normalizedMoment C t) atTop (𝓝 1) := by
  have hl : Tendsto (fun d : ℝ => log d/d^t) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop ht).tendsto_div_nhds_zero
  have hi : Tendsto (fun d : ℝ => 1/d^t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop ht)
  have hh : Tendsto (fun d : ℝ => 1+(log d/d^t)/C-1/d^t) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add (hl.div_const C)).sub hi
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with d hd
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hp : 0 < d^t := Real.rpow_pos_of_pos hd0 _
  unfold normalizedMoment
  field_simp [hC.ne',hp.ne',(log_pos hd).ne']
  ring

/-- At fixed positive capacity, actual erasure channels with the uniform
globally maximizing prior attain the classical leading constant one. -/
theorem eventual_classical_lower_bound (C t ε : ℝ)
    (hC : 0 < C) (ht : 0 < t) (hε : 0 < ε) :
    ∃ d₀ : ℝ, ∀ (N : ℕ) [NeZero N], d₀ ≤ (N:ℝ) →
      ∃ W : Fin N → Option (Fin N) → ℝ,
        (∀ i j, 0 ≤ W i j) ∧ (∀ i, ∑ j, W i j=1) ∧
        mutualInformation prior W=C ∧
        (∀ p : Fin N → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i=1) →
          mutualInformation p W ≤ C) ∧
        1-ε ≤ moment prior W (outputLaw prior W) t*log N/(C*(N:ℝ)^t) := by
  have hlim := (normalizedMoment_tendsto C t hC ht).eventually
    (Ioi_mem_nhds (show 1-ε < (1:ℝ) by linarith))
  have hall : ∀ᶠ d : ℝ in atTop,
      1 < d ∧ C < log d ∧ 1-ε < normalizedMoment C t d := by
    filter_upwards [eventually_gt_atTop (1:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_gt_atTop C),hlim] with d hd hc hm
    exact ⟨hd,hc,hm⟩
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.mp hall
  refine ⟨d₀,?_⟩
  intro N _ hN
  obtain ⟨hd,hupper,hm⟩ := hd₀ N hN
  have hlog : 0 < log N := hC.trans hupper
  have he : 0 < C/log N := div_pos hC hlog
  have he1 : C/log N < 1 := (div_lt_one hlog).mpr hupper
  have hb := balanced (N := N) he he1
  have hcap := capacity (N := N) he he1
  have heq : C/log N*log N=C := div_mul_cancel₀ _ hlog.ne'
  rw [heq] at hcap
  refine ⟨channel (C/log N),hb.wn,hb.ws,hcap.1,hcap.2,?_⟩
  rw [moment_formula he he1]
  exact hm.le

end
end InformationUnification.ClassicalErasure
