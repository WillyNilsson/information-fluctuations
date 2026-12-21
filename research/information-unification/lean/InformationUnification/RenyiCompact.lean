import InformationUnification.RenyiParameters
import InformationUnification.ClassicalSymmetric
import InformationUnification.RenyiSpectrum

namespace InformationUnification.Renyi
open Real Finset Filter Topology Capacity CapacityFractional CapacitySupport Extensions.Dispersion
noncomputable section
variable {d : ℕ}
abbrev Pair (d : ℕ) := (Fin d → ℝ) × (Fin d → Fin d → ℝ)
def law (z : Pair d) := outputLaw z.1 z.2
def obj (t : ℝ) (z : Pair d) := moment z.1 z.2 (law z) t
def info (z : Pair d) :=
  (∑ j, negMulLog (law z j)) - ∑ i, z.1 i * ∑ j, negMulLog (z.2 i j)
def prob (p : Fin d → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def feasible (d : ℕ) (C : ℝ) : Set (Pair d) :=
  {z | prob z.1 ∧ (∀ i, prob (z.2 i)) ∧ info z = C ∧
    ∀ r, prob r → info (r,z.2) ≤ C}

theorem coord {p : Fin d → ℝ} (h : prob p) (i : Fin d) : p i ≤ 1 :=
  (single_le_sum (f := p) (fun j _ => h.1 j) (mem_univ i)).trans_eq h.2

theorem law_prob {z : Pair d} (hp : prob z.1) (hw : ∀ i, prob (z.2 i)) :
    prob (law z) := by
  refine ⟨fun j => sum_nonneg (s := univ) fun i _ => mul_nonneg (hp.1 i) ((hw i).1 j),?_⟩
  unfold law outputLaw
  rw [sum_comm]
  simp_rw [← mul_sum, fun i => (hw i).2, mul_one]
  exact hp.2

theorem cell_le {z : Pair d} (hp : prob z.1) (hw : ∀ i, prob (z.2 i)) (i j : Fin d) :
    z.1 i * z.2 i j ≤ law z j :=
  single_le_sum (f := fun x => z.1 x * z.2 x j)
    (fun x _ => mul_nonneg (hp.1 x) ((hw x).1 j)) (mem_univ i)

theorem info_eq (z : Pair d) (hp : prob z.1) (hw : ∀ i, prob (z.2 i)) :
    mutualInformation z.1 z.2 = info z := by
  have hc (i j : Fin d) : z.1 i*z.2 i j*log (z.2 i j/law z j) =
      -(z.1 i*z.2 i j)*log (law z j) - z.1 i*negMulLog (z.2 i j) := by
    by_cases hz : z.1 i*z.2 i j = 0
    · rcases mul_eq_zero.mp hz with h|h <;> simp [h,negMulLog]
    have hq : 0 < law z j := lt_of_lt_of_le
      (lt_of_le_of_ne (mul_nonneg (hp.1 i) ((hw i).1 j)) (Ne.symm hz)) (cell_le hp hw i j)
    rw [log_div (right_ne_zero_of_mul hz) hq.ne',negMulLog]
    ring
  change (∑ i, ∑ j, z.1 i*z.2 i j*log (z.2 i j/law z j)) = _
  simp_rw [hc, sum_sub_distrib, ← mul_sum]
  unfold info
  congr 1
  rw [sum_comm]
  simp_rw [← sum_mul, sum_neg_distrib]
  rfl

theorem cont_law (j : Fin d) : Continuous (fun z : Pair d => law z j) := by
  unfold law outputLaw
  fun_prop

theorem cont_info : Continuous (info (d := d)) := by
  unfold info
  exact (continuous_finsetSum _ fun j _ => continuous_negMulLog.comp (cont_law j)).sub
    (continuous_finsetSum _ fun i _ => (by fun_prop : Continuous (fun z : Pair d => z.1 i)).mul
      (continuous_finsetSum _ fun j _ => continuous_negMulLog.comp
        (by fun_prop : Continuous (fun z : Pair d => z.2 i j))))

private theorem isClosed_setOf_forall {α : Type*} [TopologicalSpace α] {ι : Sort*}
    {P : α → ι → Prop} (h : ∀ i, IsClosed {z | P z i}) : IsClosed {z | ∀ i, P z i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem compact_feasible (d : ℕ) (C : ℝ) : IsCompact (feasible d C) := by
  have closed (f : Pair d → Fin d → ℝ) (hf : Continuous f) :
      IsClosed {z | prob (f z)} := by
    exact (isClosed_setOf_forall fun i => isClosed_le continuous_const
      ((continuous_apply i).comp hf)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ =>
          (continuous_apply i).comp hf) continuous_const)
  have hc : IsClosed (feasible d C) := by
    refine (closed Prod.fst continuous_fst).inter (IsClosed.inter ?_ (IsClosed.inter
      (isClosed_eq cont_info continuous_const) ?_))
    · exact isClosed_setOf_forall fun i => closed (fun z => z.2 i) (by fun_prop)
    · exact isClosed_setOf_forall fun r => isClosed_setOf_forall fun _ =>
        isClosed_le (cont_info.comp (continuous_const.prodMk continuous_snd)) continuous_const
  refine (isCompact_Icc (a := (0 : Pair d)) (b := 1)).of_isClosed_subset hc ?_
  intro z hz
  exact ⟨⟨hz.1.1,fun i => (hz.2.1 i).1⟩,⟨coord hz.1,fun i => coord (hz.2.1 i)⟩⟩

variable {z : Pair d} {C t : ℝ}

theorem feasible_iff (hp : prob z.1) (hw : ∀ i, prob (z.2 i)) :
    z ∈ feasible d C ↔ mutualInformation z.1 z.2 = C ∧
      ∀ r, prob r → mutualInformation r z.2 ≤ C := by
  rw [info_eq z hp hw]
  exact ⟨fun h => ⟨h.2.2.1,fun r hr => (info_eq (r,z.2) hr hw).le.trans (h.2.2.2 r hr)⟩,
    fun h => ⟨hp,hw,h.1,fun r hr => (info_eq (r,z.2) hr hw).symm.le.trans (h.2 r hr)⟩⟩

theorem feasible_nonempty [NeZero d] (hC : 0 ≤ C) (hu : C ≤ log d) :
    (feasible d C).Nonempty := by
  obtain ⟨s,_,h⟩ := ClassicalSymmetric.exists_balanced_capacity C hC hu
  refine ⟨(ClassicalErasure.prior, ClassicalSymmetric.channel s),?_⟩
  exact (feasible_iff ⟨h.pn,h.ps⟩ (fun i => ⟨h.wn i,h.ws i⟩)).mpr
    ⟨balanced_mutualInformation h,fun r hr => balanced_maximizes_mutualInformation h r hr.1 hr.2⟩

theorem opt (hz : z ∈ feasible d C) (r : Fin d → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hs : ∑ i, r i = 1) : mutualInformation r z.2 ≤ mutualInformation z.1 z.2 := by
  have e := (feasible_iff hz.1 hz.2.1).mp hz
  exact (e.2 r ⟨hr,hs⟩).trans_eq e.1.symm

end
end InformationUnification.Renyi
namespace InformationUnification.Renyi
open Real Finset Filter Topology Capacity CapacityFractional CapacitySupport Extensions.Dispersion
noncomputable section
variable {d : ℕ} {z : Pair d} {C t : ℝ}

theorem active_bound {X Y : Type*} [Fintype X] [Fintype Y]
    {p : X → ℝ} {W : X → Y → ℝ} {q : Y → ℝ}
    (h : Balanced p W q C) (i : X) (j : Y) : W i j * (-log (q j)) ≤ C + 1 := by
  have eq (k : Y) : q k * phi (W i k / q k) =
      W i k * log (W i k / q k) - W i k + q k := by
    have := (h.qp k).ne'
    unfold phi
    field_simp
  have sum : (∑ k, q k * phi (W i k / q k)) = C := by
    simp_rw [eq, sum_add_distrib, sum_sub_distrib,h.row,h.ws,h.qs]
    ring
  have ub := (single_le_sum (f := fun k => q k * phi (W i k / q k))
    (fun k _ => mul_nonneg (h.qp k).le (phi_nonneg _ (div_nonneg (h.wn i k) (h.qp k).le)))
    (mem_univ j)).trans_eq sum
  rw [eq] at ub
  have low := phi_nonneg _ (h.wn i j)
  unfold phi at low
  by_cases hw : W i j = 0
  · rw [hw] at ub ⊢
    linarith [h.qp j]
  rw [log_div hw (h.qp j).ne'] at ub
  linarith [h.qp j]

theorem active_cost (hz : z ∈ feasible d C) (i j : Fin d)
    (hi : 0 < z.1 i) (hj : 0 < law z j) :
    z.2 i j * (-log (law z j)) ≤ C + 1 := by
  have h := balanced_restriction_of_optimizer z.1 z.2 hz.1.1 hz.1.2
    (fun x => (hz.2.1 x).1) (fun x => (hz.2.1 x).2) (opt hz)
  have he := active_bound h ⟨i,hi⟩ ⟨j,hj⟩
  rw [restricted_output _ _ hz.1.1, ((feasible_iff hz.1 hz.2.1).mp hz).1] at he
  exact he

def term (t : ℝ) (i j : Fin d) (z : Pair d) :=
  z.1 i * z.2 i j * (z.2 i j / law z j)^t

theorem vanish (_hz : z ∈ feasible d C) (ht : 0 < t) (ht1 : t ≤ 1) (i j : Fin d)
    (h0 : law z j = 0) : ContinuousWithinAt (term t i j) (feasible d C) z := by
  have zero : term t i j z = 0 := by simp [term,h0,zero_rpow ht.ne']
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε ^ t⁻¹
  have hd : 0 < δ := rpow_pos_of_pos he _
  have small : ∀ᶠ u in 𝓝[feasible d C] z, law u j < exp (-(C+1)/δ) :=
    (cont_law j).continuousWithinAt.eventually (gt_mem_nhds (by change law z j < _; rw [h0]; exact exp_pos _))
  filter_upwards [small, self_mem_nhdsWithin] with u hu hf
  have hp := hf.1
  have hw := hf.2.1
  have hq := law_prob hp hw
  have hn := (hw i).1 j
  rw [zero,Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ term t i j u from
    mul_nonneg (mul_nonneg (hp.1 i) hn) (rpow_nonneg (div_nonneg hn (hq.1 j)) _))]
  rcases (hp.1 i).eq_or_lt with hi|hi
  · simpa [term,← hi] using he
  rcases (hq.1 j).eq_or_lt with hj|hj
  · simpa [term,← hj,zero_rpow ht.ne'] using he
  have hlog := log_lt_log hj hu
  rw [log_exp,lt_div_iff₀ hd] at hlog
  have hneg : 0 ≤ -log (law u j) := neg_nonneg.mpr (log_nonpos hj.le (coord hq j))
  have hδ : u.2 i j < δ := by
    by_contra! hbad
    linarith [mul_le_mul_of_nonneg_right hbad hneg,active_cost hf i j hi hj]
  have hpow := rpow_lt_rpow hn hδ ht
  rw [show δ^t = ε from rpow_inv_rpow he.le ht.ne'] at hpow
  refine lt_of_le_of_lt ?_ hpow
  unfold term
  rw [div_rpow hn hj.le, ← mul_div_assoc, div_le_iff₀ (rpow_pos_of_pos hj _), mul_comm _ (law u j ^ t)]
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hn _)
  refine (cell_le hp hw i j).trans ?_
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hj (coord hq j) ht1

theorem attains [NeZero d] (ht : 0 < t) (hC : 0 ≤ C) (hu : C ≤ log d)
    (cond : t ≤ 1 ∨ ∀ z ∈ feasible d C, ∀ j, 0 < law z j) :
    ∃ z ∈ feasible d C, IsMaxOn (obj t) (feasible d C) z := by
  apply (compact_feasible d C).exists_isMaxOn (feasible_nonempty hC hu)
  change ContinuousOn (fun z : Pair d => ∑ i, ∑ j, term t i j z) _
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  intro z hz
  by_cases h : law z j = 0
  · exact vanish hz ht (cond.resolve_right (fun k => (k z hz j).ne' h)) i j h
  have hp : Continuous (fun u : Pair d => u.1 i) := by fun_prop
  have hw : Continuous (fun u : Pair d => u.2 i j) := by fun_prop
  exact (hp.mul hw).continuousWithinAt.mul
    ((hw.continuousWithinAt.div (cont_law j).continuousWithinAt h).rpow_const (Or.inr ht.le))

theorem uniform_gap [NeZero d] (hC : 0 < C) (hu : C ≤ log d)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ z ∈ feasible d C, IsMaxOn (obj t) (feasible d C) z ∧
      obj t z < 1+C*coefficient t d := by
  obtain ⟨z,hz,hmax⟩ := attains ht hC.le hu (Or.inl ht1)
  have he := ((feasible_iff hz.1 hz.2.1).mp hz).1
  have hs := CapacityStrict.capacity_envelope_of_optimizer_strict z.1 z.2
    hz.1.1 hz.1.2 (fun i => (hz.2.1 i).1) (fun i => (hz.2.1 i).2) (opt hz)
    (he.symm ▸ hC) ht ht1
  rw [he,Fintype.card_fin,min_self] at hs
  exact ⟨z,hz,hmax,hs⟩

end
end InformationUnification.Renyi

namespace InformationUnification.Renyi
open Real Finset Capacity CapacityFractional CapacitySupport Extensions.Dispersion
noncomputable section
variable {d : ℕ} {z : Pair d} {C t a b : ℝ}

theorem output_entropy (hz : z ∈ feasible d C) : C ≤ -∑ j, law z j * log (law z j) := by
  have hn : 0 ≤ ∑ i, z.1 i * ∑ j, negMulLog (z.2 i j) := by
    refine sum_nonneg fun i _ => mul_nonneg (hz.1.1 i) (sum_nonneg fun j _ => ?_)
    have hw := hz.2.1 i
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hw.1 j))
      (log_nonpos (hw.1 j) (coord hw j))
  have he := hz.2.2.1
  unfold info at he
  simp only [negMulLog,neg_mul,sum_neg_distrib] at he hn
  linarith

theorem deterministic_cost {X Y : Type*} [Fintype X] [Fintype Y]
    {p : X → ℝ} {W : X → Y → ℝ} {q : Y → ℝ}
    (h : Balanced p W q C) (i : X) (j : Y) (he : W i j = 1) : -log (q j) = C := by
  classical
  have hr := h.row i
  rw [sum_eq_single j] at hr
  · simpa [he] using hr
  · intro k _ hne
    have hs := single_le_sum (f := W i) (fun u _ => h.wn i u)
      (mem_erase.mpr ⟨hne,mem_univ k⟩ : k ∈ univ.erase j)
    rw [sum_erase_eq_sub (mem_univ j),h.ws,he,sub_self] at hs
    rw [le_antisymm hs (h.wn i k),zero_mul]
  · simp

theorem fractional_cell [NeZero d] (hz : z ∈ feasible d C) (hu : C < log d)
    (hq : ∀ j, 0 < law z j) :
    ∃ i j, 0 < z.1 i * z.2 i j ∧ z.2 i j < 1 := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hex : ∃ j, law z j ≤ (d : ℝ)⁻¹ := by
    by_contra! h
    have hs := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => h j)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hd.ne',
      (law_prob hz.1 hz.2.1).2] at hs
    exact lt_irrefl _ hs
  obtain ⟨j,hj⟩ := hex
  have hj' : (∑ i, z.1 i * z.2 i j) ≠ 0 := (hq j).ne'
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hj'
  have hip := lt_of_le_of_ne (hz.1.1 i) (Ne.symm (left_ne_zero_of_mul hi))
  refine ⟨i,j,lt_of_le_of_ne (mul_nonneg (hz.1.1 i) ((hz.2.1 i).1 j)) (Ne.symm hi),
    (coord (hz.2.1 i) j).lt_of_ne ?_⟩
  intro he
  have h := balanced_restriction_of_optimizer z.1 z.2 hz.1.1 hz.1.2
    (fun x => (hz.2.1 x).1) (fun x => (hz.2.1 x).2) (opt hz)
  have hc := deterministic_cost h ⟨i,hip⟩ ⟨j,hq j⟩ he
  rw [restricted_output _ _ hz.1.1, ((feasible_iff hz.1 hz.2.1).mp hz).1] at hc
  change -log (law z j) = C at hc
  have hl := log_le_log (hq j) hj
  rw [log_inv] at hl
  linarith

theorem strict_power [NeZero d] (hz : z ∈ feasible d C) (hu : C < log d)
    (hq : ∀ j, 0 < law z j) (ht : 1 < t) :
    obj t z < ∑ j, (law z j)^(1-t) := by
  have ht0 : 0 < t := by linarith
  let upper := fun i j => z.1 i * z.2 i j * (1/law z j)^t
  have le (i j : Fin d) : term t i j z ≤ upper i j :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow
      (div_nonneg ((hz.2.1 i).1 j) (hq j).le)
      (div_le_div_of_nonneg_right (coord (hz.2.1 i) j) (hq j).le) ht0.le)
      (mul_nonneg (hz.1.1 i) ((hz.2.1 i).1 j))
  obtain ⟨i,j,hp,hw⟩ := fractional_cell hz hu hq
  have lt : term t i j z < upper i j :=
    mul_lt_mul_of_pos_left (rpow_lt_rpow (div_nonneg ((hz.2.1 i).1 j) (hq j).le)
      (div_lt_div_of_pos_right hw (hq j)) ht0) hp
  have hs : (∑ x, ∑ y, term t x y z) < ∑ x, ∑ y, upper x y :=
    sum_lt_sum (fun x _ => sum_le_sum (fun y _ => le x y))
      ⟨i,mem_univ i,sum_lt_sum (fun y _ => le i y) ⟨j,mem_univ j,lt⟩⟩
  refine hs.trans_eq ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  unfold upper
  rw [← sum_mul]
  change law z y * (1/law z y)^t = _
  rw [one_div,inv_rpow (hq y).le,sub_eq_add_neg,rpow_add (hq y),rpow_one,rpow_neg (hq y).le]

theorem strict_classical [NeZero d] (hd : 1 < (d : ℝ))
    (lo : log ((d : ℝ)-1) < C) (hi : C < log d) (ht : 1 < t) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ a + (d - 1 : ℝ)*b = 1 ∧
      -(a*log a) - (d - 1 : ℝ)*(b*log b) = C ∧
      ∃ z ∈ feasible d C, IsMaxOn (obj t) (feasible d C) z ∧
        obj t z < a^(1-t) + (d - 1 : ℝ)*b^(1-t) := by
  obtain ⟨a,b,ha,hab,hm,hc⟩ := parameters hd lo hi
  have hm' : a + (Fintype.card (Fin d) - 1 : ℝ)*b = 1 := by simpa using hm
  have hh (u : Pair d) (h : u ∈ feasible d C) :
      -(a*log a) - (Fintype.card (Fin d) - 1 : ℝ)*(b*log b) ≤
        -∑ j, law u j * log (law u j) := by
    rw [Fintype.card_fin,hc]
    exact output_entropy h
  have pos (u : Pair d) (h : u ∈ feasible d C) (j : Fin d) : 0 < law u j := by
    have q := law_prob h.1 h.2.1
    exact ha.trans_le (entropy_floor _ q.1 q.2 ha hab hm' (hh u h) j)
  have hd2 : 2 ≤ d := Nat.succ_le_of_lt (by exact_mod_cast hd : 1 < d)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hC := (log_nonneg (show (1 : ℝ) ≤ d-1 by linarith)).trans lo.le
  obtain ⟨u,h,hmax⟩ := attains (show 0 < t by linarith) hC hi.le (Or.inr pos)
  have q := law_prob h.1 h.2.1
  have bound := power_envelope _ q.1 q.2 ha hab ht hm' (hh u h)
  rw [Fintype.card_fin] at bound
  exact ⟨a,b,ha,hab,hm,hc,u,h,hmax,(strict_power h hi (pos u h) ht).trans_le bound⟩

end
end InformationUnification.Renyi
