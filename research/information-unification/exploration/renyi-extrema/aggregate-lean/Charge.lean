import Average
open Lean.Grind PairwiseCount SlackCount
namespace Endpoint
attribute [local instance] Lean.Grind.Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}

variable {d : Model R K}


theorem inv_mul (a : Inputs d) {i : R} (hi : i ∈ d.M) : d.inv i*d.x i=1 :=
  Field.div_mul_cancel (by have := a.law.high i hi; grind)

theorem basic (a : Inputs d) :
    0 ≤ d.G ∧ 0 ≤ d.I ∧ 7*d.I ≤ 1 ∧ d.p0 ≤ d.q ∧ d.q ≤ 1 := by
  have law := a.law
  have wt := law.wt
  have ng : 0 ≤ d.G := (nonnegative (prob a).1 a.gpos).1
  have ni : 0 ≤ d.I := (nonnegative (f:=d.inv) wt
    (fun i hi => by
      have hh : 0 < d.inv i := divpos (by grind) (law.high i hi)
      grind)).1
  have nm := (nonnegative (f:=fun _ => 1) wt (by intros; grind)).1
  have nj := (nonnegative (f:=fun _ => 1) a.wtJ (by intros; grind)).1
  have upper : E d.M d.p (fun i => d.inv i*7) ≤ E d.M d.p (fun _ => 1) := by
    apply mean_le wt
    intro i hi
    have hh : 0 < d.inv i := divpos (by grind) (law.high i hi)
    have := OrderedRing.mul_le_mul_of_nonneg_left (a.retained i hi)
      (show 0 ≤ d.inv i by grind)
    have := inv_mul a hi
    grind
  rw [SlackCount.scale] at upper
  have := a.excluded
  have := a.least
  have := law.mass
  have := law.slack
  unfold Model.I at ni ⊢
  grind

/-- Decompose the correction coefficient. It pays the J rows even if
the contact δ is negative. The last bound is used in normalization. -/
theorem excluded_mass (a : Inputs d) :
    0 ≤ d.b*E d.J d.p (fun _ => 1)-E d.J d.p d.x ∧
    d.b*E d.J d.p (fun _ => 1)-E d.J d.p d.x ≤ d.b*d.q-d.δ+d.e ∧
    d.δ ≤ 10*(d.q-d.p0) := by
  have hb := a.base
  have low := a.low
  have ha := a.least
  have h₁ := OrderedRing.mul_nonneg low.1 ha.2.2
  have h₂ := OrderedRing.mul_nonneg low.1 (show 0 ≤ d.b by grind)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left ha.2.1 ha.1
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left (show 10 ≤ d.b by grind) ha.1
  have m := (nonnegative (f:=fun _ => 1) a.wtJ (by intros; grind)).1
  have cmp : E d.J d.p d.x ≤ E d.J d.p (fun _ => (1:K)*7) := by
    apply mean_le a.wtJ
    intro i hi
    have := a.xJ i hi
    grind
  rw [SlackCount.scale] at cmp
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_left (show 7 ≤ d.b by grind) m
  have ex := a.excluded
  have hx := congrArg (fun t => d.b*t) ex
  have := a.delta
  have := a.excess
  grind

private theorem least_sum (a : Inputs d) {n m : K}
    (cap : ∀ i ∈ d.M, n*d.x i*d.T i ≤ m) : n*E d.M d.p d.T ≤ m*d.I := by
  have h : E d.M d.p (fun i => d.T i*n) ≤ E d.M d.p (fun i => d.inv i*m) := by
    apply mean_le a.law.wt
    intro i hi
    apply le_cancel (a.law.high i hi)
    have := cap i hi
    have := congrArg (fun t => t*m) (inv_mul a hi)
    grind
  rw [SlackCount.scale,SlackCount.scale] at h
  unfold Model.I
  grind

/-- The two least-price tests imply the stated max correction, without
a bound on the number of additional high rows. -/
theorem least_charge (a : Inputs d) :
    1000000*d.δ ≤ 1000000*(E d.J d.p d.x+E d.J d.p d.T) +
      Stability.correction d.I d.p0 := by
  have eq := a.delta
  have h := a.contact
  have low := a.low
  rcases a.least_bound with ⟨cap,lo⟩ | ⟨cap,lo⟩
  · have := least_sum a (n:=8) (m:=1) cap
    have := OrderedRing.mul_le_mul_of_nonneg_left lo low.1
    unfold Stability.correction
    split <;> grind
  · have := least_sum a (n:=50) (m:=9) cap
    have := OrderedRing.mul_le_mul_of_nonneg_left lo low.1
    unfold Stability.correction
    split <;> grind

/-- Sum the individual charges. Each row, irrespective of its mass,
costs a full .0056 against the N copies of c. -/
theorem sum_charge (a : Inputs d) :
    10000*(E d.J d.p d.x+E d.J d.p d.T-
      d.G*(d.b*E d.J d.p (fun _ => 1)-E d.J d.p d.x))
    ≤ (d.N:K)*(10000*d.c-56) := by
  have aux (rs : List R) (sub : ∀ i ∈ rs, i ∈ d.J) :
      10000*(E rs d.p d.x+E rs d.p d.T-
        d.G*(d.b*E rs d.p (fun _ => 1)-E rs d.p d.x))
      ≤ (rs.length:K)*(10000*d.c-56) := by
    induction rs with
    | nil =>
      simp only [E,List.length_nil,List.map_nil,List.sum_nil,Semiring.natCast_zero]
      grind
    | cons i rs ih =>
      have hh := a.charge i (sub i (by simp))
      have ht := ih (fun j hj => sub j (by simp [hj]))
      simp only [E,List.map_cons,List.sum_cons,List.length_cons,Semiring.natCast_succ] at ht ⊢
      grind
  exact aux d.J (fun _ hi => hi)

theorem positive_budget (a : Inputs d) (pos : 0 ≤ d.δ) :
    Stability.allowance d.N d.D' d.I d.p0 := by
  have ne : d.neg = 0 := by unfold Model.neg; split <;> grind
  have main := main_bound a
  rw [ne] at main
  have hh := OrderedRing.mul_le_mul_of_nonneg_left (excluded_mass a).2.1 (basic a).1
  have := least_charge a
  have := sum_charge a
  unfold Stability.allowance
  grind

theorem costs (a : Inputs d) : 0 ≤ d.D ∧ d.D ≤ d.D' ∧ d.e ≤ d.D' := by
  have wt := (prob a).1
  have pv : 0 ≤ d.v := by have := a.vrange; grind
  have de : 0 ≤ d.D := OrderedRing.mul_nonneg pv (nonnegative wt a.ellpos).1
  have extra : 0 ≤ d.extra := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (show 0 ≤ d.α by have := a.penalty; grind) pv)
      (nonnegative (f:=d.small) wt (fun i hi => (a.indicators i hi).1)).1)
    (nonnegative (f:=d.center) wt (fun i hi => (a.indicators i hi).2)).1
  have ss (rs : List R) : 0 ≤ total rs (fun i => d.c*(1-d.z i)*(1-d.z i)) := by
    induction rs with
    | nil => simp [total]
    | cons i rs ih =>
      have := OrderedRing.mul_nonneg (show 0 ≤ d.c by have := scale_pos a; grind)
        (sq (1-d.z i))
      simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      grind
  have h : 0 ≤ d.S := ss d.M
  have := a.excess
  unfold Model.D'
  grind

theorem negative_budget (a : Inputs d) (neg : d.δ < 0) :
    d.N = 0 ∧ 100000*d.neg < 3 ∧ Stability.allowance d.N d.D' d.I d.p0 := by
  have hn : d.neg = -d.δ := by unfold Model.neg; split <;> grind
  have main := main_bound a
  have hv := basic a
  have hu := excluded_mass a
  have h₁ := OrderedRing.mul_nonneg hv.1 (show 0 ≤ d.b*d.q-d.δ+d.e by grind)
  have nn : 0 ≤ (d.N:K) := OrderedRing.natCast_nonneg
  have cn := a.scale
  have hb := a.base
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ 10*d.c by grind) nn
  have := costs a
  have hc : (d.N:K) < 1 := by grind
  have hz : d.N = 0 := by
    cases he : d.N with
    | zero => rfl
    | succ n =>
      rw [he,Semiring.natCast_succ] at hc
      have hh : 0 ≤ (n:K) := OrderedRing.natCast_nonneg
      grind
  have hlo := a.low
  refine ⟨hz,by grind,?_⟩
  unfold Stability.allowance Stability.correction
  split <;> grind

/-- Both contact signs now give the identical scalar budget. -/
theorem budget (a : Inputs d) :
    100000*d.neg < 3 ∧ Stability.allowance d.N d.D' d.I d.p0 := by
  by_cases hn : d.δ < 0
  · exact (negative_budget a hn).2
  · have h : d.neg = 0 := by unfold Model.neg; split <;> grind
    exact ⟨by grind,positive_budget a (by grind)⟩

#print axioms excluded_mass
#print axioms least_charge
#print axioms sum_charge
#print axioms positive_budget
#print axioms costs
#print axioms negative_budget
#print axioms budget
end Endpoint
