import Price
open Lean.Grind PairwiseCount SlackCount
namespace Endpoint
attribute [local instance] Lean.Grind.Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}

variable {d : Model R K}


/-- The additional linear term in ℓ and the two indicator conditions
used after obtaining the scalar bounds. -/
structure Regions (d : Model R K) : Prop where
  line : ∀ i ∈ d.M, 1000*d.b*d.inv i-883 ≤ 250000*d.ell i
  center : ∀ i ∈ d.M, 48 ≤ d.x i → d.x i ≤ 98 → d.center i = 1
  small : ∀ i ∈ d.M, d.x i ≤ 18 → d.small i = 1

variable {i : R}

private theorem single (rs : List R) (f : R → K) (hn : ∀ i ∈ rs, 0 ≤ f i) :
    0 ≤ total rs f ∧ ∀ i ∈ rs, f i ≤ total rs f := by
  induction rs with
  | nil => simp [total]
  | cons j rs ih =>
    have h := ih (fun k hk => hn k (by simp [hk]))
    have n := hn j (by simp)
    have e : total (j::rs) f = f j+total rs f := by simp [total]
    rw [e]
    refine ⟨by grind,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | tail
    · grind
    · have := h.2 k tail
      grind

/-- Numerical consequences of eliminating J. -/
theorem narrow (a : Inputs d) :
    d.J = [] ∧ d.q = d.p0+d.pa ∧ 1000*d.δ < 9 ∧
    6793 < 100*d.v ∧ d.v < 68 ∧ 10000*(d.v-d.b) < 64 := by
  obtain ⟨hn,hD,hI,hp⟩ := endpoint a
  have empty : d.J = [] := List.length_eq_zero_iff.mp hn
  have step := least_charge a
  have eq := a.excluded
  simp only [empty,E,List.map_nil,List.sum_nil] at step eq
  have hd : 1000*d.δ < 9 := by
    unfold Stability.correction at step
    split at step <;> grind
  have := a.value
  have := a.base
  have := a.excess
  have := costs a
  have := (budget a).1
  have hn : -d.δ ≤ d.neg := by unfold Model.neg; split <;> grind
  grind

private theorem pieces (a : Inputs d) :
    1000000*d.S < 6343 ∧ 1000000*d.extra < 6343 ∧
    ∀ j ∈ d.M, d.c*(1-d.z j)*(1-d.z j) ≤ d.S := by
  have wt := (prob a).1
  have pv : 0 ≤ d.v := by have := a.vrange; grind
  have ex : 0 ≤ d.extra := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (show 0 ≤ d.α by have := a.penalty; grind) pv)
      (nonnegative (f:=d.small) wt (fun j hj => (a.indicators j hj).1)).1)
    (nonnegative (f:=d.center) wt (fun j hj => (a.indicators j hj).2)).1
  have piece : 0 ≤ d.S ∧ ∀ j ∈ d.M, d.c*(1-d.z j)*(1-d.z j) ≤ d.S := by
    apply single
    intro j _
    have := OrderedRing.mul_nonneg (show 0 ≤ d.c by have := scale_pos a; grind)
      (sq (1-d.z j))
    grind
  have h := (endpoint a).2.1
  unfold Model.D' at h
  have := a.excess
  have := (costs a).1
  exact ⟨by grind,by grind,piece.2⟩

/-- Every retained high weighs γᵢ>.128. Bounding 1−z by .2 is enough. -/
theorem retained_floor (a : Inputs d) (hi : i ∈ d.M) : 128 < 1000*d.γ i := by
  have pn : 0 ≤ d.c := by have := scale_pos a; grind
  have low : 16 < 100*d.c := by have := a.base; have := a.scale; grind
  apply Classical.byContradiction
  intro hn
  have h : 0 ≤ 5*(1-d.z i)-1 := by
    have := (diagonal a hi).2.2
    apply Classical.byContradiction
    intro hl
    have := OrderedRing.mul_nonneg pn (show 0 ≤ 1-5*(1-d.z i) by grind)
    grind
  have := OrderedRing.mul_nonneg h (show 0 ≤ 5*(1-d.z i)+1 by grind)
  have := OrderedRing.mul_nonneg pn (show 0 ≤ 25*(1-d.z i)*(1-d.z i)-1 by grind)
  have := (pieces a).2.2 i hi
  have := (pieces a).1
  grind

/-- The affine term alone pays at least .1 per unit of mass with s<50. -/
theorem short_debit (a : Inputs d) (r : Regions d) (hi : i ∈ d.M)
    (low : d.x i < 48) : 1 < 10*d.x i*d.ell i := by
  have := OrderedRing.mul_le_mul_of_nonneg_left (r.line i hi)
    (show 0 ≤ d.x i by have := a.retained i hi; grind)
  have := congrArg (fun y => d.b*y) (inv_mul a hi)
  have := a.base
  grind

/-- Derive the pointwise debit off the central interval from the
linear and positive-part terms already used by the comparison. -/
theorem outside (a : Inputs d) (r : Regions d) (hi : i ∈ d.M) :
    7-7*d.center i ≤ 10000*d.ell i := by
  have n := (a.indicators i hi).2
  have l := a.ellpos i hi
  by_cases low : d.x i < 48
  · have := short_debit a r hi low
    have := OrderedRing.mul_nonneg (show 0 ≤ 48-d.x i by grind) l
    grind
  by_cases top : d.x i ≤ 98
  · have := r.center i hi (by grind) top
    grind
  have h : 16 ≤ 100*d.r i := by
    have hb := a.base
    have hp : 0 ≤ d.b*d.inv i := OrderedRing.mul_nonneg (by grind)
      (by have z : 0 < d.inv i := divpos (by grind) (a.law.high i hi); grind)
    have := OrderedRing.mul_nonneg hp (show 0 ≤ d.x i-98 by grind)
    have := congrArg (fun y => d.b*y) (inv_mul a hi)
    have := a.part i hi
    grind
  have := OrderedRing.mul_nonneg (show 0 ≤ 100*d.r i-16 by grind)
    (show 0 ≤ 100*d.r i+16 by grind)
  have := a.quadratic i hi
  grind

theorem center_mass (a : Inputs d) (r : Regions d) : 86 < 100*E d.M d.π d.center := by
  obtain ⟨wt,mass⟩ := prob a
  have h : E d.M d.π (fun i => 7+(-7)*d.center i) ≤
      E d.M d.π (fun i => 0+10000*d.ell i) := by
    apply mean_le wt
    intro i hi
    have := outside a r hi
    grind
  rw [affine mass,affine mass] at h
  have := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ d.v by have := a.vrange; grind)
  have v := narrow a
  have hd := (costs a).2.1
  unfold Model.D at hd
  have := (endpoint a).2.1
  apply Classical.byContradiction
  intro small
  have := OrderedRing.mul_nonneg (show 0 ≤ d.v by grind)
    (show 0 ≤ 86-100*E d.M d.π d.center by grind)
  grind

/-- Even one retained row with s≤20 would exhaust the pair penalty. -/
theorem no_small (a : Inputs d) (r : Regions d) (hi : i ∈ d.M) : 18 < d.x i := by
  apply Classical.byContradiction
  intro small
  have wt := (prob a).1
  have h : d.π i*d.small i ≤ E d.M d.π d.small :=
    (single d.M (fun j => d.π j*d.small j) (fun j hj => OrderedRing.mul_nonneg
      (show 0 ≤ d.π j by have := wt j hj; grind) (a.indicators j hj).1)).2 i hi
  rw [r.small i hi (by grind)] at h
  have pv := mean_pos a.law
  have w : d.π i*d.v = d.γ i := Field.div_mul_cancel (by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ d.v by grind)
  have := retained_floor a hi
  have := center_mass a r
  have := OrderedRing.mul_nonneg (show 0 ≤ 1000*d.v*E d.M d.π d.small-128 by grind)
    (show 0 ≤ E d.M d.π d.center by grind)
  have eq := congrArg (fun y => y*d.v*E d.M d.π d.small*E d.M d.π d.center) a.penalty
  have cap := (pieces a).2.1
  unfold Model.extra at cap
  grind

/-- Integrating the line lower bound gives q>.09 directly. -/
theorem missing_mass (a : Inputs d) (r : Regions d) : 9 < 100*d.q := by
  obtain ⟨wt,mass⟩ := prob a
  have cmp : E d.M d.π (fun i => -883+(1000*d.b)*d.inv i) ≤
      E d.M d.π (fun i => 0+250000*d.ell i) := by
    apply mean_le wt
    intro i hi
    have := r.line i hi
    grind
  rw [affine mass,affine mass] at cmp
  have := OrderedRing.mul_le_mul_of_nonneg_left cmp (show 0 ≤ d.v by have := a.vrange; grind)
  have := congrArg (fun y => d.b*y) (weight_identity a).1
  have le := (costs a).2.1
  unfold Model.D at le
  have := (endpoint a).2.1
  have := (coarse a).1
  have := a.base
  apply Classical.byContradiction
  intro small
  have := OrderedRing.mul_nonneg (show 0 ≤ d.b by grind) (show 0 ≤ 9-100*d.q by grind)
  grind

/-- Only the two pointwise bounds on the retained scales are needed.
They are used after excluding the region s≤20. -/
structure ScaleCaps (d : Model R K) (w : R → K) : Prop where
  short : ∀ i ∈ d.M, 18 < d.x i → d.x i < 48 → 10*w i ≤ 11*d.p i
  long : ∀ i ∈ d.M, 48 ≤ d.x i → 100*w i ≤ 37*d.p i

/-- Charge the surcharge below 50 directly to the debit xℓ.
This improves the bound .45 on the sum of retained scales to .384. -/
theorem scale_sum (a : Inputs d) (r : Regions d) {w : R → K} (cap : ScaleCaps d w) :
    1000*total d.M w < 384 := by
  have each (i : R) (hi : i ∈ d.M) : 100*w i ≤ 37*d.p i + 730*d.p i*(d.x i*d.ell i) := by
    have p : 0 ≤ d.p i := by have := a.law.wt i hi; grind
    by_cases small : d.x i < 48
    · have h := cap.short i hi (no_small a r hi) small
      have := OrderedRing.mul_nonneg p (show 0 ≤ 10*d.x i*d.ell i-1 by
        have := short_debit a r hi small; grind)
      grind
    · have h := cap.long i hi (by grind)
      have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg p
        (show 0 ≤ d.x i by grind)) (a.ellpos i hi)
      grind
  have sum (rs : List R) (sub : ∀ i ∈ rs, i ∈ d.M) :
      100*total rs w ≤ 37*E rs d.p (fun _ => 1) + 730*E rs d.p (fun i => d.x i*d.ell i) := by
    induction rs with
    | nil => simp [total,E]; grind
    | cons i rs ih =>
      have h := ih (fun j hj => sub j (by simp [hj]))
      have l := each i (sub i (by simp))
      simp only [total,E,List.map_cons,List.sum_cons] at h ⊢
      grind
  have law := a.law
  have pv := mean_pos law
  have eq : E d.M d.π d.ell*d.v = E d.M d.p (fun j => d.x j*d.ell j) := by
    have e : E d.M d.π d.ell = E d.M d.π (fun j => d.x j*d.ell j/d.x j) := by
      apply agree
      intro j hj
      apply PairwiseCount.cancel (law.high j hj)
      have := law.high j hj
      rw [Field.div_mul_cancel (by grind)]
      grind
    rw [e]
    exact SlackCount.change pv law.high d.p (fun j => d.x j*d.ell j)
  have := sum d.M (fun _ hi => hi)
  have := law.mass
  have := missing_mass a r
  have := (endpoint a).2.1
  have h := (costs a).2.1
  unfold Model.D at h
  grind

/-- Consolidated conclusion of §§4–5 and the opening of §6. -/
theorem retained (a : Certificates d) (r : Regions d) {w : R → K} (cap : ScaleCaps d w) :
    d.J = [] ∧ d.q = d.p0+d.pa ∧ 1000000*d.D' < 6343 ∧
    1000000*d.I < 18033 ∧ 1000000*d.p0 < 204114 ∧ 9 < 100*d.q ∧
    86 < 100*E d.M d.π d.center ∧
    (∀ i ∈ d.M, 128 < 1000*d.γ i ∧ 18 < d.x i) ∧ 1000*total d.M w < 384 := by
  have h := inputs a
  obtain ⟨_,hd,hI,hp⟩ := endpoint h
  exact ⟨(narrow h).1,(narrow h).2.1,hd,hI,hp,missing_mass h r,center_mass h r,
    fun _ hi => ⟨retained_floor h hi,no_small h r hi⟩,scale_sum h r cap⟩

#print axioms narrow
#print axioms retained_floor
#print axioms short_debit
#print axioms outside
#print axioms center_mass
#print axioms no_small
#print axioms missing_mass
#print axioms scale_sum
#print axioms retained
end Endpoint
