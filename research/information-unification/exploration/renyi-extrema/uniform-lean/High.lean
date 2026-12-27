import Columns
open Lean.Grind
namespace UniformShift
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}
namespace High

/- Separate dual argument for the saturated case. Here M is the full
support and c is the unshifted scale B/(k+j). The auxiliary coefficient
attached to a column is already absorbed in Δ, P and ker. -/
def rate (d : Model R K) (c : K) (f : R → K) (i : R) := f i*f i/(c*d.Δ i)
def pay (d : Model R K) (c : K) (i : R) := c*(d.Δ i/d.P i)
def residual (d : Model R K) (c : K) (f : R → K) (i t : R) :=
  2*f i-d.s i+d.α i*(d.B-d.s t)-rate d c f i*d.ker i t-d.U i+d.U t

def defect (d : Model R K) (c : K) (i : R) :=
  pay d c i - d.s i - d.U i + E d.M d.m d.U

structure Certificate (d : Model R K) (c : K) (f : R → K) : Prop where
  positive : ∀ i ∈ d.M, 0 < d.m i
  norm : mass d.M d.m = 1
  scale : 0 < c
  total : c*(d.k+d.j)=d.B
  count : Count d
  prices : ∀ i ∈ d.M, d.P i = E d.M d.m (d.ker i)
  correction : ∀ i ∈ d.M, 0 ≤ d.α i
  pair : ∀ i ∈ d.M, ∀ t ∈ d.M, 0 ≤ residual d c f i t

variable {d : Model R K}
variable {c : K} {f : R → K} {i : R}

private theorem zero {rs : List R} {p g : R → K}
    (wt : ∀ i ∈ rs, 0 < p i) (nn : ∀ i ∈ rs, 0 ≤ g i) (le : E rs p g ≤ 0) :
    ∀ i ∈ rs, g i = 0 := by
  induction rs with
  | nil => simp
  | cons j rs ih =>
    have w : ∀ k ∈ rs, 0 < p k := fun k hk => wt k (by simp [hk])
    have n : ∀ k ∈ rs, 0 ≤ g k := fun k hk => nn k (by simp [hk])
    have h := nonneg (p:=p) (fun k hk => by have := w k hk; grind) n
    have pj := wt j (by simp)
    have h₁ := nn j (by simp)
    have h₂ := OrderedRing.mul_nonneg (show 0 ≤ p j by grind) h₁
    have e : E (j::rs) p g=p j*g j+E rs p g := by simp [E]
    rw [e] at le
    intro k hk
    rcases List.mem_cons.mp hk with rfl | tail
    · apply cancel (wt k (by simp)); grind
    · exact ih w n (by grind) k tail

/-- Exact dual square. The rate is fixed by the row, prior to averaging. -/
theorem dual_square (a : Certificate d c f) (hi : i ∈ d.M) :
    0 < pay d c i ∧ pay d c i*(pay d c i-2*f i+rate d c f i*d.P i) =
      (pay d c i-f i)*(pay d c i-f i) := by
  obtain ⟨pg,pp⟩ := a.count.positive i hi
  have pc := a.scale
  have pd := OrderedRing.mul_pos pc pg
  have eq : rate d c f i*(c*d.Δ i)=f i*f i := Field.div_mul_cancel (by grind)
  have p : d.Δ i/d.P i*d.P i=d.Δ i := Field.div_mul_cancel (by grind)
  have := congrArg (fun y => c*rate d c f i*y) p
  refine ⟨OrderedRing.mul_pos pc (divpos pg pp),?_⟩
  unfold pay
  grind

/-- Integrating one ordered row exactly accounts for the potential
and the sign of the correction, even for negative multiplier sᵢ. -/
theorem dual_row (a : Certificate d c f) (hi : i ∈ d.M) :
    defect d c i = E d.M d.m (residual d c f i) +
      (pay d c i-2*f i+rate d c f i*d.P i) + d.α i*(E d.M d.m d.s-d.B) := by
  have rep : residual d c f i = (fun t =>
      (2*f i-d.s i+d.α i*d.B-d.U i)+(-d.α i)*d.s t+
      1*(0+(-rate d c f i)*d.ker i t+1*d.U t)) := by
    funext t
    unfold residual
    grind
  unfold defect
  rw [rep,affine,affine,a.norm,a.prices i hi]
  grind

theorem dual_bounds (a : Certificate d c f) (bad : d.B ≤ E d.M d.m d.s)
    (hi : i ∈ d.M) :
    0 ≤ E d.M d.m (residual d c f i) ∧
    E d.M d.m (residual d c f i) ≤ defect d c i ∧
    pay d c i-2*f i+rate d c f i*d.P i ≤ defect d c i := by
  have h : 0 ≤ E d.M d.m (residual d c f i) := nonneg (p:=d.m)
    (fun j hj => by have := a.positive j hj; grind) (a.pair i hi)
  have := OrderedRing.mul_nonneg (a.correction i hi) (show 0 ≤ E d.M d.m d.s-d.B by grind)
  obtain ⟨pp,eq⟩ := dual_square a hi
  have := sq (pay d c i-f i)
  have nn : 0 ≤ pay d c i-2*f i+rate d c f i*d.P i := le_cancel pp (by grind)
  have := dual_row a hi
  grind

theorem dual_total (a : Certificate d c f) :
    E d.M d.m (defect d c) = c*d.count-E d.M d.m d.s ∧ c*d.count ≤ d.B := by
  have rep : defect d c = (fun i => E d.M d.m d.U+c*(d.Δ i/d.P i)+
      1*(0+(-1)*d.s i+(-1)*d.U i)) := by
    funext j
    unfold defect pay
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_left a.count.bound (show 0 ≤ c by
    have := a.scale; grind)
  have := a.total
  refine ⟨?_,by grind⟩
  rw [rep,affine,affine,a.norm]
  unfold Model.count
  grind

/-- Average comparison without a lower bound on s. -/
theorem dual_upper (a : Certificate d c f) : E d.M d.m d.s ≤ d.B := by
  apply Classical.byContradiction
  intro hn
  have h : 0 ≤ E d.M d.m (defect d c) := by
    apply nonneg (fun j hj => by have := a.positive j hj; grind)
    intro j hj
    have := dual_bounds a (by grind) hj
    grind
  have := dual_total a
  grind

/-- Equality forces full use of the column budget, equality at every
tangent point, and equality of every ordered-pair residual. -/
theorem dual_equality (a : Certificate d c f) (bad : d.B ≤ E d.M d.m d.s) :
    E d.M d.m d.s = d.B ∧ d.count=d.k+d.j ∧
    ∀ i ∈ d.M, pay d c i=f i ∧ ∀ t ∈ d.M, residual d c f i t=0 := by
  have tot := dual_total a
  have u := dual_upper a
  have nn : ∀ j ∈ d.M, 0 ≤ defect d c j := by
    intro j hj
    have := dual_bounds a bad hj
    grind
  have h := nonneg (p:=d.m) (fun j hj => by have := a.positive j hj; grind) nn
  have all := zero a.positive nn (by grind)
  have := a.total
  refine ⟨by grind,cancel a.scale (by grind),?_⟩
  intro j hj
  have := all j hj
  have hb := dual_bounds a bad hj
  refine ⟨?_,zero a.positive (a.pair j hj) (by grind)⟩
  obtain ⟨pp,eq⟩ := dual_square a hj
  have := OrderedRing.mul_le_mul_of_nonneg_left hb.2.2 (show 0 ≤ pay d c j by grind)
  by_cases lt : pay d c j < f j
  · have := OrderedRing.mul_pos (show 0 < f j-pay d c j by grind)
      (show 0 < f j-pay d c j by grind)
    grind
  · apply Classical.byContradiction
    intro ne
    have := OrderedRing.mul_pos (show 0 < pay d c j-f j by grind)
      (show 0 < pay d c j-f j by grind)
    grind

/-- A strict diagonal test away from a prescribed set suffices to
localize the whole support. The analytic test is an input. -/
theorem dual_localize (a : Certificate d c f) (bad : d.B ≤ E d.M d.m d.s)
    {center : R → Prop}
    (away : ∀ j ∈ d.M, ¬center j → 0 < residual d c f j j) :
    ∀ j ∈ d.M, center j := by
  intro j hj
  apply Classical.byContradiction
  intro out
  have := away j hj out
  have := ((dual_equality a bad).2.2 j hj).2 j hj
  grind

#print axioms dual_square
#print axioms dual_row
#print axioms dual_bounds
#print axioms dual_total
#print axioms dual_upper
#print axioms dual_equality
#print axioms dual_localize
end High
end UniformShift
