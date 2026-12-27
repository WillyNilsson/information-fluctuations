import Guard
open Lean.Grind
namespace UniformShift
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}
variable {d : Model R K}

/-- Local hypotheses for the least-price column when no high is removed.
Z stands for log H, z for the vector of deficits, deriv for P′, ratio for A.
The gain condition is the deletion estimate after using the high budget. -/
structure Least (d : Model R K) (W : R → K → K) (i : R)
    (H Z u price deriv ratio : K) (z : R → K) : Prop where
  mem : i ∈ d.M
  high : 37 ≤ H
  logarithm : 18 ≤ 5*Z
  low : 0 ≤ u ∧ u ≤ 1
  entry : price=2*(H-1)-d.s i*Z
  least : price ≤ d.s i-2
  ratio_eq : ratio=H+u-d.s i
  high_price : d.P i=deriv*ratio
  high_deriv : deriv=d.m i*(H-u)
  average : deriv=d.full z
  gain : 3*(H*(Z-1)+1) ≤ 5*d.L*d.m i*(H-1)*(H-1)
  retained : ∀ t ∈ d.M, W i (d.s t) ≤ price*z t
  removed : ∀ t ∈ d.T, W i (d.s t) ≤ price*z t+(d.h-d.s t)

variable {W : R → K → K} {i : R} {H Z u price deriv ratio : K} {z : R → K}

theorem ratio_gap (l : Least d W i H Z u price deriv ratio z) :
    682 < 100*(ratio-price) := by
  have hh := l.high
  have hz := l.logarithm
  have low := l.low
  have e := l.entry
  have r := l.ratio_eq
  have := l.least
  have pos : 0 ≤ Z-1 := by grind
  have := OrderedRing.mul_nonneg (show 0 ≤ d.s i*(Z+1)-2*H by grind) pos
  have := OrderedRing.mul_nonneg (show 0 ≤ H-37 by grind) (show 0 ≤ Z-3 by grind)
  have := OrderedRing.mul_nonneg low.1 (show 0 ≤ Z+1 by grind)
  have := congrArg (fun y => (Z+1)*y) e
  have := congrArg (fun y => (Z+1)*y) r
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ Z+1 by grind)
    (show 0 ≤ 682-100*(ratio-price) by grind)
  grind

theorem derivative_gap (a : Law d) (pl : 0 < d.L)
    (l : Least d W i H Z u price deriv ratio z) : 156 < 100*d.L*deriv := by
  have hh := l.high
  have hz := l.logarithm
  have low := l.low
  have p := (a.retained i l.mem).1
  have gain := l.gain
  have nm := OrderedRing.mul_nonneg (show 0 ≤ d.L by grind) p
  have cap := OrderedRing.mul_nonneg nm (show 0 ≤ 1-u by grind)
  have nx : 0 ≤ H-1 := by grind
  have := OrderedRing.mul_nonneg cap nx
  have := OrderedRing.mul_nonneg (show 0 ≤ H by grind) (show 0 ≤ 5*Z-18 by grind)
  have := congrArg (fun y => d.L*y*(H-1)) l.high_deriv
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ 156-100*d.L*deriv by grind) nx
  grind

/-- Average the two inequalities W≤λz on retained rows and
W≤λz+(h−s) on removed rows. -/
theorem deficit_gap (a : Law d) (w : Prices d W)
    (l : Least d W i H Z u price deriv ratio z) : deriv*(ratio-price) ≤ d.e := by
  have m : E d.M d.m (fun t => W i (d.s t)) ≤ E d.M d.m (fun t => 0+price*z t) := by
    apply mean_le (fun t ht => (a.retained t ht).1)
    intro t ht
    have := l.retained t ht
    grind
  have r : E d.T d.m (fun t => W i (d.s t)) ≤
      E d.T d.m (fun t => 0+price*z t+1*(d.h-d.s t)) := by
    apply mean_le (fun t ht => (a.removed t ht).1)
    intro t ht
    have := l.removed t ht
    grind
  rw [one] at m
  rw [affine] at r
  have full := w.full i l.mem
  have der := congrArg (fun y => price*y) l.average
  have := l.high_price
  unfold Model.full at full der
  unfold Model.e
  grind

/-- The deletion lower bound makes the unused tenth of the deficit
strictly larger than the cost of the extra column. -/
theorem extra_paid (a : Law d) (w : Prices d W) (pl : 0 < d.L) (small : d.L*d.c ≤ 1)
    (l : Least d W i H Z u price deriv ratio z) : 10*d.c < d.e := by
  have := derivative_gap a pl l
  have := ratio_gap l
  have := OrderedRing.mul_le_mul_of_nonneg_left (deficit_gap a w l)
    (show 0 ≤ d.L by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ d.L*deriv by grind)
    (show 0 ≤ 100*(ratio-price)-682 by grind)
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ d.L by grind) (show 0 ≤ 10*d.c-d.e by grind)
  grind

/-- A positive-mass row strictly below h supplies strict slack whenever
the retained count already fits k. -/
theorem deficit_pos (a : Law d) (low : ∃ t ∈ d.T, 0 < d.m t ∧ d.s t < d.h) : 0 < d.e := by
  obtain ⟨t,ht,pt,lt⟩ := low
  let f := fun j => d.h-d.s j
  have pos : 0 < d.m t*f t := OrderedRing.mul_pos pt (by unfold f; grind)
  have aux (rs : List R) (sub : ∀ i ∈ rs, i ∈ d.T) :
      0 ≤ E rs d.m f ∧ (t ∈ rs → 0 < E rs d.m f) := by
    induction rs with
    | nil => simp [E]
    | cons j rs ih =>
      have h := ih (fun i hi => sub i (by simp [hi]))
      have n := a.removed j (sub j (by simp))
      have nn := OrderedRing.mul_nonneg n.1 (show 0 ≤ f j by unfold f; grind)
      have e : E (j::rs) d.m f = d.m j*f j+E rs d.m f := by simp [E]
      rw [e]
      refine ⟨by grind,?_⟩
      intro hx
      rcases List.mem_cons.mp hx with rfl | tail
      · grind
      · have := h.2 tail
        grind
  exact (aux d.T (fun _ hi => hi)).2 ht

/-- Signed low exclusion from the piecewise tangent hypotheses.
When a high is discarded use j=0. When none is discarded use j=1 and
supply the least-price and gain hypotheses. -/
theorem signed_exclusion (a : Law d) (n : Count d) (w : Prices d W) {slack : R → K}
    (g : Guard d slack) (small : d.L*d.c ≤ 1)
    (low : ∃ t ∈ d.T, 0 < d.m t ∧ d.s t < d.h)
    (cases : d.j ≤ 0 ∨ (d.j = 1 ∧ ∃ i H Z u price deriv ratio z,
      Least d W i H Z u price deriv ratio z)) : d.avg < d.B := by
  apply guarded_low a n w g
  rcases cases with neg | ⟨one,j,hh,zz,v,p,q,r,f,l⟩
  · exact Or.inl ⟨neg,deficit_pos a low⟩
  · exact Or.inr ⟨one,extra_paid a w g.scale small l⟩

#print axioms ratio_gap
#print axioms derivative_gap
#print axioms deficit_gap
#print axioms extra_paid
#print axioms deficit_pos
#print axioms signed_exclusion
end UniformShift
