import Shift
open Lean.Grind
namespace UniformShift
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}
variable {d : Model R K}

structure Directed (d : Model R K) : Prop where
  scale : 0 < d.L
  drift : ∀ i ∈ d.M, 0 ≤ d.G i
  pair : ∀ i ∈ d.M, ∀ t ∈ d.M,
    0 < d.L*(1-d.F i t)+d.G t*d.y i+d.U t-d.U i

/-- Average the directed inequality in the second coordinate. -/
theorem first_average (a : Law d) (pv : 0 < d.v) (b : Directed d) {i : R} (hi : i ∈ d.M) :
    d.L*E d.M d.π (d.F i)+d.U i < d.L+E d.M d.π d.U+E d.M d.π d.G*d.y i := by
  obtain ⟨wt,norm⟩ := tilted a pv
  have cmp : E d.M d.π (fun t => d.U i+d.L*d.F i t) <
      E d.M d.π (fun t => d.L+1*d.U t+d.y i*d.G t) := by
    apply mean_lt wt norm
    intro t ht
    have := b.pair i hi t ht
    grind
  rw [one,affine,norm] at cmp
  grind

/-- Average in the first coordinate as well. The unrestricted potential
U cancels exactly, leaving a nonpositive product of the two means. -/
theorem pair_lt (a : Law d) (bad : d.B ≤ d.avg) (b : Directed d) : d.pair < 1 := by
  have pv := (bad_mean a bad).1
  obtain ⟨wt,norm⟩ := tilted a pv
  have cmp : E d.M d.π (fun i => 0+d.L*E d.M d.π (d.F i)+1*d.U i) <
      E d.M d.π (fun i => (d.L+E d.M d.π d.U)+E d.M d.π d.G*d.y i) := by
    apply mean_lt wt norm
    intro i hi
    have := first_average a pv b hi
    grind
  rw [affine,one,norm] at cmp
  have := OrderedRing.mul_le_mul_of_nonneg_left (correction a bad).2 (nonneg wt b.drift)
  have := b.scale
  unfold Model.pair
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ d.L by grind)
    (show 0 ≤ E d.M d.π (fun i => E d.M d.π (d.F i))-1 by grind)
  grind

#print axioms first_average
#print axioms pair_lt
end UniformShift
