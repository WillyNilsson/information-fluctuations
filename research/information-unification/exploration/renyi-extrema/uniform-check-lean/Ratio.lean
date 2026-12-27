import Erased
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I R : Type}
variable {rs : List R} {cs : List I} {p : R → K} {q : I → K}
  {W : R → I → K} {φ : K → K} {C c : K}

theorem smaller (cp : 0 < c) (lt : c < C) : c/C < 1 := by
  apply Classical.byContradiction
  intro hn
  have pos : 0 < C := by grind
  have := OrderedRing.mul_nonneg (show 0 ≤ c/C-1 by grind) (Std.le_of_lt pos)
  have e : c/C*C = c := Field.div_mul_cancel (by grind)
  grind

theorem interpolate {U V base : K} (pos : 0 < C)
    (le : (1-c/C)*base + (c/C)*U ≤ V) : (U-base)*c ≤ (V-base)*C := by
  have := OrderedRing.mul_nonneg
    (show 0 ≤ V-((1-c/C)*base+(c/C)*U) by grind) (Std.le_of_lt pos)
  have e : c/C*C = c := Field.div_mul_cancel (by grind)
  have eu : c/C*C*U = c*U := congrArg (fun y => y*U) e
  have eb : c/C*C*base = c*base := congrArg (fun y => y*base) e
  grind

/-- At every smaller positive capacity there exists a channel with the
same active prior and at most twice as many outputs as active inputs,
whose excess utility per capacity is at least as large. -/
theorem smallerCapacity (strict : StrictCost φ) (ch : Channel rs cs p q W φ C)
    (nd : cs.Nodup) (pos : 0 < c) (lt : c < C) (f : K → K) :
    ∃ (ys : List (Option I)) (y : Option I → K) (V : R → Option I → K),
      ys.Sublist (addOne cs) ∧ ys.Nodup ∧ ys.length ≤ 2 * rs.length ∧
      Channel rs ys p y V φ c ∧
      (utility rs cs p q W f - f 1)*c ≤ (utility rs ys p y V f - f 1)*C := by
  let t := c/C
  have p0 := ch.cap
  have ht : 0 < t := divpos pos p0
  have top : t < 1 := smaller pos lt
  have unit : t*C = c := Field.div_mul_cancel (by grind)
  have chan := erasure ch strict.unit ht top
  rw [unit] at chan
  have score := erasedScore ch ht top f
  have ext := distinct nd
  obtain ⟨ys,y,sub,cap,data,le,_⟩ :=
    outputCompression strict chan ext f (show none ∈ addOne cs by simp [addOne])
  rw [score] at le
  exact ⟨ys,y,_,sub,ext.sublist sub,cap,data,interpolate p0 le⟩

theorem secondAtSmallerCapacity (strict : StrictCost φ)
    (ch : Channel rs cs p q W φ C)
    (nd : cs.Nodup) (pos : 0 < c) (lt : c < C) :
    ∃ (ys : List (Option I)) (y : Option I → K) (V : R → Option I → K),
      ys.Nodup ∧ ys.length ≤ 2 * rs.length ∧ Channel rs ys p y V φ c ∧
      (second rs cs p q W - 1)*c ≤ (second rs ys p y V - 1)*C := by
  obtain ⟨ys,y,V,_,n,cap,data,le⟩ := smallerCapacity strict ch nd pos lt (fun x => x*x)
  simp only [Semiring.one_mul] at le
  exact ⟨ys,y,V,n,cap,data,le⟩

#print axioms smaller
#print axioms interpolate
#print axioms smallerCapacity
#print axioms secondAtSmallerCapacity

end SparseLaw
