import Increase
open Lean.Grind
namespace Dimension
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {E log : K → K} {t V W : K}

/-- The intended functions are the real exponential and natural logarithm.
The logarithm can be assigned any value at zero. -/
structure Elementary (E log : K → K) : Prop where
  roots : ∀ u : K, 0 ≤ u → ∃ b : K, b*b = u
  zero : E 0 = 1
  add : ∀ x y, E (x+y) = E x * E y
  inverse : ∀ x, log (E x) = x
  tangent : ∀ x, 0 ≤ x → 1+x ≤ E x

def entropy (log : K → K) (r : K) := r * log r - r + 1
def factor (t : K) := t*(1+t)

/-- The normalized excess, using r exp(t log r) for the power.
This product vanishes at r = 0 without assumptions on log 0. -/
def excess (E log : K → K) (t r : K) :=
  (2*(r*E (t*log r) - (1+t)*r + t - factor t*entropy log r))/(factor t*t)

theorem quadratic_growth (s : Elementary E log) {x : K} (hx : 0 ≤ x) :
    x*x ≤ E x := by
  let y := x/4
  have he : y*4 = x := Field.div_mul_cancel (by grind)
  have hy : 0 ≤ y := by grind
  have h₁ := s.tangent y hy
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ E y-(1+y) by grind)
    (show 0 ≤ E y+(1+y) by grind)
  have h₃ := OrderedRing.sq_nonneg (a:=1-y)
  have h₄ := s.add y y
  have hs : x ≤ E (y+y) := by grind
  have h₅ := OrderedRing.mul_nonneg (show 0 ≤ E (y+y)-x by grind)
    (show 0 ≤ E (y+y)+x by grind)
  have h₆ := s.add (y+y) (y+y)
  rw [show y+y+(y+y) = x by grind] at h₆
  grind

theorem renyi_inputs (s : Elementary E log) (ht : 0 < t) :
    Inputs (entropy log) (excess E log t) E t (factor t) := by
  have hk : 0 < factor t := OrderedRing.mul_pos ht (by grind)
  have hkt := OrderedRing.mul_pos hk ht
  have id (r : K) : factor t*t*excess E log t r =
      2*(r*E (t*log r) - (1+t)*r + t - factor t*entropy log r) := by
    have hc : excess E log t r*(factor t*t) =
      2*(r*E (t*log r) - (1+t)*r + t - factor t*entropy log r) :=
        Field.div_mul_cancel (by grind)
    grind
  have l1 : log 1 = 0 := by have hh := s.inverse 0; rw [s.zero] at hh; exact hh
  have h₀ : entropy log 0 = 1 := by unfold entropy; grind
  have h₁ : entropy log 1 = 0 := by unfold entropy; grind
  refine ⟨ht,rfl,s.roots,h₀,h₁,?_,?_,?_,?_,?_⟩
  · have zz := id 0
    rw [h₀] at zz
    have high := OrderedRing.mul_pos (OrderedRing.mul_pos ht ht) ht
    apply Classical.byContradiction
    intro hn
    have neg := OrderedRing.mul_pos hkt (show 0 < -2-excess E log t 0 by grind)
    unfold factor at neg zz
    grind
  · have oo := id 1
    rw [l1,Semiring.mul_zero,s.zero,h₁] at oo
    have hz : factor t*t*excess E log t 1 = 0 := by grind
    rcases (Std.le_total : 0 ≤ excess E log t 1 ∨ excess E log t 1 ≤ 0) with h | h
    · apply Classical.byContradiction
      intro hn
      have := OrderedRing.mul_pos hkt (show 0 < excess E log t 1 by grind)
      grind
    · apply Classical.byContradiction
      intro hn
      have := OrderedRing.mul_pos hkt (show 0 < -excess E log t 1 by grind)
      grind
  · intro x hx
    have := quadratic_growth s hx
    have := s.tangent x hx
    grind
  · intro x _
    unfold entropy
    rw [s.inverse]
  · intro x _
    rw [id,s.inverse]

theorem renyi_slope_strict {d : Nat} (s : Elementary E log) (ht : 0 < t)
    (old : Approaches (Exact (entropy log) d) (excess E log t) V)
    (next : Upper (Exact (entropy log) (d+1)) (excess E log t) W) :
    slope t (factor t) V < slope t (factor t) W :=
  slope_strict (renyi_inputs s ht) old next

theorem renyi_relaxed_strict {k : Nat} (s : Elementary E log) (ht : 0 < t)
    (old : Approaches (Relaxed (entropy log) k) (excess E log t) V)
    (next : Upper (Relaxed (entropy log) (k+1)) (excess E log t) W) :
    V < W :=
  relaxed_strict (renyi_inputs s ht) old next

#print axioms quadratic_growth
#print axioms renyi_inputs
#print axioms renyi_slope_strict
#print axioms renyi_relaxed_strict
end Dimension
