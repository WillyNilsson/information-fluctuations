import Sums
open Lean.Grind
namespace Saturation
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {J A : Type}

/-- Ordinary chord inequality on [0,1] with the denominator cleared. -/
def Convex01 (g : K → K) :=
  ∀ l x r, 0 ≤ l → l ≤ x → x ≤ r → r ≤ 1 →
    (r-l)*g x ≤ (r-x)*g l + (x-l)*g r

theorem interpolate {g : K → K} {l x r μ C T : K} (hg : Convex01 g)
    (hl : 0 ≤ l) (hx : l < x) (hxr : x ≤ r) (hr : r ≤ 1)
    (left : g l+μ*(1-l)+C ≤ T) (right : g r+μ*(1-r)+C ≤ T) :
    g x+μ*(1-x)+C ≤ T := by
  have a := hg l x r hl (by grind) hxr hr
  have b := OrderedRing.mul_le_mul_of_nonneg_left left (show 0 ≤ r-x by grind)
  have c := OrderedRing.mul_le_mul_of_nonneg_left right (show 0 ≤ x-l by grind)
  apply cancel_positive (show 0 < r-l by grind)
  grind

/-- A scan of successive right endpoints must reach one with no missing cell. -/
def grid (ok : K → K → Prop) : K → List K → Prop
  | l, [] => l = 1
  | l, r::rs => 0 ≤ l ∧ l < r ∧ r ≤ 1 ∧ ok l r ∧ grid ok r rs

theorem covered {ok : K → K → Prop} {l u : K} {rs : List K}
    (pass : grid ok l rs) (pos : l < u) (one : u ≤ 1) :
    ∃ a b, 0 ≤ a ∧ a < u ∧ u ≤ b ∧ b ≤ 1 ∧ ok a b := by
  induction rs generalizing l with
  | nil => simp only [grid] at pass; grind
  | cons r rs ih =>
    obtain ⟨hl,_,hr,cell,tail⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from pass)
    rcases (Std.le_total : u ≤ r ∨ r ≤ u) with h | h
    · exact ⟨l,r,hl,pos,h,hr,cell⟩
    · by_cases eq : u = r
      · exact ⟨l,r,hl,pos,by grind,hr,cell⟩
      · exact ih tail (by grind)

/-- The entries of g are the actual high-branch gains as functions of cost.
Upper holds the finite table bounds. D holds the low-branch tilt bounds. -/
structure Table (J A K : Type) where
  cols : List J
  g : J → K → K
  upper : J → K → K
  mu : A → K
  D : A → J → K
  cuts : List K
  T : K

namespace Table
variable (s : Table J A K)
def others (j : J) (t : A) := total s.cols (s.D t) - s.D t j

def cell (j : J) (l r : K) :=
  s.g j l ≤ s.upper j l ∧ s.g j r ≤ s.upper j r ∧
  ∃ t, s.upper j l+s.mu t*(1-l)+s.others j t ≤ s.T ∧
       s.upper j r+s.mu t*(1-r)+s.others j t ≤ s.T

structure Valid : Prop where
  zero : ∀ j ∈ s.cols, s.g j 0 = 0
  convex : ∀ j ∈ s.cols, Convex01 (s.g j)
  trivial : ∀ t, ∀ j ∈ s.cols, 0 ≤ s.D t j
  all_low : ∃ t, s.mu t+total s.cols (s.D t) ≤ s.T
  high : ∀ j ∈ s.cols, grid (s.cell j) 0 s.cuts

theorem at_cost {s : Table J A K} (ok : s.Valid) {j : J} (hj : j ∈ s.cols)
    {u : K} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ t, s.g j u+s.mu t*(1-u)+s.others j t ≤ s.T := by
  obtain ⟨l,r,hl,hl',hr',hr,gl,gr,t,left,right⟩ := covered (ok.high j hj) hu hu'
  exact ⟨t,interpolate (ok.convex j hj) hl hl' hr' hr (by grind) (by grind)⟩

end Table
#print axioms interpolate
#print axioms covered
#print axioms Table.at_cost
end Saturation
