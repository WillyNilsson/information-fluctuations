import Weights
import Scalar
open Lean.Grind PairwiseCount SlackCount
namespace Endpoint
attribute [local instance] Lean.Grind.Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}

/-- Auxiliary finite sums, taken over row occurrences in the supplied lists. -/
def total (rs : List R) (f : R → K) := (rs.map f).sum

theorem sq (x : K) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact OrderedRing.mul_nonneg hx hx
  · have := OrderedRing.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

theorem le_cancel {x a b : K} (hx : 0 < x) (h : a*x ≤ b*x) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (show 0 < a-b by grind) hx
  grind

theorem mean_le {rs : List R} {p f g : R → K}
    (wt : ∀ i ∈ rs, 0 < p i) (le : ∀ i ∈ rs, f i ≤ g i) :
    E rs p f ≤ E rs p g := by
  induction rs with
  | nil => simp [E]
  | cons i rs ih =>
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (le i (by simp))
      (show 0 ≤ p i by have := wt i (by simp); grind)
    have h₂ := ih (fun j hj => wt j (by simp [hj])) (fun j hj => le j (by simp [hj]))
    simp only [E,List.map_cons,List.sum_cons] at h₂ ⊢
    grind

theorem constant {rs : List R} {p : R → K}
    (mass : E rs p (fun _ => 1) = 1) (c : K) : E rs p (fun _ => c) = c := by
  have h := SlackCount.scale rs p (fun _ => 1) c
  rw [mass] at h
  simp only [Semiring.one_mul] at h
  exact h

theorem affine {rs : List R} {p : R → K} (mass : E rs p (fun _ => 1) = 1)
    (a b : K) (f : R → K) : E rs p (fun i => a+b*f i) = a+b*E rs p f := by
  have h := SlackCount.linear rs p (fun _ => 1) f a b
  rw [mass] at h
  simp only [Semiring.mul_one] at h
  exact h

/-- Finite Jensen for a square by expanding around the mean. -/
theorem jensen {rs : List R} {p : R → K} (wt : ∀ i ∈ rs, 0 < p i)
    (mass : E rs p (fun _ => 1) = 1) (f : R → K) :
    E rs p f * E rs p f ≤ E rs p (fun i => f i*f i) := by
  let m := E rs p f
  have h : E rs p (fun i => -(m*m)+(2*m)*f i) ≤ E rs p (fun i => f i*f i) := by
    apply mean_le wt
    intro i _
    have := sq (f i-m)
    grind
  rw [affine mass] at h
  unfold m at h
  grind

/-- Integrate a directed pair upper bound over two independent draws. -/
theorem pair_average {rs : List R} {p : R → K} (wt : ∀ i ∈ rs, 0 < p i)
    (mass : E rs p (fun _ => 1) = 1)
    (g y ell l r : R → K) (α : K) (F : R → R → K)
    (test : ∀ i ∈ rs, ∀ j ∈ rs, F i j+F j i ≤
      2+g i*y j+g j*y i-ell i-ell j-α*(l i*r j+l j*r i)) :
    pair rs p F ≤ 1 + E rs p g * E rs p y - E rs p ell - α*E rs p l*E rs p r := by
  let M := fun i j => 1+g i*y j-ell i-α*l i*r j
  have cmp : pair rs p (sym F) ≤ pair rs p (sym M) := by
    apply mean_le wt
    intro i hi
    apply mean_le wt
    intro j hj
    have := test i hi j hj
    unfold sym M
    grind
  have inner (i : R) : E rs p (M i) =
      1+g i*E rs p y-ell i-α*l i*E rs p r := by
    have e : M i = (fun j => (1-ell i)+1*(g i*y j+(-α*l i)*r j)) := by
      funext j; unfold M; grind
    rw [e,affine mass,SlackCount.linear]
    grind
  have outer : pair rs p M = 1+E rs p g*E rs p y-E rs p ell-α*E rs p l*E rs p r := by
    have eq : (fun i => E rs p (M i)) =
        (fun i => 1+1*(E rs p y*g i+1*((-1)*ell i+(-α*E rs p r)*l i))) := by
      funext i; rw [inner]; grind
    unfold pair
    rw [eq,affine mass,SlackCount.linear,SlackCount.linear]
    grind
  rw [sym_mean,sym_mean,outer] at cmp
  grind

#print axioms jensen
#print axioms pair_average

end Endpoint
