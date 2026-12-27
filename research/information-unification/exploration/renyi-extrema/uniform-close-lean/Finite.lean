import Std
open Lean.Grind
namespace UniformShift
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}

/-- Finite weighted sum over a list of row occurrences. -/
def E (rows : List R) (p f : R → K) : K := (rows.map (fun i => p i*f i)).sum

def mass (rows : List R) (p : R → K) := E rows p (fun _ => 1)

theorem sq (x : K) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact OrderedRing.mul_nonneg hx hx
  · have := OrderedRing.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

theorem le_cancel {x a b : K} (hx : 0 < x) (h : x*a ≤ x*b) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos hx (show 0 < a-b by grind)
  grind

theorem cancel {x a b : K} (hx : 0 < x) (h : x*a = x*b) : a = b := by
  have h₁ := le_cancel hx (show x*a ≤ x*b by grind)
  have h₂ := le_cancel hx (show x*b ≤ x*a by grind)
  grind

theorem divpos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a/b := by
  have e : a/b*b = a := Field.div_mul_cancel (by grind)
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ -(a/b) by grind) (show 0 ≤ b by grind)
  grind

theorem affine (rs : List R) (p f g : R → K) (z a b : K) :
    E rs p (fun i => z+a*f i+b*g i) = z*mass rs p+a*E rs p f+b*E rs p g := by
  induction rs with
  | nil => simp [mass,E]; grind
  | cons i rs ih =>
    simp only [mass,E,List.map_cons,List.sum_cons] at ih ⊢
    grind

theorem one (rs : List R) (p f : R → K) (z a : K) :
    E rs p (fun i => z+a*f i) = z*mass rs p+a*E rs p f := by
  have h := affine rs p f f z a 0
  simp only [Semiring.zero_mul,Semiring.add_zero] at h
  exact h

theorem constant (rs : List R) (p : R → K) (z : K) :
    E rs p (fun _ => z) = z*mass rs p := by
  have h := one rs p p z 0
  simp only [Semiring.zero_mul,Semiring.add_zero] at h
  exact h

variable {rs : List R} {p f g : R → K}

theorem mean_le (wt : ∀ i ∈ rs, 0 ≤ p i) (le : ∀ i ∈ rs, f i ≤ g i) :
    E rs p f ≤ E rs p g := by
  induction rs with
  | nil => simp [E]
  | cons i rs ih =>
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (le i (by simp)) (wt i (by simp))
    have h₂ := ih (fun j hj => wt j (by simp [hj])) (fun j hj => le j (by simp [hj]))
    simp only [E,List.map_cons,List.sum_cons] at h₂ ⊢
    grind

theorem nonneg (wt : ∀ i ∈ rs, 0 ≤ p i) (nn : ∀ i ∈ rs, 0 ≤ f i) :
    0 ≤ E rs p f := by
  have h := mean_le (f:=fun _ => 0) wt nn
  rw [constant] at h
  grind

/-- Zero weights are allowed. A strict comparison survives whenever
the weighted mass is one, even if some row occurrences have mass zero. -/
theorem mean_lt (wt : ∀ i ∈ rs, 0 ≤ p i) (norm : mass rs p = 1)
    (lt : ∀ i ∈ rs, f i < g i) : E rs p f < E rs p g := by
  have aux (xs : List R) (sub : ∀ i ∈ xs, i ∈ rs) :
      E xs p f < E xs p g ∨ (E xs p f = E xs p g ∧ mass xs p = 0) := by
    induction xs with
    | nil => simp [mass,E]
    | cons i xs ih =>
      have h := ih (fun j hj => sub j (by simp [hj]))
      have hi := sub i (by simp)
      have := wt i hi
      have := lt i hi
      simp only [mass,E,List.map_cons,List.sum_cons] at h ⊢
      by_cases pos : 0 < p i
      · have := OrderedRing.mul_pos pos (show 0 < g i-f i by grind)
        grind
      · have eq : p i = 0 := by grind
        rw [eq]
        grind
  have := aux rs (fun _ hi => hi)
  grind

#print axioms mean_le
#print axioms mean_lt
#print axioms affine
end UniformShift
