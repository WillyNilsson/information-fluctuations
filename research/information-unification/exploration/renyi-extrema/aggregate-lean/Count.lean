import Std
open Lean.Grind
namespace PairwiseCount
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

def E (rows : List I) (p f : I → K) := (rows.map (fun i => p i*f i)).sum

def columns (groups : List (List I)) : K := (groups.map (fun _ => (1:K))).sum

/-- Each column is a list of the rows high in it. The price P is
constant on one such list and equals the weighted total of its gaps. -/
def Partition (groups : List (List I)) (p Δ P : I → K) : Prop :=
  ∀ g ∈ groups, ∃ t : K, 0 < t ∧ E g p Δ = t ∧ ∀ i ∈ g, P i = t

private theorem join (xs ys : List I) (p f : I → K) :
    E (xs ++ ys) p f = E xs p f + E ys p f := by
  induction xs with
  | nil => simp [E]; grind
  | cons i xs ih =>
    simp only [E,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢
    grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem agree (rows : List I) (p f g : I → K) (eq : ∀ i ∈ rows, f i = g i) :
    E rows p f = E rows p g := by
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    have h₁ := eq i (by simp)
    have h₂ := ih (fun j hj => eq j (by simp [hj]))
    simp only [E,List.map_cons,List.sum_cons] at h₂ ⊢
    rw [h₁,h₂]

private theorem ratio (rows : List I) (p Δ : I → K) {t : K} (pos : 0 < t) :
    E rows p (fun i => Δ i/t)*t = E rows p Δ := by
  induction rows with
  | nil => simp [E]; grind
  | cons i rows ih =>
    have hh : Δ i/t*t = Δ i := Field.div_mul_cancel (by grind)
    have hw := congrArg (fun x => p i*x) hh
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    grind

theorem cancel {x a b : K} (hx : 0 < x) (h : a*x = b*x) : a = b := by
  have hh := congrArg (fun y => y*x⁻¹) h
  have inv := Field.mul_inv_cancel (show x ≠ 0 by grind)
  simp only [Semiring.mul_assoc,inv,Semiring.mul_one] at hh
  exact hh

/-- Each column contributes one unit, including a column with several highs. -/
theorem one_column (rows : List I) (p Δ P : I → K) {t : K} (pos : 0 < t)
    (total : E rows p Δ = t) (same : ∀ i ∈ rows, P i = t) :
    E rows p (fun i => Δ i/P i) = 1 := by
  rw [agree rows p _ (fun i => Δ i/t) (by intro i hi; rw [same i hi])]
  apply cancel pos
  rw [ratio rows p Δ pos, total]
  grind

/-- The count identity over the high rows grouped by their columns. -/
theorem count {groups : List (List I)} {p Δ P : I → K}
    (law : Partition groups p Δ P) :
    E groups.flatten p (fun i => Δ i/P i) = columns groups := by
  induction groups with
  | nil => simp [E,columns]
  | cons g groups ih =>
    obtain ⟨t,pt,tot,same⟩ := law g (by simp)
    have h₁ := one_column g p Δ P pt tot same
    have h₂ := ih (fun r hr => law r (by simp [hr]))
    rw [List.flatten_cons,join,h₁,h₂]
    simp only [columns,List.map_cons,List.sum_cons]

/-- The variable for the tangent inequality. -/
def U (c : K) (Δ P : I → K) (i : I) := c*Δ i/P i

private theorem scaled (rows : List I) (p Δ P : I → K) (c : K) :
    E rows p (U c Δ P) = c*E rows p (fun i => Δ i/P i) := by
  induction rows with
  | nil => simp [E]; grind
  | cons i rows ih =>
    have h : U c Δ P i = c*(Δ i/P i) := by
      unfold U
      rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
      grind
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    rw [h]
    grind

theorem budget {groups : List (List I)} {p Δ P : I → K} {b c : K}
    (law : Partition groups p Δ P) (target : c * columns groups = b) :
    E groups.flatten p (U c Δ P) = b := by
  rw [scaled,count law,target]

#print axioms one_column
#print axioms count
#print axioms budget


theorem add (rows : List I) (p f g : I → K) :
    E rows p (fun i => f i+g i) = E rows p f + E rows p g := by
  induction rows with
  | nil => simp [E]; grind
  | cons i rows ih =>
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    grind

private theorem affine (rows : List I) (p f g : I → K) (a : K) :
    E rows p (fun i => a*f i+g i) = a*E rows p f + E rows p g := by
  induction rows with
  | nil => simp [E]; grind
  | cons i rows ih =>
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    grind

theorem swap (xs ys : List I) (p : I → K) (F : I → I → K) :
    E xs p (fun i => E ys p (F i)) =
    E ys p (fun j => E xs p (fun i => F i j)) := by
  induction xs with
  | nil =>
    simp only [E,List.map_nil,List.sum_nil]
    induction ys with
    | nil => simp
    | cons j ys ih => simp only [List.map_cons,List.sum_cons]; grind
  | cons i xs ih =>
    have step := affine ys p (F i) (fun j => E xs p (fun k => F k j)) (p i)
    simp only [E,List.map_cons,List.sum_cons] at step ih ⊢
    grind

theorem nonnegative {rows : List I} {p f : I → K}
    (wt : ∀ i ∈ rows, 0 < p i) (nn : ∀ i ∈ rows, 0 ≤ f i) :
    0 ≤ E rows p f ∧ (E rows p f = 0 ↔ ∀ i ∈ rows, f i = 0) := by
  induction rows with
  | nil => simp [E]
  | cons i rows ih =>
    obtain ⟨le,iff⟩ := ih (fun j hj => wt j (by simp [hj])) (fun j hj => nn j (by simp [hj]))
    have h₁ := wt i (by simp)
    have h₂ := nn i (by simp)
    have h₃ := OrderedRing.mul_nonneg (show 0 ≤ p i by grind) h₂
    have eq : E (i::rows) p f = p i*f i + E rows p f := by simp [E]
    rw [eq]
    refine ⟨by grind,?_,?_⟩
    · intro hz j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · apply cancel h₁; grind
      · exact iff.mp (by grind) j hj
    · intro hz
      have := hz i (by simp)
      have := iff.mpr (fun j hj => hz j (by simp [hj]))
      grind

#print axioms swap
#print axioms nonnegative
end PairwiseCount
