import Count
open Lean.Grind
namespace PairwiseCount
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

def G (c : K) (Δ f : I → K) (i : I) := (f i*f i)/(c*Δ i)
def loss (c : K) (Δ P f : I → K) (i : I) :=
  U c Δ P i - 2*f i + G c Δ f i * P i

def C (b c : K) (Δ s f a : I → K) (W : I → I → K) (i j : I) :=
  2*f i-s i-G c Δ f i * W i j-a i*(s j-b)

def sym (T : I → I → K) (i j : I) := T i j+T j i
def pair (rows : List I) (p : I → K) (T : I → I → K) :=
  E rows p (fun i => E rows p (T i))

variable {b c : K} {rows : List I} {p Δ P s f a : I → K} {W : I → I → K}

private theorem divpos {x y : K} (px : 0 < x) (py : 0 < y) : 0 < x/y := by
  apply Classical.byContradiction
  intro hn
  have h : x/y*y=x := Field.div_mul_cancel (by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ -(x/y) by grind) (show 0 ≤ y by grind)
  grind

/-- Exact error of the tangent bound, without a division by U. -/
theorem square (pc : 0 < c) (i : I) (pd : 0 < Δ i) (pp : 0 < P i) :
    U c Δ P i * loss c Δ P f i = (U c Δ P i-f i)*(U c Δ P i-f i) := by
  have h₁ : U c Δ P i*P i = c*Δ i := Field.div_mul_cancel (by grind)
  have h₂ : G c Δ f i*(c*Δ i) = f i*f i :=
    Field.div_mul_cancel (by have := OrderedRing.mul_pos pc pd; grind)
  have h₃ := congrArg (fun t => G c Δ f i*t) h₁
  unfold loss
  grind

theorem tangent (pc : 0 < c) (i : I) (pd : 0 < Δ i) (pp : 0 < P i) :
    0 ≤ loss c Δ P f i ∧ (loss c Δ P f i = 0 ↔ f i = U c Δ P i) := by
  have hu : 0 < U c Δ P i := divpos (OrderedRing.mul_pos pc pd) pp
  have h := square (f:=f) pc i pd pp
  have sq : 0 ≤ (U c Δ P i-f i)*(U c Δ P i-f i) := by
    by_cases large : f i ≤ U c Δ P i
    · exact OrderedRing.mul_nonneg (by grind) (by grind)
    · have := OrderedRing.mul_nonneg (show 0 ≤ f i-U c Δ P i by grind)
        (show 0 ≤ f i-U c Δ P i by grind)
      grind
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos hu (show 0 < -loss c Δ P f i by grind)
    grind
  · intro hz
    rw [hz] at h
    apply Classical.byContradiction
    intro hn
    by_cases large : f i < U c Δ P i
    · have := OrderedRing.mul_pos (show 0 < U c Δ P i-f i by grind)
        (show 0 < U c Δ P i-f i by grind)
      grind
    · have := OrderedRing.mul_pos (show 0 < f i-U c Δ P i by grind)
        (show 0 < f i-U c Δ P i by grind)
      grind
  · intro he
    rw [he] at h
    apply cancel hu
    grind

theorem sym_mean (rows : List I) (p : I → K) (T : I → I → K) :
    pair rows p (sym T) = 2*pair rows p T := by
  have moved := swap rows rows p T
  have twice := add rows p (fun i => E rows p (T i)) (fun i => E rows p (fun j => T j i))
  have inn : (fun i => E rows p (sym T i)) =
      (fun i => E rows p (T i)+E rows p (fun j => T j i)) := by
    funext i
    exact add rows p (T i) (fun j => T j i)
  unfold pair
  rw [inn,twice]
  grind

theorem pair_zero (wt : ∀ i ∈ rows, 0 < p i)
    (nn : ∀ i ∈ rows, ∀ j ∈ rows, 0 ≤ W i j) :
    0 ≤ pair rows p W ∧ (pair rows p W = 0 ↔ ∀ i ∈ rows, ∀ j ∈ rows, W i j = 0) := by
  have inner (i) (hi : i ∈ rows) := nonnegative wt (nn i hi)
  have outer := nonnegative (f:=fun i => E rows p (W i)) wt
    (fun i hi => (inner i hi).1)
  exact ⟨outer.1,fun h i hi => (inner i hi).2.mp (outer.2.mp h i hi),
    fun h => outer.2.mpr (fun i hi => (inner i hi).2.mpr (h i hi))⟩

private theorem inner_sum (rows : List I) (p Δ s f a : I → K) (W : I → I → K)
    (b c : K) (i : I) :
    E rows p (C b c Δ s f a W i) = (2*f i-s i+a i*b)*E rows p (fun _ => 1)
      - G c Δ f i*E rows p (W i)-a i*E rows p s := by
  induction rows with
  | nil => simp [E]; grind
  | cons j rows ih =>
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    unfold C at ih ⊢
    grind

private theorem outer_sum (rows : List I) (p Δ P s f a : I → K) (c x : K) :
    E rows p (fun i => 2*f i-s i-G c Δ f i * P i-a i*x)+E rows p (loss c Δ P f)
      = E rows p (U c Δ P)-E rows p s-E rows p a*x := by
  induction rows with
  | nil => simp [E]; grind
  | cons i rows ih =>
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    unfold loss at ih ⊢
    grind

/-- Decomposition of the target shortfall into pair and tangent errors. -/
theorem identity (mass : E rows p (fun _ => 1) = 1)
    (price : ∀ i ∈ rows, E rows p (W i) = P i) (total : E rows p (U c Δ P) = b)
    (s f a : I → K) :
    2*(1+E rows p a)*(b-E rows p s) =
      pair rows p (sym (C b c Δ s f a W)) + 2*E rows p (loss c Δ P f) := by
  have inner := agree rows p
    (fun i => E rows p (C b c Δ s f a W i))
    (fun i => 2*f i-s i-G c Δ f i * P i-a i*(E rows p s-b)) (by
      intro i hi
      rw [inner_sum,mass,price i hi]
      grind)
  have outer := outer_sum rows p Δ P s f a c (E rows p s-b)
  rw [total] at outer
  rw [sym_mean]
  unfold pair
  rw [inner]
  grind

#print axioms square
#print axioms tangent
#print axioms sym_mean
#print axioms pair_zero
#print axioms identity

/-- Pairwise reduction with a complete equality test. No sign hypothesis on
individual aᵢ or fᵢ is needed. The average of a may be negative. -/
theorem bound (wt : ∀ i ∈ rows, 0 < p i) (mass : E rows p (fun _ => 1) = 1)
    (pc : 0 < c) (dpos : ∀ i ∈ rows, 0 < Δ i) (ppos : ∀ i ∈ rows, 0 < P i)
    (price : ∀ i ∈ rows, E rows p (W i) = P i) (total : E rows p (U c Δ P) = b)
    (adjust : -1 < E rows p a)
    (test : ∀ i ∈ rows, ∀ j ∈ rows, 0 ≤ sym (C b c Δ s f a W) i j) :
    E rows p s ≤ b ∧
    (E rows p s = b ↔ (∀ i ∈ rows, f i = U c Δ P i) ∧
      ∀ i ∈ rows, ∀ j ∈ rows, sym (C b c Δ s f a W) i j = 0) := by
  have loss_test (i) (hi : i ∈ rows) := tangent (f:=f) pc i (dpos i hi) (ppos i hi)
  obtain ⟨hl,el⟩ := nonnegative (f:=loss c Δ P f) wt (fun i hi => (loss_test i hi).1)
  obtain ⟨hp,ep⟩ := pair_zero wt test
  have he := identity mass price total s f a
  have pos : 0 < 2*(1+E rows p a) := by grind
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos pos (show 0 < E rows p s-b by grind)
    grind
  · intro eq
    rw [eq] at he
    have h₁ := el.mp (by grind)
    exact ⟨fun i hi => (loss_test i hi).2.mp (h₁ i hi),ep.mp (by grind)⟩
  · intro eq
    have h₁ := el.mpr (fun i hi => (loss_test i hi).2.mpr (eq.1 i hi))
    have h₂ := ep.mpr eq.2
    rw [h₁,h₂] at he
    apply cancel pos
    grind

/-- Direct form starting with the individual column identities. The count k
is the field sum of one for each column. The target b fixes c = b / k. -/
theorem from_columns {groups : List (List I)}
    (cover : groups.flatten = rows) (law : Partition groups p Δ P)
    (wt : ∀ i ∈ rows, 0 < p i) (mass : E rows p (fun _ => 1) = 1)
    (dpos : ∀ i ∈ rows, 0 < Δ i)
    (price : ∀ i ∈ rows, E rows p (W i) = P i)
    (pb : 0 < b) (pk : 0 < (columns groups : K)) (ratio : c = b/columns groups)
    (adjust : -1 < E rows p a)
    (test : ∀ i ∈ rows, ∀ j ∈ rows, 0 ≤ sym (C b c Δ s f a W) i j) :
    E rows p s ≤ b ∧
    (E rows p s = b ↔ (∀ i ∈ rows, f i = U c Δ P i) ∧
      ∀ i ∈ rows, ∀ j ∈ rows, sym (C b c Δ s f a W) i j = 0) := by
  have pc : 0 < c := by rw [ratio]; exact divpos pb pk
  have h : c*columns groups = b := by rw [ratio]; exact Field.div_mul_cancel (by grind)
  have he := budget law h
  rw [cover] at he
  have ppos : ∀ i ∈ rows, 0 < P i := by
    intro i hi
    rw [← cover] at hi
    obtain ⟨g,hg,hi'⟩ := List.mem_flatten.mp hi
    obtain ⟨t,pt,_,same⟩ := law g hg
    rw [same i hi']
    exact pt
  exact bound wt mass pc dpos ppos price he adjust test

#print axioms bound
#print axioms from_columns

/-- The error term as a sum of squares divided by positive row values. -/
theorem identity_squares (mass : E rows p (fun _ => 1) = 1)
    (pc : 0 < c) (dpos : ∀ i ∈ rows, 0 < Δ i) (ppos : ∀ i ∈ rows, 0 < P i)
    (price : ∀ i ∈ rows, E rows p (W i) = P i) (total : E rows p (U c Δ P) = b)
    (s f a : I → K) :
    2*(1+E rows p a)*(b-E rows p s) =
      pair rows p (sym (C b c Δ s f a W)) + 2*E rows p (fun i =>
        (U c Δ P i-f i)*(U c Δ P i-f i)/U c Δ P i) := by
  rw [identity mass price total s f a]
  have h := agree rows p (loss c Δ P f) (fun i =>
      (U c Δ P i-f i)*(U c Δ P i-f i)/U c Δ P i) (by
    intro i hi
    have hu : 0 < U c Δ P i := divpos (OrderedRing.mul_pos pc (dpos i hi)) (ppos i hi)
    have hh := square (f:=f) pc i (dpos i hi) (ppos i hi)
    apply cancel hu
    rw [Field.div_mul_cancel (show U c Δ P i ≠ 0 by grind)]
    grind)
  rw [h]

#print axioms identity_squares
end PairwiseCount
