import Std
open Lean.Grind
namespace Dimension
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- Index lists represent finite arrays. Each occurrence counts as a separate slot. -/
structure Profile (K : Type) where
  I : Type
  J : Type
  U : Type
  rows : List I
  cols : List J
  quad : List U
  p : I → K
  scale : J → K
  r : I → J → K
  u : I → U → K

variable {I : Type}

def total (xs : List I) (f : I → K) := (xs.map f).sum

theorem lin (xs : List I) (f g : I → K) (a b : K) :
    total xs (fun x => a * f x + b * g x) = a * total xs f + b * total xs g := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    grind

theorem smul (xs : List I) (f : I → K) (a : K) :
    total xs (fun x => a * f x) = a * total xs f := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    grind

theorem zeros (xs : List I) : total xs (fun _ => (0 : K)) = 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    grind

def front (xs : List I) : List (Option I) := none :: xs.map some

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem split (xs : List I) (f : Option I → K) :
    total (front xs) f = f none + total xs (fun i => f (some i)) := by
  simp [total,front,Function.comp_def]

theorem test_front {xs : List I} {P : Option I → Prop}
    (h₀ : P none) (h : ∀ i ∈ xs, P (some i)) : ∀ i ∈ front xs, P i := by
  intro i hi
  simp only [front,List.mem_cons,List.mem_map] at hi
  rcases hi with rfl | ⟨x,hx,rfl⟩
  · exact h₀
  · exact h x hx

namespace Profile
variable (M : Profile K)

def rare (f : K → K) (i : M.I) := total M.cols (fun j => M.scale j * f (M.r i j))
def sq (i : M.I) := total M.quad (fun l => M.u i l * M.u i l)
def cost (φ : K → K) (i : M.I) := M.rare φ i + M.sq i
def gain (h : K → K) := total M.rows (fun i => M.p i * M.rare h i)

/-- Set tight to True for exact row budgets and False for the relaxation. -/
structure Valid (φ : K → K) (tight : Prop) : Prop where
  positive : ∀ i ∈ M.rows, 0 < M.p i
  scales : ∀ j ∈ M.cols, 0 < M.scale j
  ratios : ∀ i ∈ M.rows, ∀ j ∈ M.cols, 0 ≤ M.r i j
  mass : total M.rows M.p = 1
  balance : ∀ j ∈ M.cols, total M.rows (fun i => M.p i * M.r i j) = 1
  centered : ∀ l ∈ M.quad, total M.rows (fun i => M.p i * M.u i l) = 0
  budget : ∀ i ∈ M.rows, M.cost φ i ≤ 1 ∧ (tight → M.cost φ i = 1)

def ExactAt (φ : K → K) (d : Nat) :=
  M.Valid φ True ∧ M.rows.length ≤ d ∧ M.cols.length + M.quad.length + 1 = d

def RelaxedAt (φ : K → K) (k : Nat) :=
  M.Valid φ False ∧ M.cols.length = k ∧ M.quad.length = 0

/-- Prepend a row of probability w and a rare column of scale a.
The new row has ratio H there. The common quadratic multiplier is b. -/
abbrev extend (H a w b : K) : Profile K where
  I := Option M.I
  J := Option M.J
  U := M.U
  rows := front M.rows
  cols := front M.cols
  quad := M.quad
  p := fun i => match i with
    | none => w
    | some i => (1-w)*M.p i
  scale := fun j => match j with
    | none => a
    | some j => (1-a)*M.scale j
  r := fun i j => match i,j with
    | none,none => H
    | none,some _ => 1
    | some _,none => 0
    | some i,some j => M.r i j
  u := fun i l => match i with
    | none => 0
    | some i => b*M.u i l

variable (H a w b : K)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sizes :
    (M.extend H a w b).rows.length = M.rows.length + 1 ∧
    (M.extend H a w b).cols.length = M.cols.length + 1 ∧
    (M.extend H a w b).quad.length = M.quad.length := by
  simp [extend,front]

theorem rare_new {f : K → K} (hf : f 1 = 0) :
    (M.extend H a w b).rare f none = a * f H := by
  unfold rare
  rw [show (M.extend H a w b).cols = front M.cols from rfl, split]
  change a * f H + total M.cols (fun j => (1-a)*M.scale j * f 1) = _
  simp only [hf,Semiring.mul_zero,zeros,Semiring.add_zero]

theorem rare_old (f : K → K) (i : M.I) :
    (M.extend H a w b).rare f (some i) = a * f 0 + (1-a) * M.rare f i := by
  unfold rare
  rw [show (M.extend H a w b).cols = front M.cols from rfl, split]
  change a * f 0 + total M.cols (fun j => (1-a)*M.scale j * f (M.r i j)) = _
  simp only [Semiring.mul_assoc]
  rw [smul]

theorem cost_new {φ : K → K} (h1 : φ 1 = 0) (ha : a*φ H = 1) :
    (M.extend H a w b).cost φ none = 1 := by
  unfold cost
  rw [rare_new _ _ _ _ _ h1,ha]
  change 1 + total M.quad (fun _ => (0:K)*0) = 1
  simp only [Semiring.mul_zero,zeros,Semiring.add_zero]

theorem cost_old {φ : K → K} (h0 : φ 0 = 1) (hb : b*b = 1-a) (i : M.I) :
    (M.extend H a w b).cost φ (some i) = a + (1-a) * M.cost φ i := by
  have he : (M.extend H a w b).sq (some i) = (1-a)*M.sq i := by
    change total M.quad (fun l => (b*M.u i l)*(b*M.u i l)) =
      (1-a)*total M.quad (fun l => M.u i l*M.u i l)
    rw [← smul]
    have eq : (fun l => (b*M.u i l)*(b*M.u i l)) =
        (fun l => (1-a)*(M.u i l*M.u i l)) := by
      funext l
      rw [← hb]
      grind
    rw [eq]
  unfold cost
  rw [rare_old,he,h0]
  grind

#print axioms sizes
#print axioms cost_new
#print axioms cost_old
end Profile
end Dimension
