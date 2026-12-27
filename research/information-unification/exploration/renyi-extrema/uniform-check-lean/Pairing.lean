import Std
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K]
variable {I R : Type}

/-- Bilinear pairing over a finite list of distinct active indices.
The three elementary linear identities do not require distinctness. -/
def dot (xs : List I) (x y : I → K) : K := (xs.map (fun i => x i * y i)).sum

theorem cons (i : I) (xs : List I) (x y : I → K) :
    dot (i :: xs) x y = x i * y i + dot xs x y := by
  simp [dot]

theorem replaceOn {xs : List I} {x x' y y' : I → K}
    (h : ∀ i ∈ xs, x i = x' i) (k : ∀ i ∈ xs, y i = y' i) :
    dot xs x y = dot xs x' y' := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [cons, cons, h i (by simp), k i (by simp)]
    rw [ih (fun a ha => h a (by simp [ha])) (fun a ha => k a (by simp [ha]))]

theorem perm {xs ys : List I} (x y : I → K) (hp : List.Perm xs ys) :
    dot xs x y = dot ys x y := by
  induction hp with
  | nil => rfl
  | cons i _ ih => rw [cons,cons,ih]
  | swap i j xs => rw [cons,cons,cons,cons]; grind
  | trans _ _ left right => exact left.trans right

theorem right (xs : List I) (a : K) (x y z : I → K) :
    dot xs x (fun i => y i - a * z i) = dot xs x y - a * dot xs x z := by
  induction xs with
  | nil => simp [dot]; grind
  | cons i xs ih => rw [cons,cons,cons,ih]; grind

theorem left (xs : List I) (a : K) (x y z : I → K) :
    dot xs (fun i => x i - a * y i) z = dot xs x z - a * dot xs y z := by
  induction xs with
  | nil => simp [dot]; grind
  | cons i xs ih => rw [cons,cons,cons,ih]; grind

theorem neg (xs : List I) (x y : I → K) :
    dot xs (fun i => -x i) y = -dot xs x y := by
  induction xs with
  | nil => simp [dot]; grind
  | cons i xs ih => rw [cons,cons,ih]; grind

theorem zeroRight {xs : List I} (x : I → K) {y : I → K}
    (h : ∀ i ∈ xs, y i = 0) : dot xs x y = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [cons, h i (by simp), ih (fun a ha => h a (by simp [ha]))]
    grind

theorem swap (xs : List I) (x y : I → K) :
    dot xs x y = dot xs y x := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [cons,cons,ih]; grind

theorem link (rs : List R) (xs : List I) (w : R → K) (x : I → K)
    (A : R → I → K) :
    dot rs w (fun r => dot xs x (A r)) =
      dot xs x (fun i => dot rs w (fun r => A r i)) := by
  induction rs with
  | nil =>
    simp only [dot, List.map_nil, List.sum_nil]
    exact (zeroRight x (fun _ _ => rfl)).symm
  | cons r rs ih =>
    rw [cons,ih]
    simp only [cons]
    clear ih
    induction xs with
    | nil => simp [dot]; grind
    | cons i xs hj => rw [cons,cons,cons]; grind

#print axioms replaceOn
#print axioms perm
#print axioms right
#print axioms left
#print axioms swap
#print axioms link

end SparseLaw
