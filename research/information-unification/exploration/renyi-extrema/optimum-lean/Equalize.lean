import Std
open Lean.Grind
namespace TernarySlope
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I J : Type}

def total (xs : List I) (f : I → K) : K := (xs.map f).sum

private theorem lin (xs : List I) (f g : I → K) (a b : K) :
    total xs (fun x => a * f x + b * g x) = a * total xs f + b * total xs g := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    grind

private theorem posRatio {x y : K} (hx : 0 < x) (hy : 0 < y) : 0 < x/y := by
  have h : x/y*y=x := Field.div_mul_cancel (by grind)
  apply Classical.byContradiction
  intro hn
  have z := OrderedRing.mul_nonneg (show 0 ≤ -(x/y) by grind) (show 0 ≤ y by grind)
  grind

/-- Finite prior with strictly positive active weights. -/
def prior (xs : List I) (p : I → K) : Prop :=
  (∀ i, 0 < p i) ∧ total xs p = 1

/-- A row of a stochastic matrix may contain zero entries. -/
def probability (ys : List J) (q : J → K) : Prop :=
  (∀ j, 0 ≤ q j) ∧ total ys q = 1

def rescaled (xs : List I) (p θ : I → K) (i : I) :=
  (p i / θ i) / total xs (fun x => p x / θ x)

def contract (q : J → K) (D : I → J → K) (θ : I → K) (i : I) (j : J) :=
  q j + θ i * D i j

private theorem total_increases (xs : List I) (p θ : I → K)
    (hp : ∀ i, 0 < p i) (ht : ∀ i, 0 < θ i ∧ θ i ≤ 1) :
    total xs p ≤ total xs (fun i => p i / θ i) := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    have hv := posRatio (hp i) (ht i).1
    have hc : p i / θ i * θ i = p i := Field.div_mul_cancel (by have := (ht i).1; grind)
    have h := OrderedRing.mul_le_mul_of_nonneg_left (ht i).2 (show 0 ≤ p i / θ i by grind)
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    grind

private theorem divide_sum (xs : List I) (f : I → K) (a : K) :
    total xs (fun x => f x / a) = total xs f / a := by
  induction xs with
  | nil => simp [total,Field.div_eq_mul_inv]; grind
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    simp only [Field.div_eq_mul_inv] at ih ⊢
    grind

/-- Rowwise shrinkage by unrelated factors preserves stochasticity and the
specified output law when the prior is renormalized by the inverse factors. -/
theorem equalize (xs : List I) (ys : List J) (p θ : I → K) (q : J → K) (D : I → J → K)
    (hp : prior xs p) (hq : probability ys q) (ht : ∀ i, 0 < θ i ∧ θ i ≤ 1)
    (r : ∀ i, total ys (D i) = 0)
    (nn : ∀ i j, 0 ≤ q j + D i j)
    (d : ∀ j, total xs (fun i => p i * D i j) = 0) :
    prior xs (rescaled xs p θ) ∧
    (∀ i, probability ys (contract q D θ i)) ∧
    (∀ j, total xs (fun i => rescaled xs p θ i * contract q D θ i j) = q j) := by
  let Z := total xs (fun i => p i / θ i)
  have hz : 0 < Z := by
    have := total_increases xs p θ hp.1 ht
    have h1 := hp.2
    unfold Z
    grind
  have hn : Z ≠ 0 := by grind
  have hZ : total xs (rescaled xs p θ) = 1 := by
    unfold rescaled
    rw [divide_sum]
    change Z/Z = 1
    rw [Field.div_eq_mul_inv,Field.mul_inv_cancel hn]
  refine ⟨⟨fun i => posRatio (posRatio (hp.1 i) (ht i).1) hz,hZ⟩,?_,?_⟩
  · intro i
    constructor
    · intro j
      have h := OrderedRing.mul_nonneg (show 0 ≤ θ i by have := (ht i).1; grind) (nn i j)
      have k := OrderedRing.mul_nonneg (show 0 ≤ 1-θ i by have := (ht i).2; grind) (hq.1 j)
      unfold contract
      grind
    · have h := lin ys q (D i) 1 (θ i)
      rw [hq.2,r i] at h
      change total ys (fun j => q j + θ i * D i j) = 1
      simpa [Semiring.one_mul,Semiring.mul_zero,Semiring.add_zero] using h
  · intro j
    have eq : (fun i => rescaled xs p θ i * contract q D θ i j) =
        (fun i => q j * rescaled xs p θ i + Z⁻¹ * (p i * D i j)) := by
      funext i
      have hi : p i / θ i * θ i = p i := Field.div_mul_cancel (by have := (ht i).1; grind)
      have k := congrArg (fun t => Z⁻¹ * (t * D i j)) hi
      change ((p i / θ i) / Z) * (q j + θ i * D i j) =
        q j * ((p i / θ i) / Z) + Z⁻¹ * (p i * D i j)
      rw [Field.div_eq_mul_inv _ Z]
      grind
    rw [eq,lin xs (rescaled xs p θ) (fun i => p i * D i j) (q j) (Z⁻¹),hZ,d j]
    grind

#print axioms equalize
end TernarySlope
