import Secants
open Lean.Grind

namespace Rigidity

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

def total (js : List I) (f : I → K) : K := (js.map f).sum

private theorem sum_const (js : List I) (f : I → K) (a : K)
    (same : ∀ i ∈ js, f i = a) :
    total js f = total js (fun _ => (1:K))*a := by
  induction js with
  | nil => simp [total]; grind
  | cons i js ih =>
    have head := same i (by simp)
    have tail := ih (fun j hj => same j (by simp [hj]))
    simp only [total,List.map_cons,List.sum_cons] at tail ⊢
    grind

private theorem all_low (js : List I) (w f : I → K) (l : K)
    (low : ∀ s ∈ js, f s = l) :
    total js (fun s => w s*f s) = total js w*l := by
  induction js with
  | nil => simp [total]; grind
  | cons s js ih =>
    have hd := low s (by simp)
    have tl := ih (fun t ht => low t (by simp [ht]))
    simp only [total,List.map_cons,List.sum_cons] at tl ⊢
    grind

variable [DecidableEq I]

private theorem weighted (js : List I) (nd : js.Nodup)
    (w f : I → K) (i : I) (hi : i ∈ js) (h l : K)
    (shape : ∀ j ∈ js, f j = if i=j then h else l) :
    total js (fun j => w j*f j) = total js w*l+w i*(h-l) := by
  induction js with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have head := shape j (by simp)
    rcases List.mem_cons.mp hi with rfl | inTail
    · simp only at head
      have low : ∀ s ∈ js, f s = l := by
        intro s hs
        have h₀ := shape s (by simp [hs])
        have ne : i ≠ s := by intro eq; rw [← eq] at hs; contradiction
        rw [ite_eq_right ne] at h₀
        exact h₀
      have tail := all_low js w f l low
      simp only [total,List.map_cons,List.sum_cons] at tail ⊢
      grind
    · have ne : i ≠ j := by intro eq; rw [eq] at inTail; contradiction
      rw [ite_eq_right ne] at head
      have tail := ih nd inTail (fun s hs => shape s (by simp [hs]))
      simp only [total,List.map_cons,List.sum_cons] at tail ⊢
      grind

private theorem identify {p q h l c : K} (gap : l < h)
    (left : c+p*(h-l)=1) (right : c+q*(h-l)=1) : p=q := by
  have inv := Field.mul_inv_cancel (show h-l ≠ 0 by grind)
  have he : p*(h-l) = q*(h-l) := by grind
  have eq := congrArg (fun t => t*(h-l)⁻¹) he
  simp only [Semiring.mul_assoc,inv,Semiring.mul_one] at eq
  exact eq

/-- After relabeling, row i has its high entry in column i.
The same U function supplies every other entry and the auxiliary low
roots. The scalar field count n is the sum of a one for each label. -/
theorem rigidity (js : List I) (nd : js.Nodup) (x : I → Point K)
    (r : I → I → K) (U : K → K → K) (phi : K → K) (a p : I → K)
    {n : K} (size : total js (fun _ => (1:K)) = n)
    (contacts : ∀ i ∈ js, Contact (x i))
    (c : Rates K) (small : Small c)
    (box : ∀ i ∈ js, Box c (x i))
    (bounds : ∀ i ∈ js, ∀ j ∈ js, Secants c (x i) (x j))
    (low : ∀ i ∈ js, (x i).u = U (x i).price (x i).m)
    (ratios : ∀ i ∈ js, ∀ j ∈ js,
      r i j = if i=j then (x i).H else U (x j).price (x i).m)
    (gap : ∀ i ∈ js, (x i).u < (x i).H)
    (gapCost : ∀ i ∈ js, phi (x i).u < phi (x i).H)
    (mass : total js p = 1)
    (balance : ∀ j ∈ js, total js (fun i => p i*r i j) = 1)
    (cost : ∀ i ∈ js, total js (fun j => a j*phi (r i j)) = 1)
    (i : I) (hi : i ∈ js) :
    (∀ j ∈ js, a j = a i ∧ p j = p i) ∧
    (∀ s ∈ js, ∀ t ∈ js, r s t = if s=t then (x i).H else (x i).u) ∧
    n*p i = 1 ∧ (x i).H+(n-1)*(x i).u = n ∧
    a i*(phi (x i).H+(n-1)*phi (x i).u) = 1 := by
  have triples (j : I) (hj : j ∈ js) :
      (x j).H = (x i).H ∧ (x j).price = (x i).price ∧ (x j).m = (x i).m := by
    exact from_secants _ _ c small (box j hj) (box i hi) (bounds j hj i hi)
      (contacts j hj) (contacts i hi)
  have shape (s : I) (hs : s ∈ js) (t : I) (ht : t ∈ js) :
      r s t = if s=t then (x i).H else (x i).u := by
    rw [ratios s hs t ht,(triples s hs).1,(triples t ht).2.1,(triples s hs).2.2,low i hi]
  have weights (j : I) (hj : j ∈ js) :
      total js p*(x i).u+p j*((x i).H-(x i).u) = 1 := by
    have h := weighted js nd p (fun s => r s j) j hj (x i).H (x i).u (by
      intro s hs
      rw [shape s hs j hj]
      split <;> split <;> grind)
    exact h.symm.trans (balance j hj)
  have scales (j : I) (hj : j ∈ js) :
      total js a*phi (x i).u+a j*(phi (x i).H-phi (x i).u) = 1 := by
    have h := weighted js nd a (fun t => phi (r j t)) j hj
        (phi (x i).H) (phi (x i).u) (by
      intro t ht
      rw [shape j hj t ht]
      split <;> rfl)
    exact h.symm.trans (cost j hj)
  have same (j : I) (hj : j ∈ js) : a j = a i ∧ p j = p i :=
    ⟨identify (gapCost i hi) (scales j hj) (scales i hi),
     identify (gap i hi) (weights j hj) (weights i hi)⟩
  have pSum := sum_const js p (p i) (fun j hj => (same j hj).2)
  have aSum := sum_const js a (a i) (fun j hj => (same j hj).1)
  rw [size,mass] at pSum
  rw [size] at aSum
  refine ⟨same,shape,pSum.symm,?_,?_⟩
  · have h := weights i hi
    rw [mass] at h
    have h₁ := congrArg (fun t => n*t) h
    have h₂ := congrArg (fun t => t*((x i).H-(x i).u)) pSum
    grind
  · have h := scales i hi
    rw [aSum] at h
    grind

#print axioms rigidity
end Rigidity
