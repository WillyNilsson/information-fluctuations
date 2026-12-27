import Pattern
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K]
variable {I R : Type}
attribute [local instance] Lean.Grind.Semiring.natCast

noncomputable def hit (x H : K) : K := by
  classical
  exact if x = H then 1 else 0

/-- Total mass of the group with ratio H. -/
noncomputable def group (xs : List I) (x f : I → K) (H : K) : K :=
  dot xs x (fun i => hit (f i) H)

theorem yes (x : K) : hit x x = 1 := by simp [hit]
theorem no {x H : K} (h : x ≠ H) : hit x H = 0 := by simp [hit,h]

theorem constant (xs : List I) (x : I → K) (t : K) :
    dot xs x (fun _ => t) = dot xs x (fun _ => 1) * t := by
  rw [scaleRight]
  simp only [Semiring.one_mul]

theorem equal (xs : List I) (t : K) : dot xs (fun _ => 1) (fun _ => t) = (xs.length:K)*t := by
  induction xs with
  | nil => simp only [dot,List.map_nil,List.length_nil,List.sum_nil,Semiring.natCast_zero]; grind
  | cons i xs ih =>
    rw [cons,ih,List.length_cons,Semiring.natCast_succ]
    grind

theorem affine (xs : List I) (x u v : I → K) (a b : K) :
    dot xs x (fun i => a*u i + b*v i) = a*dot xs x u + b*dot xs x v := by
  induction xs with
  | nil => simp [dot]; grind
  | cons i xs ih => rw [cons,cons,cons,ih]; grind

omit [Field K] in
theorem Axis.choice {xs : List I} {f : I → K} {H L : K}
    (axis : Axis xs f H L) {i : I} (hi : i ∈ xs) : f i = H ∨ f i = L := by
  obtain ⟨j,_,hj,low⟩ := axis
  by_cases e : i = j
  · exact Or.inl (e ▸ hj)
  · exact Or.inr (low i hi e)

theorem Axis.count {xs : List I} {f : I → K} {H L : K}
    (axis : Axis xs f H L) (nd : xs.Nodup) (ne : L ≠ H) :
    group xs (fun _ => 1) f H = 1 := by
  classical
  obtain ⟨i,hi,top,low⟩ := axis
  have rest (j : I) (hj : j ∈ xs.erase i) : hit (f j) H = 0 := by
    have e : j ≠ i := by
      intro h
      exact nd.not_mem_erase (h ▸ hj)
    rw [low j (List.mem_of_mem_erase hj) e,no ne]
  unfold group
  rw [perm _ _ (List.perm_cons_erase hi),cons,top,yes,zeroRight _ rest]
  grind

/-- Each column is either uninformative or a one-high vector. The
identity below covers both cases without adding an erasure variable. -/
theorem splitCost {xs : List I} {f : I → K} {H L : K} {φ : K → K}
    (nd : xs.Nodup) (ne : L ≠ H) (unit : (1:K) ≠ H) (hφ : φ 1 = 0)
    (kind : (∀ i ∈ xs, f i = 1) ∨ Axis xs f H L) {i : I} (hi : i ∈ xs) :
    φ (f i) = φ L * group xs (fun _ => 1) f H + (φ H - φ L) * hit (f i) H := by
  rcases kind with silent | axis
  · have zeros (j : I) (hj : j ∈ xs) : hit (f j) H = 0 := by rw [silent j hj,no unit]
    unfold group
    rw [zeroRight _ zeros,silent i hi,no unit,hφ]
    grind
  · rw [axis.count nd ne]
    rcases axis.choice hi with h | h
    · rw [h,yes]
      grind
    · rw [h,no ne]
      grind

/-- Summing a fixed scalar identity over a probability vector. -/
theorem averaged {xs : List I} {q : I → K} {T C : K}
    (mass : dot xs q (fun _ => 1) = 1) (each : ∀ i ∈ xs, q i * T = C) :
    T = (xs.length:K) * C := by
  have h : dot xs q (fun _ => 1) * T = dot xs (fun _ => 1) (fun _ => C) := by
    rw [scaleRight]
    unfold dot
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    simp only [Semiring.one_mul]
    exact each i hi
  rw [mass,Semiring.one_mul,equal] at h
  exact h

#print axioms equal
#print axioms affine
#print axioms Axis.choice
#print axioms Axis.count
#print axioms splitCost
#print axioms averaged

end SparseLaw
