import Move
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I R : Type}
variable {rs : List R} {A : R → I → K}

/-- Finitely many active columns with exact nonnegative row costs.
For each chosen column there exists a reduction to at most as many
columns as equations that either increases reward, or ties while
keeping that column active. -/
theorem compress {xs : List I} {x : I → K} (g : I → K) (keep : I)
    (s : Seen rs xs A) (nd : xs.Nodup) (pos : ∀ i ∈ xs, 0 < x i) :
    ∃ ys y, Move rs A g keep xs x ys y ∧ ys.length ≤ rs.length := by
  by_cases small : xs.length ≤ rs.length
  · exact ⟨xs,x,Move.refl pos,small⟩
  · obtain ⟨ys,y,t,short⟩ := moveOnce g keep s nd pos (by omega)
    obtain ⟨zs,z,u,cap⟩ := compress g keep (s.restrict t.subset)
      (nd.sublist t.subset) t.positive
    exact ⟨zs,z,t.trans u,cap⟩
termination_by xs.length

/-- Extends a reward inequality from small supports.
In the equality case every originally active column occurs in
some small support with equality, possibly different supports for
different columns. No vertex representation is postulated. -/
theorem transfer {xs : List I} {x g : I → K} {B : K}
    (s : Seen rs xs A) (nd : xs.Nodup) (pos : ∀ i ∈ xs, 0 < x i)
    (localBound : ∀ (ys : List I) (y : I → K), ys.Sublist xs → ys.length ≤ rs.length →
      (∀ j ∈ ys, 0 < y j) → (∀ r ∈ rs, dot ys y (A r) = dot xs x (A r)) → dot ys y g ≤ B) :
    dot xs x g ≤ B ∧
    (dot xs x g = B → ∀ i ∈ xs, ∃ (ys : List I) (y : I → K),
      i ∈ ys ∧ ys.Sublist xs ∧ ys.length ≤ rs.length ∧ (∀ j ∈ ys, 0 < y j) ∧
      (∀ r ∈ rs, dot ys y (A r) = dot xs x (A r)) ∧ dot ys y g = B) := by
  constructor
  · by_cases small : xs.length ≤ rs.length
    · exact localBound xs x (List.Sublist.refl _) small pos (fun _ _ => rfl)
    · obtain ⟨i,_⟩ := List.exists_mem_of_length_pos (show 0 < xs.length by omega)
      obtain ⟨ys,y,t,h⟩ := compress g i s nd pos
      exact Std.le_trans t.gain (localBound ys y t.subset h t.positive t.eq)
  · intro eq i hi
    obtain ⟨ys,y,t,h⟩ := compress g i s nd pos
    have h₁ := localBound ys y t.subset h t.positive t.eq
    have h₂ := t.gain
    rw [eq] at h₂
    have tie := Std.le_antisymm h₁ h₂
    exact ⟨ys,y,t.tie (eq.trans tie.symm) hi,t.subset,h,t.positive,t.eq,tie⟩

#print axioms compress
#print axioms transfer

end SparseLaw
