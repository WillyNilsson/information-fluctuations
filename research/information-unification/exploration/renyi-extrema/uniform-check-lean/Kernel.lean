import Pairing
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K]
variable {I R : Type}

/-- An annihilating direction with a nonzero active entry. -/
def Direction (rs : List R) (xs : List I) (A : R → I → K) (z : I → K) : Prop :=
  (∀ r ∈ rs, dot xs z (A r) = 0) ∧ ∃ i ∈ xs, z i ≠ 0

/-- Eliminate a pivot, then extend the shorter null vector. -/
theorem dependent {rs : List R} {xs : List I} (A : R → I → K)
    (nodup : xs.Nodup) (wide : rs.length < xs.length) :
    ∃ z, Direction rs xs A z := by
  classical
  induction rs generalizing xs A with
  | nil =>
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos wide
    exact ⟨fun _ => 1, by simp, i, hi, by grind⟩
  | cons r rs ih =>
    simp only [List.length_cons] at wide
    by_cases pivot : ∃ i ∈ xs, A r i ≠ 0
    · obtain ⟨i,hi,hp⟩ := pivot
      let ys := xs.erase i
      have hy : ys.length = xs.length-1 := List.length_erase_of_mem hi
      have hm : ¬ i ∈ ys := nodup.not_mem_erase
      let c := fun j => A r j / A r i
      let B := fun s j => A s j - A s i * c j
      obtain ⟨d,hz,j,hj,dj⟩ := ih B (nodup.erase i) (by change rs.length < ys.length; omega)
      let z := fun a => if a = i then -dot ys d c else d a
      have same : ∀ a ∈ ys, z a = d a := by
        intro a ha
        have hne : a ≠ i := by intro h; exact hm (h ▸ ha)
        simp [z,hne]
      have eval (s : R) : dot xs z (A s) = dot ys d (B s) := by
        rw [perm z _ (List.perm_cons_erase hi), cons]
        have e₁ : z i = -dot ys d c := by simp [z]
        have e₂ : dot ys z (A s) = dot ys d (A s) :=
          replaceOn same (fun _ _ => rfl)
        change z i * A s i + dot ys z (A s) = dot ys d (fun a => A s a - A s i * c a)
        rw [e₁,e₂,right]
        grind
      refine ⟨z, ?_, j, List.mem_of_mem_erase hj, ?_⟩
      · intro s hs
        rw [eval]
        rcases List.mem_cons.mp hs with eq | ht
        · subst s
          apply zeroRight
          intro a _
          have div : c a * A r i = A r a := Field.div_mul_cancel hp
          change A r a - A r i * c a = 0
          grind
        · exact hz s ht
      · rw [same j hj]
        exact dj
    · obtain ⟨z,hz,nz⟩ := ih A nodup (by omega)
      refine ⟨z, ?_, nz⟩
      intro s hs
      rcases List.mem_cons.mp hs with eq | ht
      · subst s
        apply zeroRight
        intro a ha
        exact Classical.byContradiction (fun h => pivot ⟨a,ha,h⟩)
      · exact hz s ht

theorem flip {rs : List R} {xs : List I} {A : R → I → K} {z : I → K}
    (h : Direction rs xs A z) : Direction rs xs A (fun i => -z i) := by
  obtain ⟨hz,i,hi,nz⟩ := h
  refine ⟨?_, i, hi, ?_⟩
  · intro r hr
    rw [neg,hz r hr]
    grind
  · grind

#print axioms dependent
#print axioms flip

end SparseLaw
