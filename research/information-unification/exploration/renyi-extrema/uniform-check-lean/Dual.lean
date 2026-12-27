import Basis
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K]
variable {I R : Type}
variable {rs : List R} {xs : List I} {A : R → I → K}

/-- A square family spanning all coordinate targets has no two equal rows. -/
theorem Free.separate (u : Free rs xs A) (nd : xs.Nodup)
    (sq : xs.length = rs.length) {a b : R} (ha : a ∈ rs) (hb : b ∈ rs)
    (he : ∀ i ∈ xs, A a i = A b i) : a = b := by
  classical
  by_cases eq : a = b
  · exact eq
  · obtain ⟨y,h⟩ := u.solve nd sq (fun i => if a = i then 1 else 0)
    have ea := h _ ha
    have eb := h _ hb
    have ec : dot xs y (A a) = dot xs y (A b) := replaceOn (fun _ _ => rfl) he
    rw [ea,eb,ite_eq_left rfl,ite_eq_right eq] at ec
    grind

theorem Free.transpose (u : Free rs xs A) (nd : xs.Nodup)
    (nr : rs.Nodup) (sq : xs.length = rs.length) :
    Free xs rs (fun i r => A r i) := by
  classical
  rintro ⟨z,hz,r,hr,nz⟩
  let b := fun a => if r = a then (1:K) else 0
  obtain ⟨y,h⟩ := u.solve nd sq b
  have ep : dot rs z b = 0 := by
    have er : dot rs z (fun a => dot xs y (A a)) = dot rs z b :=
      replaceOn (fun _ _ => rfl) h
    rw [← er,link]
    exact zeroRight y hz
  have rest : dot (rs.erase r) z b = 0 := by
    apply zeroRight
    intro a ha
    have ne : r ≠ a := by
      intro he
      subst a
      exact nr.not_mem_erase ha
    simp [b,ne]
  rw [perm z b (List.perm_cons_erase hr),cons,rest] at ep
  have : b r = 1 := ite_eq_left rfl
  rw [this] at ep
  grind

/-- Primal and dual returns agree on every exact basis combination. -/
theorem valuePair {y g : I → K} {s b : R → K}
    (cols : ∀ i ∈ xs, dot rs s (fun r => A r i) = g i)
    (rows : ∀ r ∈ rs, dot xs y (A r) = b r) :
    dot xs y g = dot rs s b := by
  have e : dot rs s (fun r => dot xs y (A r)) = dot rs s b := replaceOn (fun _ _ => rfl) rows
  rw [← e,link]
  exact (replaceOn (fun _ _ => rfl) cols).symm

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- At the given optimum a new allowed column cannot improve the return
even if all existing coefficients are readjusted. -/
def OptimalAdd (rs : List R) (xs : List I) (A : R → I → K) (x g : I → K)
    (Allowed : (R → K) → K → Prop) : Prop :=
  ∀ c w, Allowed c w → ∀ t : K, 0 < t → ∀ y, (∀ i ∈ xs, 0 ≤ y i) →
    (∀ r ∈ rs, dot xs y (A r) + t*c r = dot xs x (A r)) →
      dot xs y g + t*w ≤ dot xs x g

theorem someStep {x : I → K} (pos : ∀ i ∈ xs, 0 < x i) (z : I → K) :
    ∃ t : K, 0 < t ∧ ∀ i ∈ xs, 0 ≤ x i - t*z i := by
  by_cases ex : ∃ i ∈ xs, 0 < z i
  · obtain ⟨t,pt,ok,_⟩ := wall pos ex
    exact ⟨t,pt,ok⟩
  · refine ⟨1,by grind,?_⟩
    intro i hi
    have zn : ¬ 0 < z i := fun h => ex ⟨i,hi,h⟩
    have := pos i hi
    grind

/-- An optimal square basis gives a supporting vector for every admissible
generator at once, regardless of the cardinality of the set of generators.
In the cone application s here is the vector of products p_i s_i. -/
theorem basisDual {x g : I → K} {b : R → K} {Allowed : (R → K) → K → Prop}
    (u : Free rs xs A) (nd : xs.Nodup) (nr : rs.Nodup) (sq : xs.length = rs.length)
    (pos : ∀ i ∈ xs, 0 < x i) (rows : ∀ r ∈ rs, dot xs x (A r) = b r)
    (opt : OptimalAdd rs xs A x g Allowed) :
    ∃ s, (∀ i ∈ xs, dot rs s (fun r => A r i) = g i) ∧ dot xs x g = dot rs s b ∧
      ∀ c w, Allowed c w → w ≤ dot rs s c := by
  obtain ⟨s,cols⟩ := (u.transpose nd nr sq).solve nr sq.symm g
  refine ⟨s,cols,valuePair cols rows,?_⟩
  intro c w hc
  obtain ⟨z,hz⟩ := u.solve nd sq c
  obtain ⟨t,pt,nn⟩ := someStep pos z
  have inj := opt c w hc t pt (fun i => x i-t*z i) nn (by
    intro r hr
    rw [left,hz r hr]
    grind)
  rw [left,valuePair cols hz] at inj
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos pt (show 0 < w - dot rs s c by grind)
  grind

#print axioms Free.separate
#print axioms Free.transpose
#print axioms valuePair
#print axioms basisDual

end SparseLaw
