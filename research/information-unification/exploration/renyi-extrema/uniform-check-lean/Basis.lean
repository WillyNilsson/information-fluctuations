import Move
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K]
variable {I R : Type}
variable {rs : List R} {xs : List I} {A : R → I → K}

/-- Independence on the active rows. Entries outside the list of columns
place no condition on the coefficient vector. -/
def Free (rs : List R) (xs : List I) (A : R → I → K) : Prop :=
  ¬ ∃ z, Direction rs xs A z

theorem Free.size (u : Free rs xs A) (nd : xs.Nodup) : xs.length ≤ rs.length :=
  Nat.le_of_not_gt (fun h => u (dependent A nd h))

/-- The same pivot algorithm works for a dependent square or narrow system. -/
theorem endBasis [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {xs : List I} {x : I → K} (g : I → K) (keep : I)
    (s : Seen rs xs A) (nd : xs.Nodup) (pos : ∀ i ∈ xs, 0 < x i) :
    ∃ ys y, Move rs A g keep xs x ys y ∧ Free rs ys A ∧ ys.length ≤ rs.length := by
  by_cases dep : ∃ z, Direction rs xs A z
  · obtain ⟨z,hz⟩ := dep
    have reduce : ∃ ys y, Move rs A g keep xs x ys y ∧ ys.length < xs.length := by
      by_cases good : dot xs z g < 0 ∨ (dot xs z g = 0 ∧ z keep ≤ 0)
      · exact along g keep s pos hz good
      · apply along g keep s pos (flip hz)
        rw [neg]
        grind
    obtain ⟨ys,y,t,short⟩ := reduce
    obtain ⟨zs,w,u,free,cap⟩ := endBasis g keep (s.restrict t.subset)
      (nd.sublist t.subset) t.positive
    exact ⟨zs,w,t.trans u,free,cap⟩
  · exact ⟨xs,x,Move.refl pos,dep,Free.size dep nd⟩
termination_by xs.length

theorem somePair (xs : List I) (x y : Option I → K) :
    dot (xs.map some) x y = dot xs (fun i => x (some i)) (fun i => y (some i)) := by
  simp [dot,List.map_map,Function.comp_def]

theorem scalePair (xs : List I) (t : K) (x y : I → K) :
    dot xs (fun i => t*x i) y = t * dot xs x y := by
  induction xs with
  | nil => simp [dot]; grind
  | cons i xs ih => rw [cons,cons,ih]; grind

/-- Add one new column. Its coefficient in a dependence is nonzero, giving
coordinates for any prescribed right hand side. -/
theorem Free.solve (u : Free rs xs A) (nd : xs.Nodup)
    (sq : xs.length = rs.length) (b : R → K) :
    ∃ y, ∀ r ∈ rs, dot xs y (A r) = b r := by
  let ys := none :: xs.map some
  let M := fun r j => (Option.elim j (b r) (A r))
  have ny : ys.Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨by simp, nd.map some (by intro i j h e; exact h (Option.some.inj e))⟩
  have wide : rs.length < ys.length := by simp [ys,sq]
  obtain ⟨z,hz,k,hk,nz⟩ := dependent M ny wide
  let x := fun i => z (some i)
  have he (r : R) (hr : r ∈ rs) : z none*b r + dot xs x (A r) = 0 := by
    have e := hz r hr
    rw [cons,somePair] at e
    exact e
  have hp : z none ≠ 0 := by
    intro hn
    refine u ⟨x,?_,?_⟩
    · intro r hr
      have := he r hr
      rw [hn] at this
      grind
    · rcases List.mem_cons.mp hk with eq | h
      · exact False.elim (nz (eq ▸ hn))
      · obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
        exact ⟨i,hi,by change z (some i) ≠ 0; rw [eq]; exact nz⟩
  let t := (-1:K)/z none
  refine ⟨fun i => t*x i,?_⟩
  intro r hr
  rw [scalePair]
  have te : t*z none = -1 := Field.div_mul_cancel hp
  have e := he r hr
  have prod := congrArg (fun w => t*w) e
  grind

#print axioms Free.size
#print axioms endBasis
#print axioms Free.solve

end SparseLaw
