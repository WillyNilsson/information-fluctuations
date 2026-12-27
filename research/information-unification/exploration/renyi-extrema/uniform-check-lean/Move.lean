import Wall
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I R : Type}
variable {rs : List R} {A : R → I → K}

/-- A transition preserves constraints and cannot decrease reward.
When the reward ties, the distinguished index remains in the support
provided it was present before the transition. -/
structure Move (rs : List R) (A : R → I → K) (g : I → K) (keep : I)
    (xs : List I) (x : I → K) (ys : List I) (y : I → K) : Prop where
  subset : ys.Sublist xs
  positive : ∀ i ∈ ys, 0 < y i
  eq : ∀ r ∈ rs, dot ys y (A r) = dot xs x (A r)
  gain : dot xs x g ≤ dot ys y g
  tie : dot xs x g = dot ys y g → keep ∈ xs → keep ∈ ys

theorem Move.refl {xs : List I} {x : I → K} {g : I → K} {keep : I}
    (pos : ∀ i ∈ xs, 0 < x i) :
    Move rs A g keep xs x xs x :=
  ⟨List.Sublist.refl _,pos, fun _ _ => rfl, by grind, fun _ m => m⟩

theorem Move.trans {xs ys zs : List I} {x y z g : I → K} {keep : I}
    (a : Move rs A g keep xs x ys y) (b : Move rs A g keep ys y zs z) :
    Move rs A g keep xs x zs z := by
  have ha := a.gain
  have hb := b.gain
  refine ⟨b.subset.trans a.subset,b.positive,?_,by grind,?_⟩
  · intro r hr
    rw [b.eq r hr,a.eq r hr]
  · intro val elem
    exact b.tie (by grind) (a.tie (by grind) elem)

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Seen.restrict {xs ys : List I} (s : Seen rs xs A) (sub : ys.Sublist xs) :
    Seen rs ys A :=
  ⟨fun i hi => s.nn i (sub.subset hi), fun i hi => s.pos i (sub.subset hi)⟩

theorem orient {xs : List I} (g : I → K) (keep : I)
    (nd : xs.Nodup) (wide : rs.length < xs.length) :
    ∃ z, Direction rs xs A z ∧
      (dot xs z g < 0 ∨ (dot xs z g = 0 ∧ z keep ≤ 0)) := by
  obtain ⟨z,hz⟩ := dependent A nd wide
  by_cases good : dot xs z g < 0 ∨ (dot xs z g = 0 ∧ z keep ≤ 0)
  · exact ⟨z,hz,good⟩
  · refine ⟨_,flip hz,?_⟩
    rw [neg]
    grind

theorem filterPos (xs : List I) (y g : I → K)
    (p : I → Bool) (hp : ∀ i ∈ xs, p i = true ↔ 0 < y i)
    (nn : ∀ i ∈ xs, 0 ≤ y i) :
    dot (xs.filter p) y g = dot xs y g := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have h := ih (fun a ha => hp a (by simp [ha])) (fun a ha => nn a (by simp [ha]))
    have := hp i (by simp)
    have := nn i (by simp)
    rw [List.filter_cons,cons]
    split
    · rw [cons,h]
    · have he : y i = 0 := by grind
      rw [he,h]
      grind

/-- Follow an improving direction until a positive coefficient hits zero. -/
theorem along {xs : List I} {x z : I → K} (g : I → K) (keep : I)
    (s : Seen rs xs A) (pos : ∀ i ∈ xs, 0 < x i)
    (hz : Direction rs xs A z)
    (d : dot xs z g < 0 ∨ (dot xs z g = 0 ∧ z keep ≤ 0)) :
    ∃ ys y, Move rs A g keep xs x ys y ∧ ys.length < xs.length := by
  classical
  obtain ⟨t,tp,nn,i,hi,out⟩ := wall pos (reaches s hz)
  let y := fun a => x a - t*z a
  let p := fun a => decide (0 < y a)
  have hp (a : I) : p a = true ↔ 0 < y a := by simp [p]
  let ys := xs.filter p
  have eq (f : I → K) : dot ys y f = dot xs x f - t * dot xs z f := by
    rw [filterPos _ y f p (fun a _ => hp a) nn,left]
  have ok : 0 ≤ -t * dot xs z g := by
    have := OrderedRing.mul_nonneg (show 0 ≤ t by grind) (show 0 ≤ -dot xs z g by grind)
    grind
  refine ⟨ys,y,⟨List.filter_sublist,?_,?_,?_,?_⟩,?_⟩
  · intro j hj
    exact (hp j).mp (List.mem_filter.mp hj).2
  · intro r hr
    rw [eq,hz.1 r hr]
    grind
  · rw [eq]
    grind
  · intro val m
    rw [eq] at val
    have zk : z keep ≤ 0 := by
      rcases d with negG | ⟨_,ne⟩
      · have := OrderedRing.mul_pos tp (show 0 < -dot xs z g by grind)
        grind
      · exact ne
    apply List.mem_filter.mpr
    refine ⟨m,(hp keep).mpr ?_⟩
    have := OrderedRing.mul_nonneg (show 0 ≤ t by grind) (show 0 ≤ -z keep by grind)
    have := pos keep m
    change 0 < x keep - t*z keep
    grind
  · apply List.length_filter_lt_length_iff_exists.mpr
    refine ⟨i,hi,?_⟩
    rw [hp]
    change ¬ 0 < x i - t*z i
    grind

/-- Drop at least one active index while preserving the original test rows.
No maximizer, compactness or decomposition assumption is used. -/
theorem moveOnce {xs : List I} {x : I → K} (g : I → K) (keep : I)
    (s : Seen rs xs A) (nd : xs.Nodup) (pos : ∀ i ∈ xs, 0 < x i)
    (wide : rs.length < xs.length) :
    ∃ ys y, Move rs A g keep xs x ys y ∧ ys.length < xs.length := by
  classical
  obtain ⟨z,hz,d⟩ := orient (A:=A) g keep nd wide
  exact along g keep s pos hz d

#print axioms along
#print axioms Move.trans
#print axioms orient
#print axioms filterPos
#print axioms moveOnce

end SparseLaw
