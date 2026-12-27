import Kernel
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I R : Type}

/-- Every column is nonnegative and detected by some row. -/
structure Seen (rs : List R) (xs : List I) (A : R → I → K) : Prop where
  nn : ∀ i ∈ xs, ∀ r ∈ rs, 0 ≤ A r i
  pos : ∀ i ∈ xs, ∃ r ∈ rs, 0 < A r i

theorem ell {xs : List I} {x y : I → K}
    (h : ∀ i ∈ xs, 0 ≤ x i * y i) : 0 ≤ dot xs x y := by
  induction xs with
  | nil => simp [dot]
  | cons i xs ih =>
    rw [cons]
    have := h i (by simp)
    have := ih (fun a ha => h a (by simp [ha]))
    grind

theorem ellStrict {xs : List I} {x y : I → K}
    (h : ∀ i ∈ xs, 0 ≤ x i * y i) {i : I} (hi : i ∈ xs) (pos : 0 < x i * y i) :
    0 < dot xs x y := by
  classical
  rw [perm x y (List.perm_cons_erase hi), cons]
  have low : 0 ≤ dot (xs.erase i) x y := ell (fun _ ha => h _ (List.mem_of_mem_erase ha))
  grind

/-- A nonzero null vector points toward a wall in both orientations. -/
theorem reaches {rs : List R} {xs : List I} {A : R → I → K} {z : I → K}
    (seen : Seen rs xs A) (hz : Direction rs xs A z) :
    ∃ i ∈ xs, 0 < z i := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i,hi,ne⟩ := hz.2
  obtain ⟨r,hr,pos⟩ := seen.pos i hi
  have negAll : ∀ a ∈ xs, 0 ≤ -z a := by
    intro a ha
    have le : ¬ 0 < z a := fun e => hn ⟨a,ha,e⟩
    grind
  have negI : 0 < -z i := by have := negAll i hi; grind
  have good : ∀ a ∈ xs, 0 ≤ -z a * A r a :=
    fun a ha => OrderedRing.mul_nonneg (negAll a ha) (seen.nn a ha r hr)
  have := ellStrict (x:=fun a => -z a) (y:=A r) good hi (OrderedRing.mul_pos negI pos)
  rw [neg,hz.1 r hr] at this
  grind

theorem divpos {x y : K} (p : 0 < x) (q : 0 < y) : 0 < x/y := by
  apply Classical.byContradiction
  intro hn
  have e : x/y*y=x := Field.div_mul_cancel (by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ -(x/y) by grind) (show 0 ≤ y by grind)
  grind

theorem firstRatio (xs : List I) (x z : I → K) (ex : ∃ i ∈ xs, 0 < z i) :
    ∃ i ∈ xs, 0 < z i ∧ ∀ j ∈ xs, 0 < z j → x i/z i ≤ x j/z j := by
  induction xs with
  | nil => simp at ex
  | cons i xs ih =>
    by_cases tail : ∃ j ∈ xs, 0 < z j
    · obtain ⟨j,hj,pos,least⟩ := ih tail
      by_cases good : 0 < z i ∧ x i/z i < x j/z j
      · refine ⟨i,by simp,good.1,?_⟩
        intro a ha pa
        rcases List.mem_cons.mp ha with rfl | mem
        · grind
        · have := least a mem pa
          grind
      · refine ⟨j,by simp [hj],pos,?_⟩
        intro a ha pa
        rcases List.mem_cons.mp ha with rfl | mem
        · grind
        · exact least a mem pa
    · obtain ⟨a,ha,pos⟩ := ex
      rcases List.mem_cons.mp ha with rfl | mem
      · refine ⟨a,by simp,pos,?_⟩
        intro b hb pb
        rcases List.mem_cons.mp hb with rfl | ht
        · grind
        · exact False.elim (tail ⟨b,ht,pb⟩)
      · exact False.elim (tail ⟨a,mem,pos⟩)

/-- The ratio test produces a first positive step until an entry becomes zero. -/
theorem wall {xs : List I} {x z : I → K}
    (pos : ∀ i ∈ xs, 0 < x i) (ex : ∃ i ∈ xs, 0 < z i) :
    ∃ t : K, 0 < t ∧ (∀ j ∈ xs, 0 ≤ x j-t*z j) ∧ ∃ i ∈ xs, x i-t*z i=0 := by
  obtain ⟨i,hi,p,least⟩ := firstRatio xs x z ex
  let t := x i/z i
  have tp : 0 < t := divpos (pos i hi) p
  refine ⟨t,tp,?_,i,hi,?_⟩
  · intro j hj
    by_cases hp : 0 < z j
    · have h : t ≤ x j/z j := least j hj hp
      have := OrderedRing.mul_nonneg (show 0 ≤ x j/z j - t by grind) (show 0 ≤ z j by grind)
      have e : x j/z j*z j=x j := Field.div_mul_cancel (by grind)
      grind
    · have := OrderedRing.mul_nonneg (show 0 ≤ t by grind) (show 0 ≤ -z j by grind)
      have := pos j hj
      grind
  · have e : t*z i=x i := Field.div_mul_cancel (by grind)
    grind

#print axioms ell
#print axioms ellStrict
#print axioms reaches
#print axioms firstRatio
#print axioms wall

end SparseLaw
