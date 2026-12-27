import Utility
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I R : Type}
variable {rs : List R} {cs : List I} {p : R → K} {q : I → K}
  {W r : R → I → K} {φ : K → K} {C : K}

/-- One output-mean and one cost constraint per input. -/
def tests (rs : List R) : List (Sum R R) := rs.map Sum.inl ++ rs.map Sum.inr
def system (r : R → I → K) (φ : K → K) : Sum R R → I → K
  | .inl i => r i
  | .inr i => fun j => φ (r i j)

theorem covered (cost : StrictCost φ) (w : Balanced rs cs p q r φ) :
    Seen (tests rs) cs (system r φ) := by
  constructor
  · intro j hj test ht
    simp only [tests,List.mem_append,List.mem_map] at ht
    rcases ht with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · exact w.nn i hi j hj
    · change 0 ≤ φ (r i j)
      by_cases e : r i j = 1
      · rw [e,cost.unit]
        exact Std.le_refl _
      · exact Std.le_of_lt (cost.strict _ (w.nn i hi j hj) e)
  · intro j hj
    apply Classical.byContradiction
    intro hn
    have z (i : R) (hi : i ∈ rs) : r i j = 0 := by
      have no : ¬ 0 < r i j :=
        fun pos => hn ⟨Sum.inl i,by simp [tests,hi],pos⟩
      have := w.nn i hi j hj
      grind
    have bad := w.balance j hj
    rw [zeroRight p z] at bad
    grind

theorem restoreOutput (ch : Channel rs cs p q W φ C)
    {ys : List I} {y : I → K} (sub : ys.Sublist cs) (pos : ∀ j ∈ ys, 0 < y j)
    (eq : ∀ i ∈ tests rs,
      dot ys y (system (ratios W q) φ i) = dot cs q (system (ratios W q) φ i)) :
    Channel rs ys p y (rebuild (ratios W q) y) φ C := by
  let r := ratios W q
  have w := normalize ch
  have cp := ch.cap
  have nn : ∀ i ∈ rs, ∀ j ∈ ys, 0 ≤ r i j := fun i hi j hj => w.nn i hi j (sub.subset hj)
  have row (i : R) (hi : i ∈ rs) : dot ys y (r i) = 1 :=
    (eq (Sum.inl i) (by simp [tests,hi])).trans ((prob ch).norm i hi)
  have col (j : I) (hj : j ∈ ys) : dot rs p (fun i => r i j) = 1 :=
    w.balance j (sub.subset hj)
  have normal : dot ys y (fun _ => 1) = 1 := by
    calc
      _ = dot ys y (fun j => dot rs p (fun i => r i j)) :=
        replaceOn (fun _ _ => rfl) (fun j hj => (col j hj).symm)
      _ = dot rs p (fun i => dot ys y (r i)) := (link rs ys p y r).symm
      _ = dot rs p (fun _ => 1) := replaceOn (fun _ _ => rfl) row
      _ = 1 := ch.prior
  have cost (i : R) (hi : i ∈ rs) : dot ys (scaled y C) (fun j => φ (r i j)) = 1 := by
    apply rightCancel cp
    rw [byCap ys y _ (show C ≠ 0 by grind),Semiring.one_mul]
    exact (eq (Sum.inr i) (by simp [tests,hi])).trans (ch.kl i hi)
  exact assemble ⟨ch.active,fun j hj => divpos (pos j hj) cp,nn,ch.prior,col,cost⟩
    ⟨normal,row⟩ pos cp

/-- At fixed capacity and prior, two outputs per active input suffice for
any separable objective. The retained likelihood columns do not change.
If the score is tied a specified original output survives the reduction. -/
theorem outputCompression (strict : StrictCost φ) (ch : Channel rs cs p q W φ C)
    (nd : cs.Nodup) (f : K → K) {j : I} (hj : j ∈ cs) :
    ∃ (ys : List I) (y : I → K), ys.Sublist cs ∧ ys.length ≤ 2 * rs.length ∧
      Channel rs ys p y (rebuild (ratios W q) y) φ C ∧
      utility rs cs p q W f ≤ utility rs ys p y (rebuild (ratios W q) y) f ∧
      (utility rs cs p q W f = utility rs ys p y (rebuild (ratios W q) y) f → j ∈ ys) := by
  let g := fun t => dot rs p (fun i => f (ratios W q i t))
  obtain ⟨ys,y,t,cap⟩ := compress g j (covered strict (normalize ch)) nd ch.observed
  have old : utility rs cs p q W f = dot cs q g :=
    link rs cs p q (fun i u => f (ratios W q i u))
  have new : utility rs ys p y (rebuild (ratios W q) y) f = dot ys y g := by
    change dot rs p (fun i => dot ys y (fun u => f (ratios (rebuild (ratios W q) y) y i u))) = _
    rw [link rs ys p y (fun i u => f (ratios (rebuild (ratios W q) y) y i u))]
    apply replaceOn (fun _ _ => rfl)
    intro u hu
    exact replaceOn (fun _ _ => rfl) (fun i _ =>
      congrArg f (restored (ratios W q) (t.positive u hu) i))
  refine ⟨ys,y,t.subset,?_,restoreOutput ch t.subset t.positive t.eq,?_,?_⟩
  · simp only [tests,List.length_append,List.length_map] at cap
    omega
  · rw [old,new]
    exact t.gain
  · rw [old,new]
    exact fun e => t.tie e hj

#print axioms covered
#print axioms restoreOutput
#print axioms outputCompression

end SparseLaw
