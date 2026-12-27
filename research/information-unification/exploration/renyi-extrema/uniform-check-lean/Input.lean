import Exact
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I R : Type}
variable {rs : List R} {cs : List I} {p : R → K} {a : I → K}
  {r : R → I → K} {φ : K → K} {b : Nat} {B : K}

/-- The two scalar hypotheses used to prune constant columns. -/
structure StrictCost (φ : K → K) : Prop where
  unit : φ 1 = 0
  strict : ∀ t, 0 ≤ t → t ≠ 1 → 0 < φ t

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem trim (x y : I → K) (f : I → Bool)
    (h : ∀ i ∈ cs, f i ≠ true → y i = 0) : dot (cs.filter f) x y = dot cs x y := by
  induction cs with
  | nil => simp
  | cons i cs ih =>
    have e := ih (fun a ha => h a (by simp [ha]))
    rw [List.filter_cons,cons]
    split
    · rw [cons,e]
    · rename_i hn
      rw [h i (by simp) hn,e]
      grind

/-- A maximizing sparse system for a retained column. All original input
weights and all ratios on the retained columns are unchanged. -/
def ColumnWitness (rs : List R) (cs : List I) (p : R → K)
    (r : R → I → K) (φ : K → K) (B : K) (i : I) : Prop :=
  ∃ (ys : List I) (y : I → K), i ∈ ys ∧ ys.Sublist cs ∧ ys.length ≤ rs.length ∧
     Balanced rs ys p y r φ ∧ moment rs ys p y r = B

theorem informative (upper : Endpoint φ (b+1) B) (w : Balanced rs cs p a r φ)
    (small : rs.length ≤ b) (nd : cs.Nodup)
    (s : Seen rs cs (fun i j => φ (r i j))) :
    moment rs cs p a r ≤ B ∧
      (moment rs cs p a r = B → ∀ i ∈ cs, ColumnWitness rs cs p r φ B i) := by
  let g := fun j => dot rs p (fun i => (r i j-1)*(r i j-1))
  have eval (ys : List I) (y : I → K) : moment rs ys p y r = dot ys y g :=
    link rs ys p y (fun i j => (r i j-1)*(r i j-1))
  have restrict (ys : List I) (y : I → K) (sub : ys.Sublist cs)
      (pos : ∀ j ∈ ys, 0 < y j)
      (eq : ∀ i ∈ rs, dot ys y (fun j => φ (r i j)) = dot cs a (fun j => φ (r i j))) :
      Balanced rs ys p y r φ :=
    ⟨w.row,pos,fun i hi j hj => w.nn i hi j (sub.subset hj),w.mass,
      fun j hj => w.balance j (sub.subset hj),fun i hi => (eq i hi).trans (w.cost i hi)⟩
  have cmp (ys : List I) (y : I → K) (sub : ys.Sublist cs) (cap : ys.length ≤ rs.length)
      (pos : ∀ j ∈ ys, 0 < y j)
      (eq : ∀ i ∈ rs, dot ys y (fun j => φ (r i j)) = dot cs a (fun j => φ (r i j))) :
      dot ys y g ≤ B := by
    rw [← eval ys y]
    exact smallBound upper (restrict ys y sub pos eq) (by omega) (by omega)
  obtain ⟨le,tie⟩ := transfer s nd w.col cmp
  rw [eval]
  refine ⟨le,?_⟩
  intro eq i hi
  obtain ⟨ys,y,hy,sub,cap,pos,k,val⟩ := tie eq i hi
  exact ⟨ys,y,hy,sub,cap,restrict ys y sub pos k,(eval ys y).trans val⟩

/-- Transfer in the input-limited case, with arbitrarily many outputs.
The witness guarantee on ties applies to every informative column. -/
theorem byInputs (upper : Endpoint φ (b+1) B) (w : Balanced rs cs p a r φ)
    (small : rs.length ≤ b) (nd : cs.Nodup) (cost : StrictCost φ) :
    moment rs cs p a r ≤ B ∧
      (moment rs cs p a r = B → ∀ j ∈ cs, (∃ i ∈ rs, r i j ≠ 1) →
        ColumnWitness rs cs p r φ B j) := by
  classical
  let f := fun j => decide (∃ i ∈ rs, r i j ≠ 1)
  let js := cs.filter f
  have sub : js.Sublist cs := List.filter_sublist
  have silent (j : I) (hn : f j ≠ true) (i : R) (hi : i ∈ rs) : r i j = 1 := by
    apply Classical.byContradiction
    intro ne
    exact hn (decide_eq_true (show ∃ i ∈ rs, r i j ≠ 1 from ⟨i,hi,ne⟩))
  have charge (i : R) (hi : i ∈ rs) : dot js a (fun j => φ (r i j)) = 1 := by
    rw [show js = cs.filter f from rfl, trim a _ f]
    · exact w.cost i hi
    · intro j _ hn
      rw [silent j hn i hi,cost.unit]
  have w' : Balanced rs js p a r φ :=
    ⟨w.row,fun j h => w.col j (sub.subset h),fun i hi j hj => w.nn i hi j (sub.subset hj),
     w.mass,fun j hj => w.balance j (sub.subset hj),charge⟩
  have seen : Seen rs js (fun i j => φ (r i j)) := by
    constructor
    · intro j hj i hi
      by_cases unit : r i j = 1
      · rw [unit,cost.unit]
        exact Std.le_refl _
      · exact Std.le_of_lt (cost.strict _ (w'.nn i hi j hj) unit)
    · intro j hj
      have ex : ∃ i ∈ rs, r i j ≠ 1 := of_decide_eq_true (List.mem_filter.mp hj).2
      obtain ⟨i,hi,ne⟩ := ex
      exact ⟨i,hi,cost.strict _ (w'.nn i hi j hj) ne⟩
  have val : moment rs js p a r = moment rs cs p a r := by
    apply replaceOn (fun _ _ => rfl)
    intro i hi
    apply trim
    intro j _ hn
    rw [silent j hn i hi]
    grind
  obtain ⟨le,tie⟩ := informative upper w' small (nd.sublist sub) seen
  rw [← val]
  refine ⟨le,?_⟩
  intro eq j hj info
  have hj' : j ∈ js := List.mem_filter.mpr ⟨hj,decide_eq_true info⟩
  obtain ⟨ys,y,hy,st,cap,law,scoreEq⟩ := tie eq j hj'
  exact ⟨ys,y,hy,st.trans sub,cap,law,scoreEq⟩

#print axioms trim
#print axioms informative
#print axioms byInputs

end SparseLaw
