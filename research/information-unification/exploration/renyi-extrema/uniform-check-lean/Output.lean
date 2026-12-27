import Input
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I R : Type}
variable {rs : List R} {cs : List I} {p : R → K} {a q : I → K}
  {r : R → I → K} {φ : K → K} {b : Nat} {B : K}

/-- The output probabilities are fixed in the row reduction. -/
structure Stochastic (rs : List R) (cs : List I) (q : I → K) (r : R → I → K) : Prop where
  mass : dot cs q (fun _ => 1) = 1
  norm : ∀ i ∈ rs, dot cs q (r i) = 1

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Stochastic.restrict {ys : List R}
    (st : Stochastic rs cs q r) (sub : ys.Sublist rs) : Stochastic ys cs q r :=
  ⟨st.mass,fun i hi => st.norm i (sub.subset hi)⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem autoMass (st : Stochastic rs cs q r)
    (eq : ∀ j ∈ cs, dot rs p (fun i => r i j) = 1) :
    dot rs p (fun _ => 1) = 1 := by
  calc
    dot rs p (fun _ => 1) = dot rs p (fun i => dot cs q (r i)) :=
      replaceOn (fun _ _ => rfl) (fun i hi => (st.norm i hi).symm)
    _ = dot cs q (fun j => dot rs p (fun i => r i j)) := link rs cs p q r
    _ = dot cs q (fun _ => 1) := replaceOn (fun _ _ => rfl) eq
    _ = 1 := st.mass

theorem detectable (st : Stochastic rs cs q r)
    (nn : ∀ i ∈ rs, ∀ j ∈ cs, 0 ≤ r i j) :
    Seen cs rs (fun j i => r i j) := by
  refine ⟨nn,?_⟩
  intro i hi
  apply Classical.byContradiction
  intro hn
  have z : ∀ j ∈ cs, r i j = 0 := by
    intro j hj
    have := nn i hi j hj
    have : ¬ 0 < r i j := fun h => hn ⟨j,hj,h⟩
    grind
  have e := st.norm i hi
  rw [zeroRight q z] at e
  grind

/-- This witness retains the original ratios, output probabilities and
scales. The positive input weights can change. -/
def RowWitness (rs : List R) (cs : List I) (a q : I → K)
    (r : R → I → K) (φ : K → K) (B : K) (i : R) : Prop :=
  ∃ (ys : List R) (y : R → K), i ∈ ys ∧ ys.Sublist rs ∧ ys.length ≤ cs.length ∧
     Stochastic ys cs q r ∧ Balanced ys cs y a r φ ∧ moment ys cs y a r = B

/-- Any fixed-capacity upper bound on the same row problem with at most
as many active rows as outputs passes to unrestricted input alphabets.
No extra row for normalization is needed. -/
theorem rowReduction (w : Balanced rs cs p a r φ) (st : Stochastic rs cs q r)
    (nd : rs.Nodup)
    (narrow : ∀ (ys : List R) (y : R → K), ys.Sublist rs → ys.length ≤ cs.length →
      Stochastic ys cs q r → Balanced ys cs y a r φ → moment ys cs y a r ≤ B) :
    moment rs cs p a r ≤ B ∧
      (moment rs cs p a r = B → ∀ i ∈ rs, RowWitness rs cs a q r φ B i) := by
  let g := fun i => dot cs a (fun j => (r i j-1)*(r i j-1))
  let A := fun j i => r i j
  have restrict (ys : List R) (y : R → K) (sub : ys.Sublist rs)
      (pos : ∀ i ∈ ys, 0 < y i)
      (eq : ∀ j ∈ cs, dot ys y (A j) = dot rs p (A j)) : Balanced ys cs y a r φ := by
    have h : ∀ j ∈ cs, dot ys y (fun i => r i j) = 1 :=
      fun j hj => (eq j hj).trans (w.balance j hj)
    exact ⟨pos,w.col,fun i hi => w.nn i (sub.subset hi),autoMass (st.restrict sub) h,
      h,fun i hi => w.cost i (sub.subset hi)⟩
  have cmp (ys : List R) (y : R → K) (sub : ys.Sublist rs) (cap : ys.length ≤ cs.length)
      (pos : ∀ i ∈ ys, 0 < y i)
      (eq : ∀ j ∈ cs, dot ys y (A j) = dot rs p (A j)) :
      dot ys y g ≤ B :=
    narrow ys y sub cap (st.restrict sub) (restrict ys y sub pos eq)
  obtain ⟨le,tie⟩ := transfer (detectable st w.nn) nd w.row cmp
  refine ⟨le,?_⟩
  intro eq i hi
  obtain ⟨ys,y,hy,sub,cap,pos,k,val⟩ := tie eq i hi
  exact ⟨ys,y,hy,sub,cap,st.restrict sub,restrict ys y sub pos k,val⟩

theorem byOutputs (upper : Endpoint φ (b+1) B) (w : Balanced rs cs p a r φ)
    (st : Stochastic rs cs q r) (small : cs.length ≤ b) (nd : rs.Nodup) :
    moment rs cs p a r ≤ B ∧
      (moment rs cs p a r = B → ∀ i ∈ rs, RowWitness rs cs a q r φ B i) := by
  apply rowReduction w st nd
  intro ys y _ cap _ data
  exact smallBound upper data (by omega) small

#print axioms autoMass
#print axioms detectable
#print axioms rowReduction
#print axioms byOutputs

end SparseLaw
