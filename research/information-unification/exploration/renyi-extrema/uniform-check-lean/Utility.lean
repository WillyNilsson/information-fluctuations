import Lift
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I R : Type}
variable {rs : List R} {cs : List I} {p : R → K} {q : I → K}
  {W r : R → I → K} {φ : K → K} {C : K}

/-- Any finite separable objective in the likelihood ratio. -/
def utility (rs : List R) (cs : List I) (p : R → K) (q : I → K)
    (W : R → I → K) (f : K → K) : K :=
  dot rs p (fun i => dot cs q (fun j => f (ratios W q i j)))

def rebuild (r : R → I → K) (q : I → K) : R → I → K := fun i j => q j*r i j

theorem restored (r : R → I → K) {j : I} (pos : 0 < q j) (i : R) :
    ratios (rebuild r q) q i j = r i j := by
  apply rightCancel pos
  have e : ratios (rebuild r q) q i j * q j = q j*r i j :=
    Field.div_mul_cancel (by grind)
  rw [e]
  grind

theorem marginal (ch : Channel rs cs p q W φ C) {ys : List R} {y : R → K}
    (j : I) (hj : j ∈ cs)
    (balance : dot ys y (fun i => ratios W q i j) = 1) :
    dot ys y (fun i => W i j) = q j := by
  have pos := ch.observed j hj
  have h (i : R) (_ : i ∈ ys) : ratios W q i j*q j = W i j :=
    Field.div_mul_cancel (by grind)
  have e : dot ys y (fun i => ratios W q i j*q j) = dot ys y (fun i => W i j) :=
    replaceOn (fun _ _ => rfl) h
  rw [← e,← scaleRight,balance,Semiring.one_mul]

theorem assemble (w : Balanced rs cs p (scaled q C) r φ)
    (st : Stochastic rs cs q r) (pos : ∀ j ∈ cs, 0 < q j) (cp : 0 < C) :
    Channel rs cs p q (rebuild r q) φ C := by
  refine ⟨w.row,pos,?_,w.mass,?_,?_,cp,?_⟩
  · intro i hi j hj
    exact OrderedRing.mul_nonneg (Std.le_of_lt (pos j hj)) (w.nn i hi j hj)
  · intro i hi
    have e : dot cs (rebuild r q i) (fun _ => 1) = dot cs q (r i) := by
      unfold dot rebuild
      simp only [Semiring.mul_one]
    rw [e,st.norm i hi]
  · intro j hj
    have e : dot rs p (fun i => q j*r i j) =
        dot rs p (fun i => r i j) * q j := by
      rw [scaleRight]
      apply replaceOn (fun _ _ => rfl)
      intro i _
      grind
    unfold rebuild
    rw [e,w.balance j hj,Semiring.one_mul]
  · intro i hi
    have e : dot cs q (fun j => φ (ratios (rebuild r q) q i j)) = dot cs q (fun j => φ (r i j)) :=
      replaceOn (fun _ _ => rfl) (fun j hj => congrArg φ (restored r (pos j hj) i))
    rw [e,← byCap cs q _ (show C ≠ 0 by grind),w.cost i hi,Semiring.one_mul]

theorem inputCompression (ch : Channel rs cs p q W φ C) (nd : rs.Nodup)
    (f : K → K) {i : R} (hi : i ∈ rs) :
    ∃ (ys : List R) (y : R → K), ys.Sublist rs ∧ ys.length ≤ cs.length ∧
      Channel ys cs y q W φ C ∧ utility rs cs p q W f ≤ utility ys cs y q W f ∧
      (utility rs cs p q W f = utility ys cs y q W f → i ∈ ys) := by
  let g := fun a => dot cs q (fun j => f (ratios W q a j))
  have w := normalize ch
  have st := prob ch
  obtain ⟨ys,y,t,cap⟩ := compress g i (detectable st w.nn) nd w.row
  have eq (j : I) (hj : j ∈ cs) : dot ys y (fun a => ratios W q a j) = 1 :=
    (t.eq j hj).trans (w.balance j hj)
  refine ⟨ys,y,t.subset,cap,?_,t.gain,fun e => t.tie e hi⟩
  exact ⟨t.positive,ch.observed,fun a ha => ch.nn a (t.subset.subset ha),
    autoMass (st.restrict t.subset) eq,fun a ha => ch.norm a (t.subset.subset ha),
    fun j hj => marginal ch j hj (eq j hj),ch.cap,fun a ha => ch.kl a (t.subset.subset ha)⟩

#print axioms restored
#print axioms marginal
#print axioms assemble
#print axioms inputCompression

end SparseLaw
