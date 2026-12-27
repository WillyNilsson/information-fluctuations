import Twice
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I R : Type}
variable {rs : List R} {cs : List I} {p : R → K} {q : I → K}
  {W : R → I → K} {φ : K → K} {C t : K}

def addOne (cs : List I) := none :: cs.map some
def eraseProb (q : I → K) (t : K) : Option I → K
  | none => 1-t
  | some i => t*q i

def extend (r : R → I → K) (i : R) : Option I → K
  | none => 1
  | some j => r i j

theorem distinct (nd : cs.Nodup) : (addOne cs).Nodup := by
  have aux : (cs.map some).Nodup := by
    induction cs with
    | nil => simp
    | cons j cs ih =>
      have d := List.nodup_cons.mp nd
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih d.2⟩
      intro h
      obtain ⟨i,hi,e⟩ := List.mem_map.mp h
      exact d.1 ((Option.some.inj e) ▸ hi)
  exact List.nodup_cons.mpr ⟨by simp,aux⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem splitDot (cs : List I) (q : I → K) (t : K) (f : Option I → K) :
    dot (addOne cs) (eraseProb q t) f =
       (1-t)*f none + t*dot cs q (fun j => f (some j)) := by
  unfold addOne
  rw [cons]
  have e : dot (cs.map some) (eraseProb q t) f = t*dot cs q (fun j => f (some j)) := by
    induction cs with
    | nil => simp [dot]; grind
    | cons j cs ih =>
      rw [List.map_cons,cons,cons,ih]
      change t*q j*f (some j) + _ = _
      grind
  rw [e]
  rfl

theorem positive (ch : Channel rs cs p q W φ C) (ht : 0 < t) (lt : t < 1) :
    ∀ j ∈ addOne cs, 0 < eraseProb q t j := by
  intro j hj
  simp only [addOne,List.mem_cons,List.mem_map] at hj
  rcases hj with rfl | ⟨i,hi,rfl⟩
  · change 0 < 1 - t
    grind
  · exact OrderedRing.mul_pos ht (ch.observed i hi)

/-- Scaling all informative probabilities by t and adjoining the silent
column gives a channel with the same prior and active row cost t*C. -/
theorem erasure (ch : Channel rs cs p q W φ C) (unit : φ 1 = 0)
    (ht : 0 < t) (lt : t < 1) :
    Channel rs (addOne cs) p (eraseProb q t)
      (rebuild (extend (ratios W q)) (eraseProb q t)) φ (t*C) := by
  have w := normalize ch
  have st := prob ch
  have tp := OrderedRing.mul_pos ht ch.cap
  have pos := positive ch ht lt
  have st' : Stochastic rs (addOne cs) (eraseProb q t) (extend (ratios W q)) := by
    constructor
    · rw [splitDot,st.mass]
      grind
    · intro i hi
      rw [splitDot]
      change (1-t)*1 + t*dot cs q (ratios W q i) = 1
      rw [st.norm i hi]
      grind
  apply assemble _ st' pos tp
  refine ⟨ch.active,fun j hj => divpos (pos j hj) tp,?_,ch.prior,?_,?_⟩
  · intro i hi j hj
    simp only [addOne,List.mem_cons,List.mem_map] at hj
    rcases hj with rfl | ⟨a,ha,rfl⟩
    · change (0:K) ≤ 1
      grind
    · exact w.nn i hi a ha
  · intro j hj
    simp only [addOne,List.mem_cons,List.mem_map] at hj
    rcases hj with rfl | ⟨a,ha,rfl⟩
    · exact ch.prior
    · exact w.balance a ha
  · intro i hi
    apply rightCancel tp
    rw [byCap _ _ _ (show t*C ≠ 0 by grind),Semiring.one_mul,splitDot]
    change (1-t)*φ 1 + t*dot cs q (fun j => φ (ratios W q i j)) = _
    rw [unit,ch.kl i hi]
    grind

theorem erasedScore (ch : Channel rs cs p q W φ C)
    (ht : 0 < t) (lt : t < 1) (f : K → K) :
    utility rs (addOne cs) p (eraseProb q t)
      (rebuild (extend (ratios W q)) (eraseProb q t)) f =
        (1-t)*f 1+t*utility rs cs p q W f := by
  let r := extend (ratios W q)
  let a := eraseProb q t
  let g := fun i => dot cs q (fun j => f (ratios W q i j))
  have eq (i : R) (_ : i ∈ rs) :
      dot (addOne cs) a (fun j => f (ratios (rebuild r a) a i j)) = (1-t)*f 1 * 1 + t*g i := by
    calc
      _ = dot (addOne cs) a (fun j => f (r i j)) :=
        replaceOn (fun _ _ => rfl) (fun j hj =>
          congrArg f (restored r (positive ch ht lt j hj) i))
      _ = _ := by
        unfold a
        rw [splitDot,Semiring.mul_one]
        rfl
  change dot rs p (fun i => dot (addOne cs) a (fun j => f (ratios (rebuild r a) a i j))) = _
  have aux : dot rs p (fun i => dot (addOne cs) a (fun j => f (ratios (rebuild r a) a i j))) =
      dot rs p (fun i => (1-t)*f 1 * 1 + t*g i) :=
    replaceOn (fun _ _ => rfl) eq
  rw [aux,affine rs p (fun _ => 1) g,ch.prior,Semiring.mul_one]
  rfl

#print axioms distinct
#print axioms splitDot
#print axioms positive
#print axioms erasure
#print axioms erasedScore

end SparseLaw
