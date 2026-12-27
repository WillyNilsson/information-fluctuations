import Weak
open Lean.Grind
namespace UniformShift
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}
attribute [local instance] Lean.Grind.Semiring.natCast
variable {d : Model R K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
private theorem perm {rs ts : List R} (p f : R → K) (hp : List.Perm rs ts) :
    E rs p f = E ts p f := by
  induction hp with
  | nil => rfl
  | cons i _ ih =>
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
  | swap i j rs =>
    simp only [E,List.map_cons,List.sum_cons]
    grind
  | trans _ _ left right => exact left.trans right

private theorem join (rs ts : List R) (p f : R → K) :
    E (rs++ts) p f = E rs p f+E ts p f := by
  induction rs with
  | nil => simp [E]; grind
  | cons i rs ih =>
    simp only [E,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢
    grind

/-- All rows in the group have the same price P, which may also contain
contributions from removed rows. This column costs at most one unit. -/
theorem one_column (rs : List R) {p : K} (pos : 0 < p) (large : E rs d.m d.Δ ≤ p)
    (same : ∀ i ∈ rs, d.P i=p) : E rs d.m (fun i => d.Δ i/d.P i) ≤ 1 := by
  have aux (ts : List R) (sub : ∀ i ∈ ts, i ∈ rs) :
      p*E ts d.m (fun i => d.Δ i/d.P i) = E ts d.m d.Δ := by
    induction ts with
    | nil => simp [E]; grind
    | cons i ts ih =>
      have h := ih (fun j hj => sub j (by simp [hj]))
      have ep : d.Δ i/d.P i*p = d.Δ i := by
        rw [same i (sub i (by simp))]
        exact Field.div_mul_cancel (by grind)
      have := congrArg (fun y => d.m i*y) ep
      simp only [E,List.map_cons,List.sum_cons] at h ⊢
      grind
  apply le_cancel pos
  rw [aux rs (fun _ hi => hi)]
  grind

/-- No ordering of the retained rows by column is imposed. -/
theorem grouped (groups : List (List R))
    (cover : List.Perm d.M groups.flatten)
    (gap : ∀ i ∈ d.M, 0 < d.Δ i)
    (column : ∀ rs ∈ groups, ∃ p, 0 < p ∧ E rs d.m d.Δ ≤ p ∧ ∀ i ∈ rs, d.P i = p)
    (cap : (groups.length:K) ≤ d.k+d.j) : Count d := by
  have aux (gs : List (List R)) (sub : ∀ rs ∈ gs, rs ∈ groups) :
      E gs.flatten d.m (fun i => d.Δ i/d.P i) ≤ (gs.length:K) := by
    induction gs with
    | nil => simp only [List.flatten_nil,E,List.map_nil,List.sum_nil,List.length_nil,
        Semiring.natCast_zero]; grind
    | cons rs gs ih =>
      obtain ⟨p,hp,h,same⟩ := column rs (sub rs (by simp))
      have one := one_column rs hp h same
      have tail := ih (fun t ht => sub t (by simp [ht]))
      rw [List.flatten_cons,join,List.length_cons,Semiring.natCast_succ]
      grind
  constructor
  · intro i hi
    have mem : i ∈ groups.flatten := cover.mem_iff.mp hi
    obtain ⟨rs,hg,hr⟩ := List.mem_flatten.mp mem
    obtain ⟨p,hp,_,same⟩ := column rs hg
    exact ⟨gap i hi,by rw [same i hr]; exact hp⟩
  · unfold Model.count
    rw [perm d.m _ cover]
    have := aux groups (fun _ hi => hi)
    grind

/-- The singleton-high case gives an exact count with no positive-mass
hypothesis beyond the price and gap equations. -/
theorem singleton_count (pos : ∀ i ∈ d.M, 0 < d.P i)
    (single : ∀ i ∈ d.M, d.P i = d.m i*d.Δ i) : d.count=(d.M.length:K) := by
  have aux (rs : List R) (sub : ∀ i ∈ rs, i ∈ d.M) :
      E rs d.m (fun i => d.Δ i/d.P i) = (rs.length:K) := by
    induction rs with
    | nil => simp only [List.length_nil,Semiring.natCast_zero,E,List.map_nil,List.sum_nil]
    | cons i rs ih =>
      have hi := sub i (by simp)
      have h := ih (fun j hj => sub j (by simp [hj]))
      have eq : d.m i*(d.Δ i/d.P i)=1 := by
        apply cancel (pos i hi)
        have hp : d.Δ i/d.P i*d.P i = d.Δ i := Field.div_mul_cancel (by have := pos i hi; grind)
        have := congrArg (fun y => d.m i*y) hp
        have := single i hi
        grind
      simp only [List.length_cons,Semiring.natCast_succ,E,List.map_cons,List.sum_cons] at h ⊢
      grind
  exact aux d.M (fun _ hi => hi)

#print axioms one_column
#print axioms grouped
#print axioms singleton_count
end UniformShift
