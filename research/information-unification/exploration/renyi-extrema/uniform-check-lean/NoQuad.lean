import Cubic
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R I : Type}
variable {rs : List R} {xs : List I} {p s : R → K} {a : I → K}
  {A P : R → I → K} {owner : I → Option R} {V : K}

/-- A square family with an unowned column misses a row as owner. -/
theorem missingOwner (nr : rs.Nodup) (sq : xs.length = rs.length)
    {j : I} (hj : j ∈ xs) (nonej : owner j = none) :
    ∃ b ∈ rs, ∀ i ∈ xs, owner i ≠ some b := by
  classical
  apply Classical.byContradiction
  intro bad
  let ys := xs.erase j
  have sub : rs ⊆ ys.filterMap owner := by
    intro b hb
    apply Classical.byContradiction
    intro miss
    refine bad ⟨b,hb,?_⟩
    intro i hi he
    have ne : i ≠ j := by intro e; subst i; simp [nonej] at he
    exact miss (List.mem_filterMap.mpr ⟨i,(List.mem_erase_of_ne ne).mpr hi,he⟩)
  have := nr.length_le_of_subset sub
  have := List.length_filterMap_le owner ys
  have : ys.length = xs.length-1 := List.length_erase_of_mem hj
  have := List.length_pos_of_mem hj
  omega

/-- Two rows with equal weighted sums and pointwise domination agree
in every column when every scale is positive. -/
theorem sameRow {x y : I → K} (pos : ∀ i ∈ xs, 0 < a i)
    (eq : dot xs a x = dot xs a y) (le : ∀ i ∈ xs, x i ≤ y i) :
    ∀ i ∈ xs, x i = y i := by
  intro i hi
  apply Classical.byContradiction
  intro bad
  have nn (j : I) (hj : j ∈ xs) : 0 ≤ a j * (y j-1*x j) := by
    have := pos j hj
    have := le j hj
    exact OrderedRing.mul_nonneg (by grind) (by grind)
  have lt := OrderedRing.mul_pos (pos i hi) (show 0 < y i-1*x i by have := le i hi; grind)
  have := ellStrict (x:=a) (y:=fun j => y j-1*x j) nn hi lt
  rw [right,eq] at this
  grind

/-- Data from dual and first variations in an unsigned full basis.
Columns labelled none are quadratic. Each ordinary column has one
owner. Its scalar low maximum dominates lows on all other rows, and
dominates a high at multiplier two strictly. -/
structure Unsigned (rs : List R) (xs : List I) (p s : R → K) (a : I → K)
    (A P : R → I → K) (owner : I → Option R) (V : K) : Prop where
  mass : ∀ r ∈ rs, 0 < p r
  lo : ∀ r ∈ rs, 2 ≤ s r
  pos : ∀ j ∈ xs, 0 < a j
  unit : ∀ r ∈ rs, dot xs a (A r) = 1
  val : ∀ r ∈ rs, dot xs a (P r) = V
  cubic : Cubic rs p s
  quad : ∀ j ∈ xs, owner j = none → ∃ v : R → K,
    (∃ i ∈ rs, v i ≠ 0) ∧ dot rs p v = 0 ∧ dot rs p (fun i => (s i-2)*(v i*v i)) = 0 ∧
    ∀ i ∈ rs, A i j = v i*v i ∧ P i j = 2*(v i*v i)
  low : ∀ j ∈ xs, owner j ≠ none → ∀ b ∈ rs, owner j ≠ some b →
    ∀ r ∈ rs, s r = 2 →
    (P r j-s b*A r j ≤ P b j-s b*A b j) ∧
    (owner j = some r → P r j-s b*A r j < P b j-s b*A b j)
  unique : ∀ j ∈ xs, owner j ≠ none → ∀ r ∈ rs, ∀ b ∈ rs, s r = s b →
    owner j ≠ some r → owner j ≠ some b → A r j = A b j

/-- A missing owner forces every unsigned s=2 row to be low everywhere. -/
theorem Unsigned.nolarge (h : Unsigned rs xs p s a A P owner V)
    {b : R} (hb : b ∈ rs) (miss : ∀ j ∈ xs, owner j ≠ some b)
    {r : R} (hr : r ∈ rs) (sr : s r = 2) :
    ∀ j ∈ xs, owner j ≠ some r := by
  let f := fun u j => P u j-s b*A u j
  have ev (u : R) (hu : u ∈ rs) : dot xs a (f u) = V - s b*1 := by
    unfold f
    rw [right,h.unit u hu,h.val u hu]
  have dom (j : I) (hj : j ∈ xs) : f r j ≤ f b j := by
    by_cases q : owner j = none
    · obtain ⟨v,_,_,e,dat⟩ := h.quad j hj q
      have z := onZeroOfContact h.mass h.lo e
      unfold f
      rw [(dat r hr).1,(dat b hb).1,(dat r hr).2,(dat b hb).2]
      by_cases sb : s b = 2
      · rw [sb]; grind
      · rw [z b hb sb]
        have sq : 0 ≤ v r*v r := by
          by_cases vr : 0 ≤ v r
          · exact OrderedRing.mul_nonneg vr vr
          · have vr : 0 ≤ -v r := by grind
            have := OrderedRing.mul_nonneg vr vr
            grind
        have := OrderedRing.mul_nonneg (show 0 ≤ s b-2 by have := h.lo b hb; grind) sq
        grind
    · exact (h.low j hj q b hb (miss j hj) r hr sr).1
  have equal := sameRow h.pos ((ev r hr).trans (ev b hb).symm) dom
  intro j hj large
  have ne : owner j ≠ none := by rw [large]; simp
  have lt := (h.low j hj ne b hb (miss j hj) r hr sr).2 large
  have he := equal j hj
  unfold f at he
  grind

/-- No unsigned full basis can contain even one quadratic column. -/
theorem Unsigned.noQuadratic (h : Unsigned rs xs p s a A P owner V)
    (u : Free rs xs A) (nd : xs.Nodup) (nr : rs.Nodup) (sq : xs.length = rs.length) :
    ∀ j ∈ xs, owner j ≠ none := by
  intro j hj nonej
  obtain ⟨b,hb,miss⟩ := missingOwner nr sq hj nonej
  obtain ⟨v,nz,mv,ev,_⟩ := h.quad j hj nonej
  have on := onZeroOfContact h.mass h.lo ev
  obtain ⟨x,hx,y,hy,ne,vx,vy⟩ := twoCoordinates nr h.mass mv nz
  have sx : s x = 2 := Classical.byContradiction (fun e => vx (on x hx e))
  have sy : s y = 2 := Classical.byContradiction (fun e => vy (on y hy e))
  apply ne
  apply u.separate nd sq hx hy
  intro k hk
  by_cases q : owner k = none
  · obtain ⟨w,_,mw,ew,dat⟩ := h.quad k hk q
    rw [(dat x hx).1,(dat y hy).1]
    exact h.cubic.squares nr h.mass (onZeroOfContact h.mass h.lo ew) mw hx hy ne sx sy
  · exact h.unique k hk q x hx y hy (sx.trans sy.symm)
      (h.nolarge hb miss hx sx k hk) (h.nolarge hb miss hy sy k hk)

#print axioms missingOwner
#print axioms sameRow
#print axioms Unsigned.nolarge
#print axioms Unsigned.noQuadratic
end SparseLaw
