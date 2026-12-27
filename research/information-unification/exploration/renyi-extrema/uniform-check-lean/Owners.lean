import NoQuad
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R I : Type}
variable {rs : List R} {xs : List I} {s : R → K} {a : I → K}
  {A P : R → I → K} {owner : I → R} {V : K}

/-- Two equal-value contacts cannot have different positive prices when
the weighted-low expression decreases, the high expression multiplied
by the squared price increases after shifting, and one lies below the
threshold. x and y are the squared prices, u and v the shifted values. -/
theorem onePrice {x y u v : K} (py : 0 < y) (hu : u ≤ 0)
    (lt : x < y → v < u ∧ x*u < y*v)
    (gt : y < x → u < v ∧ y*v < x*u) : x = y := by
  by_cases small : x < y
  · obtain ⟨le,hi⟩ := lt small
    have := OrderedRing.mul_pos py (show 0 < u-v by grind)
    have := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ -u by grind)
    grind
  by_cases big : y < x
  · obtain ⟨le,hi⟩ := gt big
    have := OrderedRing.mul_pos py (show 0 < v-u by grind)
    have := OrderedRing.mul_nonneg (show 0 ≤ x-y by grind) (show 0 ≤ -u by grind)
    grind
  grind

/-- Equalities in the dual and in the mass variation have one contact on
every row. The scalar hypotheses are the low maximum, and uniqueness of
any owner with a positive high gain after subtracting another row's cost
multiplier. The comparison with a missing row forces that positivity. -/
theorem allOwners (nd : xs.Nodup) (sq : xs.length = rs.length)
    (pos : ∀ i ∈ xs, 0 < a i) (unit : ∀ r ∈ rs, dot xs a (A r) = 1)
    (val : ∀ r ∈ rs, dot xs a (P r) = V)
    (inside : ∀ i ∈ xs, owner i ∈ rs)
    (low : ∀ j ∈ xs, ∀ b ∈ rs, owner j ≠ b →
      0 < P b j - s b*A b j ∧
        ∀ r ∈ rs, owner j ≠ r → P r j-s b*A r j ≤ P b j-s b*A b j)
    (unique : ∀ i ∈ xs, ∀ b ∈ rs, 0 < P (owner i) i-s b*A (owner i) i →
      ∀ j ∈ xs, owner i = owner j → i = j) :
    ∀ b ∈ rs, ∃ i ∈ xs, owner i = b := by
  classical
  intro b hb
  apply Classical.byContradiction
  intro missing
  have miss (i : I) (hi : i ∈ xs) : owner i ≠ b := fun e => missing ⟨i,hi,e⟩
  let f := fun u j => P u j-s b*A u j
  have ev (u : R) (hu : u ∈ rs) : dot xs a (f u) = V - s b*1 := by
    unfold f
    rw [right,unit u hu,val u hu]
  have strong (i : I) (hi : i ∈ xs) : ∃ k ∈ xs, owner k = owner i ∧ 0 < f (owner i) k := by
    apply Classical.byContradiction
    intro bad
    have dom (j : I) (hj : j ∈ xs) : f (owner i) j ≤ f b j := by
      by_cases eq : owner j = owner i
      · have neg : ¬ 0 < f (owner i) j := fun e => bad ⟨j,hj,eq,e⟩
        have pb : 0 < f b j := (low j hj b hb (miss j hj)).1
        grind
      · exact (low j hj b hb (miss j hj)).2 _ (inside i hi) eq
    have he := sameRow pos ((ev _ (inside i hi)).trans (ev b hb).symm) dom i hi
    have pb : 0 < f b i := (low i hi b hb (miss i hi)).1
    exact bad ⟨i,hi,rfl,by rw [he]; exact pb⟩
  have inj (i : I) (hi : i ∈ xs) (j : I) (hj : j ∈ xs) (eq : owner i = owner j) : i = j := by
    obtain ⟨k,hk,ki,pp⟩ := strong i hi
    rw [← ki] at pp
    have once := unique k hk b hb pp
    exact (once i hi ki).symm.trans (once j hj (ki.trans eq))
  have mapped : (xs.map owner).Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro i j hi hj ne eq
    exact ne (inj i hi j hj eq)
  have incl : xs.map owner ⊆ rs.erase b := by
    intro r hr
    obtain ⟨i,hi,e⟩ := List.mem_map.mp hr
    subst r
    exact (List.mem_erase_of_ne (miss i hi)).mpr (inside i hi)
  have len := mapped.length_le_of_subset incl
  rw [List.length_map,List.length_erase_of_mem hb] at len
  have := List.length_pos_of_mem hb
  omega

#print axioms onePrice
#print axioms allOwners
end SparseLaw
