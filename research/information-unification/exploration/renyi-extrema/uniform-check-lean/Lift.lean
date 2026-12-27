import Group
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I R : Type}
attribute [local instance] Lean.Grind.Semiring.natCast
variable {rs : List R} {cs : List I} {p : R → K} {q : I → K}
  {W r : R → I → K} {φ : K → K} {C B H L T : K} {b : Nat}

theorem allGroups (nd : rs.Nodup) (lt : L < H) (unit : (1:K) ≠ H) (hφ : φ 1 = 0)
    (gap : φ L < φ H) (len : rs.length = b)
    (total : T = φ H + ((b:K)-1)*φ L)
    (kind : ∀ j ∈ cs, (∀ i ∈ rs, r i j = 1) ∨ Axis rs (fun i => r i j) H L)
    (kl : ∀ i ∈ rs, dot cs q (fun j => φ (r i j)) = C) :
    ∀ i ∈ rs, group cs q (r i) H * T = C := by
  let z := fun j => group rs (fun _ => 1) (fun u => r u j) H
  let m := fun u => group cs q (r u) H
  let d := φ H - φ L
  have pos : 0 < d := by unfold d; grind
  have linear (i : R) (hi : i ∈ rs) :
      C = φ L * dot cs q z + d * m i := by
    let u := fun j => hit (r i j) H
    change C = φ L * dot cs q z + d * dot cs q u
    rw [← affine]
    exact (kl i hi).symm.trans (replaceOn (fun _ _ => rfl)
      (fun j hj => splitCost nd (show L ≠ H by grind) unit hφ (kind j hj) hi))
  intro i hi
  have each (j : R) (hj : j ∈ rs) : m j = m i := by
    have e₁ := linear j hj
    have e₂ := linear i hi
    apply rightCancel pos
    grind
  have sum : dot cs q z = (b:K)*m i := by
    calc
      _ = dot rs (fun _ => 1) m :=
        (link rs cs (fun _ => 1) q (fun i j => hit (r i j) H)).symm
      _ = dot rs (fun _ => 1) (fun _ => m i) := replaceOn (fun _ _ => rfl) each
      _ = _ := by rw [equal,len]
  have e := linear i hi
  rw [sum] at e
  unfold d at e
  change m i*T = C
  rw [total]
  grind

/-- After merging all output copies with the same informative posterior,
each group's probability times T equals C. -/
theorem equalOutputGroups (upper : Endpoint φ (b+1) B) (strict : StrictCost φ)
    (mx : MaxShape φ b B H L T) (ch : Channel rs cs p q W φ C)
    (rows : rs.Nodup) (cols : cs.Nodup) (small : rs.length ≤ b)
    (lt : L < H) (unit : (1:K) ≠ H) (gap : φ L < φ H)
    (total : T = φ H + ((b:K)-1)*φ L)
    (val : second rs cs p q W - 1 = B*C) :
    ∀ i ∈ rs, group cs q (ratios W q i) H * T = C := by
  obtain ⟨len,_,shape⟩ := inputShape upper strict mx ch cols small val
  exact allGroups rows lt unit strict.unit gap len total shape ch.kl

theorem colMass {x : R → K}
    (prior : dot rs p (fun _ => 1) = 1) (avg : dot rs p x = 1)
    (lt : L < H) (mix : H-L = (b:K)*(1-L))
    (kind : ∀ i ∈ rs, x i = H ∨ x i = L) :
    group rs p x H * (b:K) = 1 := by
  let d := H-L
  let m := group rs p x H
  have pos : 0 < d := by unfold d; grind
  have linear : 1 = L * dot rs p (fun _ => 1) + d*m := by
    change 1 = L * dot rs p (fun _ => 1) + d*dot rs p (fun i => hit (x i) H)
    rw [← affine,← avg]
    apply replaceOn (fun _ _ => rfl)
    intro i hi
    unfold d
    rcases kind i hi with a | a
    · rw [a,yes]
      grind
    · rw [a,no (show L ≠ H by grind)]
      grind
  rw [prior] at linear
  change m * (b:K) = 1
  apply rightCancel pos
  have e : d = (b:K)*(1-L) := mix
  have gain : d*m=1-L := by grind
  have aux : d*m*(b:K) = (1-L)*(b:K) := congrArg (fun t => t*(b:K)) gain
  grind

/-- If the output alphabet is the limiting one, equality fixes C.
The group of all input rows high in a given column has mass 1/b. -/
theorem equalInputGroups (upper : Endpoint φ (b+1) B)
    (mx : MaxShape φ b B H L T) (ch : Channel rs cs p q W φ C)
    (rows : rs.Nodup) (small : cs.length ≤ b)
    (lt : L < H) (mix : H-L = (b:K)*(1-L))
    (val : second rs cs p q W - 1 = B*C) :
    T = (b:K)*C ∧ ∀ j ∈ cs, group rs p (fun i => ratios W q i j) H * (b:K) = 1 := by
  obtain ⟨len,sca,shape⟩ := outputShape upper mx ch rows small val
  have total := averaged (prob ch).mass sca
  rw [len] at total
  refine ⟨total,?_⟩
  intro j hj
  exact colMass ch.prior ((normalize ch).balance j hj) lt mix (fun i hi => (shape i hi).choice hj)

#print axioms allGroups
#print axioms equalOutputGroups
#print axioms colMass
#print axioms equalInputGroups

end SparseLaw
