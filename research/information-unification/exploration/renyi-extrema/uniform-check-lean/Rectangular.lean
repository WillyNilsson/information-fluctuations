import Channel
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I R : Type}
variable {rs : List R} {cs : List I} {p : R → K} {q : I → K}
  {W : R → I → K} {φ : K → K} {C B : K} {b : Nat}

def second (rs : List R) (cs : List I) (p : R → K) (q : I → K)
    (W : R → I → K) : K :=
  dot rs p (fun i => dot cs q (fun j => ratios W q i j * ratios W q i j))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem oneRow (x : I → K) (mass : dot cs q (fun _ => 1) = 1) (norm : dot cs q x = 1) :
    dot cs q (fun j => (x j-1)*(x j-1)) = dot cs q (fun j => x j*x j) - 1*1 := by
  let f := fun j => x j*x j
  have e : (fun j => (x j-1)*(x j-1)) = (fun j => (f j - 2*x j) - (-1)*1) := by
    funext j
    unfold f
    grind
  rw [e,right cs (-1) q (fun j => f j - 2*x j) (fun _ => 1),right cs 2 q f x,mass,norm]
  unfold f
  grind

/-- The score is the excess second likelihood moment divided by C. -/
theorem excess (ch : Channel rs cs p q W φ C) :
    moment rs cs p (scaled q C) (ratios W q) * C = second rs cs p q W - 1 := by
  let r := ratios W q
  let f := fun i => dot cs q (fun j => r i j * r i j)
  let g := fun i => dot cs (scaled q C) (fun j => (r i j-1)*(r i j-1))
  have cp := ch.cap
  have row (i : R) (hi : i ∈ rs) : g i * C = f i - 1*1 :=
    (byCap cs q _ (show C ≠ 0 by grind)).trans
      (oneRow (r i) (prob ch).mass ((prob ch).norm i hi))
  change dot rs p g * C = dot rs p f - 1
  have cmp : dot rs p (fun i => g i*C) = dot rs p (fun i => f i - 1*1) :=
    replaceOn (fun _ _ => rfl) row
  rw [scaleRight,cmp,right rs 1 p f (fun _ => 1),ch.prior]
  grind

theorem tieScore (ch : Channel rs cs p q W φ C)
    (val : second rs cs p q W - 1 = B*C) :
    moment rs cs p (scaled q C) (ratios W q) = B :=
  rightCancel ch.cap ((excess ch).trans val)

/-- Rectangular transfer in the paper. Once the limiting profile
coefficient is bounded in dimension b+1, the inequality holds at
every positive capacity with either alphabet of size at most b. -/
theorem rectangular (upper : Endpoint φ (b+1) B) (strict : StrictCost φ)
    (ch : Channel rs cs p q W φ C)
    (rows : rs.Nodup) (cols : cs.Nodup)
    (bound : rs.length ≤ b ∨ cs.length ≤ b) :
    second rs cs p q W - 1 ≤ B*C := by
  rw [← excess ch]
  have target : moment rs cs p (scaled q C) (ratios W q) ≤ B := by
    rcases bound with small | small
    · exact (byInputs upper (normalize ch) small cols strict).1
    · exact (byOutputs upper (normalize ch) (prob ch) small rows).1
  have h := OrderedRing.mul_nonneg (show 0 ≤ B - moment rs cs p (scaled q C) (ratios W q) by grind)
                                   (Std.le_of_lt ch.cap)
  grind

theorem inputTie (upper : Endpoint φ (b+1) B) (strict : StrictCost φ)
    (ch : Channel rs cs p q W φ C) (cols : cs.Nodup) (small : rs.length ≤ b)
    (val : second rs cs p q W - 1 = B*C) :
    ∀ j ∈ cs, (∃ i ∈ rs, ratios W q i j ≠ 1) →
      ColumnWitness rs cs p (ratios W q) φ B j :=
  (byInputs upper (normalize ch) small cols strict).2 (tieScore ch val)

theorem outputTie (upper : Endpoint φ (b+1) B)
    (ch : Channel rs cs p q W φ C) (rows : rs.Nodup) (small : cs.length ≤ b)
    (val : second rs cs p q W - 1 = B*C) :
    ∀ i ∈ rs, RowWitness rs cs (scaled q C) q (ratios W q) φ B i :=
  (byOutputs upper (normalize ch) (prob ch) small rows).2 (tieScore ch val)

#print axioms oneRow
#print axioms excess
#print axioms tieScore
#print axioms rectangular
#print axioms inputTie
#print axioms outputTie

end SparseLaw
