import Rectangular
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I R : Type}
attribute [local instance] Lean.Grind.Semiring.natCast

/-- Exactly one designated high, and the same low elsewhere. -/
def Axis (xs : List I) (f : I → K) (H L : K) : Prop :=
  ∃ i ∈ xs, f i = H ∧ ∀ j ∈ xs, j ≠ i → f j = L

/-- Permutation data in a maximizing b by b profile.
Reciprocal formulas are written without division. -/
structure Pattern (rs : List R) (cs : List I) (p : R → K) (a : I → K)
    (r : R → I → K) (b : Nat) (H L T : K) : Prop where
  rows : rs.length = b
  cols : cs.length = b
  prior : ∀ i ∈ rs, p i*(b:K) = 1
  scales : ∀ j ∈ cs, a j*T = 1
  onRow : ∀ i ∈ rs, Axis cs (r i) H L
  onCol : ∀ j ∈ cs, Axis rs (fun i => r i j) H L

/-- Restricted equality input from the limiting profile classification.
It is only needed on profiles with at most b active input rows. -/
def MaxShape (φ : K → K) (b : Nat) (B H L T : K) : Prop :=
  ∀ M : Dimension.Profile K, M.ExactAt φ (b+1) → M.rows.length ≤ b →
    2 + M.gain (fun t => (t-1)*(t-1)-2*φ t) = B →
    Pattern M.rows M.cols M.p M.scale M.r b H L T

variable {rs : List R} {cs : List I} {p : R → K} {q : I → K}
  {W r : R → I → K} {φ : K → K} {C B H L T : K} {b : Nat}

theorem ColumnWitness.shape {i : I} (w : ColumnWitness rs cs p r φ B i)
    (mx : MaxShape φ b B H L T) (small : rs.length ≤ b) :
    rs.length = b ∧ (∀ j ∈ rs, p j*(b:K) = 1) ∧ Axis rs (fun j => r j i) H L := by
  obtain ⟨ys,y,hy,_,cap,h,val⟩ := w
  have pat := mx (embed b rs ys p y r) (valid h (by omega) (by omega)) small ((score b h).trans val)
  exact ⟨pat.rows,pat.prior,pat.onCol i hy⟩

theorem RowWitness.shape {i : R} {a : I → K} (w : RowWitness rs cs a q r φ B i)
    (mx : MaxShape φ b B H L T) (small : cs.length ≤ b) :
    cs.length = b ∧ (∀ j ∈ cs, a j*T = 1) ∧ Axis cs (r i) H L := by
  obtain ⟨ys,y,hy,_,cap,_,h,val⟩ := w
  have pat := mx (embed b ys cs y a r) (valid h (by omega) small) (by exact Nat.le_trans cap small)
    ((score b h).trans val)
  exact ⟨pat.cols,pat.scales,pat.onRow i hy⟩

theorem activeRow (ch : Channel rs cs p q W φ C) : ∃ i ∈ rs, True := by
  cases rs with
  | nil =>
    have e : (0:K) = 1 := ch.prior
    grind
  | cons i rs => exact ⟨i,by simp,trivial⟩

theorem someOutput (strict : StrictCost φ) (ch : Channel rs cs p q W φ C) :
    ∃ j ∈ cs, ∃ i ∈ rs, ratios W q i j ≠ 1 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i,hi,_⟩ := activeRow ch
  have e (j : I) (hj : j ∈ cs) : φ (ratios W q i j) = 0 := by
    have unit : ratios W q i j = 1 :=
      Classical.byContradiction (fun h => hn ⟨j,hj,i,hi,h⟩)
    rw [unit,strict.unit]
  have z := ch.kl i hi
  rw [zeroRight q e] at z
  have := ch.cap
  grind

/-- A tie with a bounded input alphabet has uniform prior on precisely b
rows. Each output is silent or a one-high column. -/
theorem inputShape (upper : Endpoint φ (b+1) B) (strict : StrictCost φ)
    (mx : MaxShape φ b B H L T) (ch : Channel rs cs p q W φ C)
    (cols : cs.Nodup) (small : rs.length ≤ b) (val : second rs cs p q W - 1 = B*C) :
    rs.length = b ∧ (∀ i ∈ rs, p i*(b:K) = 1) ∧ ∀ j ∈ cs,
      (∀ i ∈ rs, ratios W q i j = 1) ∨ Axis rs (fun i => ratios W q i j) H L := by
  have tie := inputTie upper strict ch cols small val
  obtain ⟨j,hj,ex⟩ := someOutput strict ch
  obtain ⟨len,uniform,_⟩ := (tie j hj ex).shape mx small
  refine ⟨len,uniform,?_⟩
  intro u hu
  by_cases info : ∃ i ∈ rs, ratios W q i u ≠ 1
  · exact Or.inr ((tie u hu info).shape mx small).2.2
  · exact Or.inl (fun i hi => Classical.byContradiction (fun ne => info ⟨i,hi,ne⟩))

/-- A tie with a bounded output alphabet has precisely b outputs, each
with mass C/T, and every active row is one-high. -/
theorem outputShape (upper : Endpoint φ (b+1) B)
    (mx : MaxShape φ b B H L T) (ch : Channel rs cs p q W φ C)
    (rows : rs.Nodup) (small : cs.length ≤ b) (val : second rs cs p q W - 1 = B*C) :
    cs.length = b ∧ (∀ j ∈ cs, q j*T = C) ∧
      ∀ i ∈ rs, Axis cs (ratios W q i) H L := by
  have tie := outputTie upper ch rows small val
  obtain ⟨i,hi,_⟩ := activeRow ch
  obtain ⟨len,sca,_⟩ := (tie i hi).shape mx small
  refine ⟨len,?_,fun u hu => ((tie u hu).shape mx small).2.2⟩
  intro j hj
  have cp := ch.cap
  have e : scaled q C j*C = q j := Field.div_mul_cancel (by grind)
  have e' := sca j hj
  rw [← e,Semiring.mul_assoc]
  have aux : scaled q C j * (C*T) = scaled q C j*T*C := by grind
  rw [aux,e',Semiring.one_mul]

#print axioms ColumnWitness.shape
#print axioms RowWitness.shape
#print axioms activeRow
#print axioms someOutput
#print axioms inputShape
#print axioms outputShape

end SparseLaw
