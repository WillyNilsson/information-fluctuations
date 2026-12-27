import Location
open Lean.Grind PairwiseCount SlackCount
namespace Stability
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}
variable {rows : List I} {p x Δ P L g : I → K} {W N : I → I → K} {μ b c v : K}

def normalized (b : K) (x g : I → K) (N : I → I → K) (i j : I) :=
  margin b x g N i j / (x i*x j)

def squares (rows : List I) (p x : I → K) (c : K) :=
  (rows.map (fun i => c*(1-p i*x i/c)*(1-p i*x i/c))).sum

/-- The count budget used in Data follows from one high per column and
the number of high rows. No probability normalization on the high subset. -/
theorem singleton_count (pc : 423*c = b)
    (card : (rows.map (fun _ => (1:K))).sum = 423)
    (pp : ∀ i ∈ rows, 0 < P i) (pd : ∀ i ∈ rows, 0 < Δ i)
    (single : ∀ i ∈ rows, P i = p i*Δ i) : E rows p (U c Δ P) = b := by
  have aux (rs : List I) (sub : ∀ i ∈ rs, i ∈ rows) :
      E rs p (U c Δ P) = (rs.map (fun _ => (1:K))).sum*c := by
    induction rs with
    | nil => simp [E]; grind
    | cons i rs ih =>
      have hi := sub i (by simp)
      have hu : U c Δ P i*P i = c*Δ i := Field.div_mul_cancel (by have := pp i hi; grind)
      rw [single i hi] at hu
      have hh : p i*U c Δ P i = c := by apply PairwiseCount.cancel (pd i hi); grind
      have ht := ih (fun j hj => sub j (by simp [hj]))
      simp only [E,List.map_cons,List.sum_cons] at ht ⊢
      grind
  rw [aux rows (fun _ h => h),card,pc]

theorem square_sum (a : Input rows p x Δ P L g W N μ v b c) :
    E rows p (loss c Δ P x) = squares rows p x c := by
  unfold E squares
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have pc := a.data.scale
  have eq := (mass_square a hi).2
  have div : p i*x i/c*c = p i*x i := Field.div_mul_cancel (by grind)
  have he : c*(1-p i*x i/c) = c-p i*x i := by grind
  have h := congrArg (fun t => t*t) he
  apply PairwiseCount.cancel pc
  grind

/-- Changing both independent draws to π cancels the two x denominators. -/
theorem change_pair (h : Law rows p x μ v) (M : I → I → K) :
    pair rows (tilt p x v) (fun i j => M i j/(x i*x j))*v*v = pair rows p M := by
  have pv := mean_pos h
  let π := tilt p x v
  have row (i : I) (hi : i ∈ rows) :
      E rows π (fun j => M i j/(x i*x j))*v = E rows p (M i)/x i := by
    have xi := h.high i hi
    have same := agree rows π (fun j => M i j/(x i*x j))
      (fun j => (M i j/x i)/x j) (by
        intro j hj
        have xj := h.high j hj
        have prod := OrderedRing.mul_pos xi xj
        have h₁ : M i j/(x i*x j)*(x i*x j) = M i j := Field.div_mul_cancel (by grind)
        have h₂ : (M i j/x i)/x j*x j = M i j/x i := Field.div_mul_cancel (by grind)
        have h₃ : M i j/x i*x i = M i j := Field.div_mul_cancel (by grind)
        have h₄ := congrArg (fun t => t*x i) h₂
        apply PairwiseCount.cancel prod
        grind)
    rw [same]
    unfold π
    rw [SlackCount.change pv h.high]
    have h₁ := agree rows p (fun j => M i j/x i*x i) (M i)
      (fun _ _ => Field.div_mul_cancel (by grind))
    rw [SlackCount.scale] at h₁
    apply PairwiseCount.cancel xi
    rw [Field.div_mul_cancel (show x i ≠ 0 by grind),h₁]
  have both := agree rows π
    (fun i => E rows π (fun j => M i j/(x i*x j))*v)
    (fun i => E rows p (M i)/x i) row
  rw [SlackCount.scale] at both
  unfold π at both
  unfold pair
  rw [both,SlackCount.change pv h.high]

private theorem monotone {f u : I → K} (wt : ∀ i ∈ rows, 0 < p i)
    (le : ∀ i ∈ rows, f i ≤ u i) : E rows p f ≤ E rows p u := by
  have h : 1*E rows p f ≤ 1*E rows p u :=
    order_sum wt (fun i hi => by have := le i hi; grind)
  grind

/-- Exact normalization of the manuscript's 1.76 × 10⁻⁶ estimate,
with the factor 1/2 and the decimal denominator cleared. -/
theorem normalized_budget (a : Input rows p x Δ P L g W N μ v b c) :
    100000000*(2*squares rows p x c +
      v*pair rows (tilt p x v) (normalized b x g N)) < 352 := by
  have h := (combined a).2
  have law := a.data.law
  have pv := mean_pos law
  have bound : pair rows p (margin b x g N) ≤ pair rows p (sym (residual b c x g Δ L W)) := by
    apply monotone law.wt
    intro i hi
    exact monotone law.wt (fun j hj => (residual_bound a hi hj).2)
  rw [sym_mean,← change_pair law] at bound
  rw [← square_sum a]
  unfold normalized
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ v by grind)
    (show 0 ≤ 100000000*(2*E rows p (loss c Δ P x) +
      v*pair rows (tilt p x v) (fun i j => margin b x g N i j/(x i*x j)))-352 by grind)
  grind

#print axioms singleton_count
#print axioms square_sum
#print axioms change_pair
#print axioms normalized_budget
end Stability
