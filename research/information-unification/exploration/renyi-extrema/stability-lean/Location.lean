import Budget
open Lean.Grind PairwiseCount SlackCount
namespace Stability
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}
variable {rows : List I} {p x Δ P L g : I → K} {W N : I → I → K} {μ b c v : K}
variable {i : I}

/-- For a singleton high, Uᵢpᵢ=c and its contribution to the loss
is exactly c(1−pᵢxᵢ/c)². The square identity is multiplied by c. -/
theorem mass_square (a : Input rows p x Δ P L g W N μ v b c) (hi : i ∈ rows) :
    p i * U c Δ P i = c ∧
    c*(p i * loss c Δ P x i) = (c-p i*x i)*(c-p i*x i) := by
  have pos := a.data.pos i hi
  have gap := a.data.gap i hi
  have u : U c Δ P i*P i = c*Δ i := Field.div_mul_cancel (by grind)
  rw [a.single i hi] at u
  have eq : p i*U c Δ P i = c := by apply PairwiseCount.cancel gap; grind
  have sq := PairwiseCount.square (f:=x) a.data.scale i gap pos
  have h := congrArg (fun t => p i*p i*t) sq
  have step : (p i*U c Δ P i)*(p i*loss c Δ P x i) =
      (p i*U c Δ P i-p i*x i)*(p i*U c Δ P i-p i*x i) := by grind
  rw [eq] at step
  exact ⟨eq,step⟩

/-- Each row's singleton contribution is at most the full nonnegative loss. -/
theorem mass_window (a : Input rows p x Δ P L g W N μ v b c) (hi : i ∈ rows) :
    249*c < 250*(p i*x i) ∧ 250*(p i*x i) < 251*c := by
  have law := a.data.law
  have hb := a.target
  have hc := a.ratio
  have pc := a.data.scale
  have hi' := single_le (f:=loss c Δ P x) law.wt (fun j hj =>
    (tangent a.data.scale j (a.data.gap j hj) (a.data.pos j hj)).1) hi
  have small := (separate a).1
  have sq := (mass_square a hi).2
  have bound : 62500*(p i*loss c Δ P x i) < c := by grind
  have h := OrderedRing.mul_pos pc (show 0 < c-62500*(p i*loss c Δ P x i) by grind)
  constructor
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ 250*(c-p i*x i)-c by grind)
      (show 0 ≤ 250*(c-p i*x i)+c by grind)
    grind
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ 250*(p i*x i-c)-c by grind)
      (show 0 ≤ 250*(p i*x i-c)+c by grind)
    grind

/-- Unscaled ratio error < .004, and every tilted high weight exceeds .0023. -/
theorem weight_floor (a : Input rows p x Δ P L g W N μ v b c) (hi : i ∈ rows) :
    249 < 250*(p i*x i/c) ∧ 250*(p i*x i/c) < 251 ∧
    23 < 10000*tilt p x v i := by
  obtain ⟨lo,up⟩ := mass_window a hi
  have law := a.data.law
  have pv := mean_pos law
  have pc := a.data.scale
  have div : p i*x i/c*c = p i*x i := Field.div_mul_cancel (by grind)
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ c by grind)
      (show 0 ≤ 249-250*(p i*x i/c) by grind)
    grind
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ c by grind)
      (show 0 ≤ 250*(p i*x i/c)-251 by grind)
    grind
  · have hb := a.target
    have hc := a.ratio
    have lt := (combined a).1
    have dv : tilt p x v i*v = p i*x i := Field.div_mul_cancel (by grind)
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ v by grind)
      (show 0 ≤ 23-10000*tilt p x v i by grind)
    grind

/-- Fix one exceptional first coordinate, leave the second coordinate
unrestricted and sum. There is no assumption about simultaneous outliers. -/
theorem outlier_cost (a : Input rows p x Δ P L g W N μ v b c) (hi : i ∈ rows)
    (out : x i+2 ≤ 74 ∨ 89 ≤ x i+2) :
    3*(p i*x i)*v ≤ 200000*pair rows p (residual b c x g Δ L W) := by
  let T := residual b c x g Δ L W
  have law := a.data.law
  have row : (3*x i)*E rows p x ≤ 100000*E rows p (sym T i) := by
    apply order_sum law.wt
    intro j hj
    have ho := a.outside i hi out j hj
    have cmp := (residual_bound a hi hj).2
    unfold T
    grind
  rw [law.mean] at row
  have nn (j) (hj : j ∈ rows) : 0 ≤ E rows p (sym T j) := by
    apply (nonnegative law.wt _).1
    intro r hr
    have := residual_bound a hj hr
    unfold T
    grind
  have hh := single_le law.wt nn hi
  have hh' : p i*E rows p (sym T i) ≤ pair rows p (sym T) := hh
  rw [sym_mean] at hh'
  have := OrderedRing.mul_le_mul_of_nonneg_left row
    (show 0 ≤ p i by have := law.wt i hi; grind)
  change 3*(p i*x i)*v ≤ 200000*pair rows p T
  grind

/-- Every high shifted multiplier lies strictly inside (74,89). -/
theorem localized (a : Input rows p x Δ P L g W N μ v b c) (hi : i ∈ rows) :
    74 < x i+2 ∧ x i+2 < 89 := by
  apply Classical.byContradiction
  intro hn
  have out : x i+2 ≤ 74 ∨ 89 ≤ x i+2 := by grind
  have cost := outlier_cost a hi out
  have small := (separate a).2
  have floor := (mass_window a hi).1
  have hb := a.target
  have hc := a.ratio
  have pv := mean_pos a.data.law
  have := OrderedRing.mul_pos pv (show 0 < 3000*(p i*x i)-352 by grind)
  grind

#print axioms mass_square
#print axioms mass_window
#print axioms weight_floor
#print axioms outlier_cost
#print axioms localized
end Stability
