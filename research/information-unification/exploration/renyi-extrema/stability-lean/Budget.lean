import Slack
open Lean.Grind PairwiseCount SlackCount
namespace Stability
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

def margin (b : K) (x g : I → K) (N : I → I → K) (i j : I) :=
  2*x i*x j+x i*g i*(b-x j)+x j*g j*(b-x i)-N i j-N j i

/-- Finite data for the smaller-count problem. All decimal comparisons
are written as integer products. x is s−2 on the high rows only. -/
structure Input (rows : List I) (p x Δ P L g : I → K) (W N : I → I → K) (μ v b c : K) : Prop where
  data : Data rows p x Δ P L g W μ v b c
  target : 100000000*b = 6794730712
  witness : 67947307099 < 1000000000*v
  ratio : 423*c = b
  single : ∀ i ∈ rows, P i = p i*Δ i
  drop : ∀ i ∈ rows, ∀ j ∈ rows, L i-W i j ≤ x j
  gcap : ∀ i ∈ rows, 50*g i ≤ 7
  weight : ∀ i ∈ rows, 5*G c Δ x i ≤ 6*x i
  major : ∀ i ∈ rows, ∀ j ∈ rows, boundKernel b c x Δ L W i j ≤ N i j
  test : Test rows x g N b
  outside : ∀ i ∈ rows, (x i+2 ≤ 74 ∨ 89 ≤ x i+2) →
    ∀ j ∈ rows, 3*x i*x j ≤ 100000*margin b x g N i j

variable {rows : List I} {p x Δ P L g : I → K} {W N : I → I → K} {μ b c v : K}

theorem order_sum {f u : I → K} {a d : K} (wt : ∀ i ∈ rows, 0 < p i)
    (step : ∀ i ∈ rows, a*f i ≤ d*u i) : a*E rows p f ≤ d*E rows p u := by
  induction rows with
  | nil => simp [E]; grind
  | cons i rows ih =>
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (step i (by simp))
      (show 0 ≤ p i by have := wt i (by simp); grind)
    have h₂ := ih (fun j hj => wt j (by simp [hj])) (fun j hj => step j (by simp [hj]))
    simp only [E,List.map_cons,List.sum_cons] at h₂ ⊢
    grind

theorem single_le {f : I → K} (wt : ∀ i ∈ rows, 0 < p i)
    (nn : ∀ i ∈ rows, 0 ≤ f i) {i : I} (hi : i ∈ rows) : p i*f i ≤ E rows p f := by
  induction rows with
  | nil => contradiction
  | cons j rows ih =>
    have w : ∀ a ∈ rows, 0 < p a := fun a ha => wt a (by simp [ha])
    have n : ∀ a ∈ rows, 0 ≤ f a := fun a ha => nn a (by simp [ha])
    have step : E (j::rows) p f = p j*f j + E rows p f := by simp [E]
    rw [step]
    rcases List.mem_cons.mp hi with rfl | tail
    · have := (nonnegative w n).1
      grind
    · have := OrderedRing.mul_nonneg (show 0 ≤ p j by have := wt j (by simp); grind)
        (nn j (by simp))
      have := ih w n tail
      grind

/-- Dropping the slack row costs at most 1.2 v² in the drift sum. -/
theorem drift_bound (a : Input rows p x Δ P L g W N μ v b c) :
    5*E rows p (drift rows p x Δ L W c) ≤ 6*v*v := by
  have law := a.data.law
  have le : 5*E rows p (drift rows p x Δ L W c) ≤ (6*v)*E rows p x := by
    apply order_sum law.wt
    intro i hi
    have xi := law.high i hi
    have pg : 0 < G c Δ x i := divpos (OrderedRing.mul_pos xi xi)
      (OrderedRing.mul_pos a.data.scale (a.data.gap i hi))
    have nw : 1*E rows p (fun j => L i-W i j) ≤ 1*E rows p x :=
      order_sum law.wt (fun j hj => by have := a.drop i hi j hj; grind)
    rw [law.mean] at nw
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left nw (show 0 ≤ G c Δ x i by grind)
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (a.weight i hi)
      (show 0 ≤ v by have := mean_pos law; grind)
    unfold drift
    grind
  rw [law.mean] at le
  exact le

theorem residual_bound (a : Input rows p x Δ P L g W N μ v b c)
    {i j : I} (hi : i ∈ rows) (hj : j ∈ rows) :
    0 < margin b x g N i j ∧
    margin b x g N i j ≤ sym (residual b c x g Δ L W) i j := by
  have h₁ := a.major i hi j hj
  have h₂ := a.major j hj i hi
  have h₃ := a.test i hi j hj
  unfold boundKernel at h₁ h₂
  unfold margin sym residual
  grind

/-- Keep the tangent loss and the actual pair residual in a single bound.
The high weights p sum to 1−μ. This is the denominator-cleared form,
using the actual kernels rather than their possibly larger majorants. -/
theorem combined (a : Input rows p x Δ P L g W N μ v b c) :
    v < b ∧ 100000000 * (pair rows p (residual b c x g Δ L W) +
        v*E rows p (loss c Δ P x)) < 176*v := by
  have law := a.data.law
  have pv := mean_pos law
  have lt := SlackCount.strict a.data a.major a.test
  have hb := a.target
  have hv := a.witness
  let A := E rows p (drift rows p x Δ L W c)
  let Y := E rows p (fun i => x i*g i)
  have bd : 5*A ≤ 6*v*v := drift_bound a
  have bg : 50*Y ≤ 7*v := by
    have h : 50*Y ≤ 7*E rows p x := by
      unfold Y
      apply order_sum law.wt
      intro i hi
      have := OrderedRing.mul_le_mul_of_nonneg_left (a.gcap i hi)
        (show 0 ≤ x i by have := law.high i hi; grind)
      grind
    rw [law.mean] at h
    exact h
  have gy : 0 ≤ Y := (nonnegative (f:=fun i => x i*g i) law.wt
    (fun i hi => OrderedRing.mul_nonneg (by have := law.high i hi; grind) (a.data.adjust i hi))).1
  have slack := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show 0 ≤ b by grind) law.slack) gy
  have hvv := OrderedRing.mul_nonneg (show 0 ≤ v by grind) (show 0 ≤ 68-v by grind)
  have rate : 50*(v+A+Y) ≤ 4137*v := by grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left rate (show 0 ≤ b-v by grind)
  have h₂ := OrderedRing.mul_pos pv (show 0 < 21-1000000000*(b-v) by grind)
  have h := decomposition law a.data.price a.data.total g
  change (b-v)*(v+A+Y) = _ + v*E rows p (loss c Δ P x) + b*μ*Y at h
  exact ⟨lt,by grind⟩

/-- Both terms are nonnegative, so each separately obeys the bound. -/
theorem separate (a : Input rows p x Δ P L g W N μ v b c) :
    100000000*E rows p (loss c Δ P x) < 176 ∧
    100000000*pair rows p (residual b c x g Δ L W) < 176*v := by
  have law := a.data.law
  have h := (combined a).2
  have pv := mean_pos law
  have pr : 0 ≤ pair rows p (residual b c x g Δ L W) := by
    apply (pair_sign law _).1
    intro i hi j hj
    have := residual_bound a hi hj
    grind
  have pl := (nonnegative (f:=loss c Δ P x) law.wt (fun i hi =>
    (tangent a.data.scale i (a.data.gap i hi) (a.data.pos i hi)).1)).1
  have hh := OrderedRing.mul_nonneg (show 0 ≤ v by grind) pl
  refine ⟨?_,by grind⟩
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ v by grind)
    (show 0 ≤ 100000000*E rows p (loss c Δ P x)-176 by grind)
  grind

#print axioms single_le
#print axioms drift_bound
#print axioms residual_bound
#print axioms combined
#print axioms separate
end Stability

