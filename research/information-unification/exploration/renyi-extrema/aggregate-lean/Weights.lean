import Pair
open Lean.Grind PairwiseCount
namespace SlackCount
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

/-- Only high rows occur in the list. μ is the omitted low mass, x=s-2.
The formulas also allow μ=0. -/
structure Law (rows : List I) (p x : I → K) (μ v : K) : Prop where
  ne : rows ≠ []
  wt : ∀ i ∈ rows, 0 < p i
  high : ∀ i ∈ rows, 0 < x i
  slack : 0 ≤ μ
  mass : E rows p (fun _ => 1) + μ = 1
  mean : E rows p x = v

def tilt (p x : I → K) (v : K) (i : I) := p i*x i/v
def mix (b x L W : K) := (x-b)*L+b*W

variable {rows : List I} {p x f g : I → K} {μ v b : K}

theorem divpos {a d : K} (pa : 0 < a) (pd : 0 < d) : 0 < a/d := by
  apply Classical.byContradiction
  intro hn
  have h : a/d*d = a := Field.div_mul_cancel (by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ -(a/d) by grind) (show 0 ≤ d by grind)
  grind

theorem positive (wt : ∀ i ∈ rows, 0 < p i) (ne : rows ≠ [])
    (pos : ∀ i ∈ rows, 0 < f i) : 0 < E rows p f := by
  obtain ⟨le,eq⟩ := nonnegative (f:=f) wt (fun i hi => by have := pos i hi; grind)
  apply Classical.byContradiction
  intro hn
  have van := eq.mp (by grind)
  cases rows with
  | nil => contradiction
  | cons i rows =>
    have := van i (by simp)
    have := pos i (by simp)
    grind

theorem mean_pos (h : Law rows p x μ v) : 0 < v := by
  rw [← h.mean]
  exact positive h.wt h.ne h.high

theorem scale (rows : List I) (p f : I → K) (a : K) :
    E rows p (fun i => f i*a) = E rows p f*a := by
  induction rows with
  | nil => simp [E]; grind
  | cons i rows ih =>
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    grind

theorem linear (rows : List I) (p f g : I → K) (a d : K) :
    E rows p (fun i => a*f i+d*g i) = a*E rows p f+d*E rows p g := by
  induction rows with
  | nil => simp [E]; grind
  | cons i rows ih =>
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    grind

/-- Cancel the shifted multiplier in the change of probability weights. -/
theorem change (pv : 0 < v) (hx : ∀ i ∈ rows, 0 < x i) (p f : I → K) :
    E rows (tilt p x v) (fun i => f i/x i)*v = E rows p f := by
  induction rows with
  | nil => simp [E]; grind
  | cons i rows ih =>
    have e₁ : tilt p x v i*v = p i*x i := Field.div_mul_cancel (by grind)
    have e₂ : f i/x i*x i = f i := Field.div_mul_cancel (by have := hx i (by simp); grind)
    have e₃ := congrArg (fun t => t*(f i/x i)) e₁
    have e₄ := congrArg (fun t => p i*t) e₂
    have tail := ih (fun j hj => hx j (by simp [hj]))
    simp only [E,List.map_cons,List.sum_cons] at tail ⊢
    grind

theorem probability (h : Law rows p x μ v) :
    (∀ i ∈ rows, 0 < tilt p x v i) ∧ E rows (tilt p x v) (fun _ => 1) = 1 := by
  have pv := mean_pos h
  refine ⟨fun i hi => divpos (OrderedRing.mul_pos (h.wt i hi) (h.high i hi)) pv,?_⟩
  have step := change pv h.high p x
  have eq := agree rows (tilt p x v) (fun i => x i/x i) (fun _ => 1) (by
    intro i hi
    have ph := h.high i hi
    have e : x i/x i*x i = x i := Field.div_mul_cancel (by grind)
    apply cancel ph; grind)
  rw [eq,h.mean] at step
  apply cancel pv
  grind

/-- The expected correction is nonpositive when v≥b. Its product with
the mean of any nonnegative g therefore has the required sign. -/
theorem correction (h : Law rows p x μ v) (pb : 0 < b) (bad : b ≤ v)
    (ng : ∀ i ∈ rows, 0 ≤ g i) :
    E rows (tilt p x v) (fun i => (b-x i)/x i)*v = b*(1-μ)-v ∧
    E rows (tilt p x v) g * E rows (tilt p x v) (fun i => (b-x i)/x i) ≤ 0 := by
  have pv := mean_pos h
  have eq := change pv h.high p (fun i => b-x i)
  have rep : (fun i => b-x i) = (fun i => b*(1:K)+(-1)*x i) := by funext i; grind
  have tmp : E rows p (fun i => b-x i) = b*(1-μ)-v := by
    rw [rep,linear,h.mean]
    have := congrArg (fun t => b*t) h.mass
    grind
  rw [tmp] at eq
  have neg : E rows (tilt p x v) (fun i => (b-x i)/x i) ≤ 0 := by
    apply Classical.byContradiction
    intro hn
    have h₁ := OrderedRing.mul_pos
      (show 0 < E rows (tilt p x v) (fun i => (b-x i)/x i) by grind) pv
    have h₂ := OrderedRing.mul_nonneg (show 0 ≤ b by grind) h.slack
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_left neg (nonnegative (probability h).1 ng).1
  exact ⟨eq,by grind⟩

/-- Exact expansion of the mixture, for either order of v and b.
The array W is the price at high multipliers and L is its value at 2. -/
theorem price_identity (h : Law rows p x μ v) (b L : K) (W : I → K) :
    E rows p (fun j => mix b (x j) L (W j)) =
      v*(μ*L+E rows p W)+(v-b)*E rows p (fun j => L-W j) := by
  have rep₁ : (fun j => mix b (x j) L (W j)) =
      (fun j => L*x j+(-b)*(L-W j)) := by funext j; unfold mix; grind
  have rep₂ : (fun j => L-W j) = (fun j => L*(1:K)+(-1)*W j) := by funext j; grind
  rw [rep₁,linear,h.mean,rep₂,linear]
  have := congrArg (fun t => v*L*t) h.mass
  grind

theorem weighted_price (h : Law rows p x μ v) (bad : b ≤ v) {L : K} {W : I → K}
    (mono : ∀ j ∈ rows, W j ≤ L) :
    μ*L+E rows p W ≤ E rows (tilt p x v) (fun j => mix b (x j) L (W j)/x j) := by
  have pv := mean_pos h
  have eq := change pv h.high p (fun j => mix b (x j) L (W j))
  rw [price_identity h] at eq
  have diff := (nonnegative (f:=fun i => L-W i) h.wt
    (fun j hj => by have := mono j hj; grind)).1
  have := OrderedRing.mul_nonneg (show 0 ≤ v-b by grind) diff
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos pv
    (show 0 < μ*L+E rows p W-E rows (tilt p x v) (fun j => mix b (x j) L (W j)/x j) by grind)
  grind

#print axioms change
#print axioms probability
#print axioms correction
#print axioms price_identity
#print axioms weighted_price
end SlackCount
