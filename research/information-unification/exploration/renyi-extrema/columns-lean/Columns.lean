import Std
open Lean.Grind
namespace Columns
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

def phi (log : K → K) (x : K) := x*log x-x+1
def gain (log : K → K) (x : K) := (x-1)*(x-1)-2*phi log x
def value (log : K → K) (l m x : K) := gain log x-l*(x-1)-m*phi log x
def gap (log : K → K) (x : K) := (x+1)*log x-2*(x-1)

/-- The only analytic log inputs. No log value at zero is needed. -/
structure LogFacts (log : K → K) : Prop where
  high : ∀ x, 1 < x → 0 < gap log x
  recip : ∀ x, 0 < x → log (1/x) = -log x

variable {log : K → K} {x l m : K}

/-- The gap has opposite signs on the two positive branches. -/
theorem low_gap (facts : LogFacts log) (pos : 0 < x) (low : x < 1) :
    gap log x < 0 := by
  have inv : 1/x*x = 1 := Field.div_mul_cancel (by grind)
  have hi : 1 < 1/x := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ 1-1/x by grind) (show 0 ≤ x by grind)
    grind
  have h := OrderedRing.mul_pos (facts.high (1/x) hi) pos
  have h' := congrArg (fun t => t*log x) inv
  unfold gap at h ⊢
  rw [facts.recip x pos] at h
  grind

/-- At zero the formula holds identically, even for m ≤ −2. -/
theorem signed_value (entry : x = 0 ∨ 2*(x-1)-(2+m)*log x = l) :
    value log l m x = l+m*(x-1)-(x-1)*(x-1) := by
  unfold value gain phi
  rcases entry with h | h
  · rw [h]; grind
  · have := congrArg (fun t => t*x) h
    grind

/-- The same identity handles either branch of the entry equation. -/
theorem signed_identity (entry : 2*(x-1)-(2+m)*log x = l) :
    l*(1-x)-2*value log l m x = (m+2)*gap log x := by
  rw [signed_value (Or.inr entry)]
  unfold gap
  have := congrArg (fun t => t*x) entry
  grind

/-- This avoids integrating a bound on the derivative of the low price.
At a positive low ratio, the entry equation forces m+2 > 0. -/
theorem low_strict (facts : LogFacts log) (price : 0 < l)
    (nn : 0 ≤ x) (low : x < 1) (zero : x = 0 → m ≤ -2)
    (entry : 0 < x → 2*(x-1)-(2+m)*log x = l) :
    l*(1-x) < 2*value log l m x := by
  by_cases z : x = 0
  · have := zero z
    rw [signed_value (Or.inl z),z]
    grind
  have pos : 0 < x := by grind
  have hg := low_gap facts pos low
  have hl : log x < 0 := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ x+1 by grind) (show 0 ≤ log x by grind)
    unfold gap at hg
    grind
  have eq := entry pos
  have hm : 0 < m+2 := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ -(m+2) by grind) (show 0 ≤ -log x by grind)
    grind
  have := OrderedRing.mul_pos hm (show 0 < -gap log x by grind)
  have id := signed_identity eq
  grind

theorem high_log (facts : LogFacts log) (high : 1 < x) : 0 < log x := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ x+1 by grind) (show 0 ≤ -log x by grind)
  have hg := facts.high x high
  unfold gap at hg
  grind

theorem multiplier_upper (facts : LogFacts log) (high : 1 < x) (price : 0 < l)
    (entry : 2*(x-1)-(2+m)*log x = l) : m < x-1 := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ m+2-(x+1) by grind)
    (show 0 ≤ log x by have := high_log facts high; grind)
  have hg := facts.high x high
  unfold gap at hg
  grind

#print axioms low_gap
#print axioms signed_value
#print axioms signed_identity
#print axioms low_strict
#print axioms multiplier_upper

def E (rows : List I) (p f : I → K) := (rows.map (fun i => p i*f i)).sum

private theorem lin (rows : List I) (p f g : I → K) (a b : K) :
    E rows p (fun i => a*f i + b*g i) = a*E rows p f + b*E rows p g := by
  induction rows with
  | nil => simp [E]; grind
  | cons i rows ih =>
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    grind

private theorem minus (rows : List I) (p f g : I → K) :
    E rows p (fun i => f i-g i) = E rows p f - E rows p g := by
  induction rows with
  | nil => simp [E]; grind
  | cons i rows ih =>
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    grind

private theorem weak {rows : List I} {p f g : I → K}
    (wt : ∀ i ∈ rows, 0 < p i) (h : ∀ i ∈ rows, f i ≤ g i) :
    E rows p f ≤ E rows p g := by
  induction rows with
  | nil => simp [E]
  | cons i rows ih =>
    have hp := wt i (by simp)
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (h i (by simp)) (show 0 ≤ p i by grind)
    have h₂ := ih (fun j hj => wt j (by simp [hj])) (fun j hj => h j (by simp [hj]))
    simp only [E,List.map_cons,List.sum_cons] at h₂ ⊢
    grind

private theorem strict {rows : List I} {p f g : I → K}
    (wt : ∀ i ∈ rows, 0 < p i) (h : ∀ i ∈ rows, f i ≤ g i)
    (some : ∃ i ∈ rows, f i < g i) : E rows p f < E rows p g := by
  induction rows with
  | nil => simp at some
  | cons i rows ih =>
    have hw : ∀ j ∈ rows, 0 < p j := fun j hj => wt j (by simp [hj])
    have he : ∀ j ∈ rows, f j ≤ g j := fun j hj => h j (by simp [hj])
    have hp := wt i (by simp)
    obtain ⟨j,hj,h'⟩ := some
    rcases List.mem_cons.mp hj with eq | hj
    · have h₁ := OrderedRing.mul_pos hp (show 0 < g i-f i by grind)
      have h₂ := weak hw he
      simp only [E,List.map_cons,List.sum_cons] at h₂ ⊢
      grind
    · have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (h i (by simp)) (show 0 ≤ p i by grind)
      have h₂ := ih hw he ⟨j,hj,h'⟩
      simp only [E,List.map_cons,List.sum_cons] at h₂ ⊢
      grind

/-- All analytic and variational inputs to the column argument are explicit. -/
structure Law (rows : List I) (p r m : I → K) (log : K → K) (l : K) : Prop where
  price : 0 < l
  wt : ∀ i ∈ rows, 0 < p i
  mass : E rows p (fun _ => 1) = 1
  balance : E rows p r = 1
  nn : ∀ i ∈ rows, 0 ≤ r i
  active : ∃ i ∈ rows, 1 < r i
  entry : ∀ i ∈ rows, 0 < r i → 2*(r i-1)-(2+m i)*log (r i) = l
  zero : ∀ i ∈ rows, r i = 0 → m i ≤ -2
  stationary : E rows p (fun i => gain log (r i)-m i*phi log (r i)) = 0

variable {rows : List I} {p r m : I → K}

theorem some_low (h : Law rows p r m log l) : ∃ i ∈ rows, r i < 1 := by
  apply Classical.byContradiction
  intro hn
  have cmp : ∀ i ∈ rows, (1:K) ≤ r i := by
    intro i hi
    have neg : ¬r i < 1 := fun hh => hn ⟨i,hi,hh⟩
    grind
  have step := strict (f:=fun _ => 1) h.wt cmp h.active
  rw [h.mass,h.balance] at step
  grind

theorem priced_mean (h : Law rows p r m log l) :
    E rows p (fun i => value log l (m i) (r i)) = 0 := by
  have eq : (fun i => value log l (m i) (r i)) =
      (fun i => 1*(gain log (r i)-m i*phi log (r i))+l*(1-r i)) := by
    funext i; unfold value; grind
  rw [eq,lin,h.stationary,minus,h.mass,h.balance]
  grind

noncomputable def highPart (log : K → K) (x m : K) : K := by
  classical
  exact if 1 < x then (m+2)*gap log x else 0

/-- Twice the signed sum from the price argument. It is strictly positive
because a low entry is present and the unrestricted residual has mean zero. -/
theorem high_sum (facts : LogFacts log) (h : Law rows p r m log l) :
    0 < E rows p (fun i => highPart log (r i) (m i)) := by
  classical
  let f := fun i => l*(1-r i)+(-2)*value log l (m i) (r i)
  let g := fun i => highPart log (r i) (m i)
  have hf : E rows p f = 0 := by
    unfold f
    rw [lin,minus,h.mass,h.balance,priced_mean h]
    grind
  have low (i : I) (hi : i ∈ rows) (lt : r i < 1) : f i < g i := by
    have hs := low_strict facts h.price (h.nn i hi) lt (h.zero i hi) (h.entry i hi)
    unfold f g highPart
    split <;> grind
  have le : ∀ i ∈ rows, f i ≤ g i := by
    intro i hi
    by_cases ls : r i < 1
    · have := low i hi ls
      grind
    have id := signed_identity (h.entry i hi (by grind))
    unfold f g highPart
    split
    · grind
    · have : r i = 1 := by grind
      have hl := h.price
      unfold value gain phi
      have hh := h.entry i hi (by grind)
      rw [this] at hh ⊢
      grind
  obtain ⟨i,hi,lt⟩ := some_low h
  have hp := strict h.wt le ⟨i,hi,low i hi lt⟩
  rw [hf] at hp
  exact hp

/-- A high entry with multiplier above −2 exists. In particular its
price is strictly below twice the largest positive deviation. -/
theorem price_bound (facts : LogFacts log) (h : Law rows p r m log l) {H : K}
    (top : ∀ i ∈ rows, r i ≤ H) :
    (∃ i ∈ rows, 1 < r i ∧ -2 < m i ∧ m i < r i-1 ∧ l < 2*(r i-1)) ∧
    0 < l ∧ l < 2*(H-1) := by
  classical
  have witness : ∃ i ∈ rows, 0 < highPart log (r i) (m i) := by
    apply Classical.byContradiction
    intro hn
    have upper : E rows p (fun i => highPart log (r i) (m i)) ≤ E rows p (fun _ => 0) := by
      apply weak h.wt
      intro i hi
      have : ¬0 < highPart log (r i) (m i) := fun pos => hn ⟨i,hi,pos⟩
      grind
    have nil : E rows p (fun _ => 0) = 0 := by
      have hh := minus rows p r r
      have eq : (fun i => r i-r i) = (fun _ => 0) := by funext i; grind
      rw [eq] at hh
      grind
    have hp := high_sum facts h
    rw [nil] at upper
    grind
  obtain ⟨i,hi,pos⟩ := witness
  unfold highPart at pos
  split at pos
  · rename_i high
    have hm : 0 < m i + 2 := by
      apply Classical.byContradiction
      intro hn
      have := OrderedRing.mul_nonneg (show 0 ≤ -(m i+2) by grind)
        (show 0 ≤ gap log (r i) by have := facts.high _ high; grind)
      grind
    have hh := h.entry i hi (by grind)
    have cmp := OrderedRing.mul_pos hm (high_log facts high)
    have bound := top i hi
    exact ⟨⟨i,hi,high,by grind,multiplier_upper facts high h.price hh,by grind⟩,h.price,by grind⟩
  · grind

#print axioms some_low
#print axioms priced_mean
#print axioms high_sum
#print axioms price_bound

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
private theorem agree (rows : List I) (p f g : I → K) (h : ∀ i ∈ rows, f i = g i) :
    E rows p f = E rows p g := by
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    have hh := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [E,List.map_cons,List.sum_cons] at ht ⊢
    rw [hh,ht]

/-- Replace each high by u, leaving lows unchanged in the intended
application. Identities are written without dividing by the total
replacement weight. They also allow several highs in one column. -/
theorem replacement (h : Law rows p r m log l) (u : I → K)
    (root : ∀ i ∈ rows, u i = 0 ∨ 2*(u i-1)-(2+m i)*log (u i) = l) :
    E rows p (fun i => 1-u i) = E rows p (fun i => r i-u i) ∧
    E rows p (fun i => value log l (m i) (u i)) =
      E rows p (fun i => (r i-u i)*(r i+u i-2-m i)) ∧
    l*E rows p (fun i => 1-u i)-E rows p (fun i => value log l (m i) (u i)) =
      E rows p (fun i => m i*phi log (u i)-gain log (u i)) := by
  refine ⟨?_,?_,?_⟩
  · rw [minus,minus,h.mass,h.balance]
  · have eq := agree rows p
      (fun i => value log l (m i) (u i)-value log l (m i) (r i))
      (fun i => (r i-u i)*(r i+u i-2-m i)) (by
        intro i hi
        have current : r i = 0 ∨ 2*(r i-1)-(2+m i)*log (r i) = l := by
          by_cases z : r i = 0
          · exact Or.inl z
          · exact Or.inr (h.entry i hi (by have := h.nn i hi; grind))
        rw [signed_value (root i hi),signed_value current]
        grind)
    rw [minus,priced_mean h] at eq
    grind
  · have eq : (fun i => m i*phi log (u i)-gain log (u i)) =
        (fun i => l*(1-u i)+(-1)*value log l (m i) (u i)) := by
      funext i
      unfold value
      grind
    rw [eq,lin]
    grind

def priced (log : K → K) (l r : K) := gain log r-l*(r-1)
def base (l L : K) := l-(1-L)*(1-L)

/-- Signed contact at one high coordinate, with the remaining coordinates
indexed by js. Neither the missing contact Ω nor μ is assumed positive. -/
theorem contact (js : List I) (a b price y : I → K) (A H L μ eps V Ω : K)
    (entry : 2*(H-1)-(2+μ)*log H = l)
    (error : eps = μ*log H-H+2)
    (touch : V = A*priced log l H + E js a (fun j => priced log (price j) (y j)))
    (missing : Ω = V-(A*base l L + E js a b)) :
    l = H-2*log H-eps ∧
    A*H*eps = Ω+A*L*(2-L)+ E js a (fun j => b j-priced log (price j) (y j)) := by
  have id : l = H-2*log H-eps := by grind
  refine ⟨id,?_⟩
  have scalar : priced log l H-base l L = H*eps-L*(2-L) := by
    unfold priced gain phi base
    rw [id]
    grind
  have := congrArg (fun x => A*x) scalar
  rw [minus]
  grind

#print axioms replacement
#print axioms contact
end Columns
