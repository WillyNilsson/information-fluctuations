import Laws
open Lean.Grind
namespace BinaryUpper

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- Used outputs with their two likelihood ratios, at prior p, 1-p. -/
structure Output (K : Type) where
  q : K
  r : K
  s : K

def flatten (p : K) (os : List (Output K)) : List (Atom K) :=
  os.flatMap (fun i => [⟨i.q*p,i.r⟩,⟨i.q*(1-p),i.s⟩])

def avg (os : List (Output K)) (g : Output K → K) :=
  (os.map (fun i => i.q*g i)).sum

def mix (p : K) (g : K → K) (i : Output K) : K := p*g i.r + (1-p)*g i.s

def BSC (os : List (Output K)) (p a b : K) : Prop :=
  2*p = 1 ∧ ∀ i ∈ os, (i.r = a ∧ i.s = b) ∨ (i.r = b ∧ i.s = a)

structure Channel (os : List (Output K)) (p a b L : K) (φ : Jet K) : Prop where
  ha : 0 < a
  hb : b < L
  hab : a < b
  mid : a+b = 2
  p0 : 0 < p
  p1 : p < 1
  q0 : ∀ i ∈ os, 0 < i.q
  domain : ∀ i ∈ os, 0 ≤ i.r ∧ i.r ≤ L ∧ 0 ≤ i.s ∧ i.s ≤ L
  mixture : ∀ i ∈ os, p*i.r + (1-p)*i.s = 1
  norm : avg os (fun _ => 1) = 1
  firstMean : avg os Output.r = 1
  secondMean : avg os Output.s = 1
  firstCost : 2*avg os (fun i => φ.f i.r) = φ.f a + φ.f b
  secondCost : 2*avg os (fun i => φ.f i.s) = φ.f a + φ.f b

variable {p a b L : K} {os : List (Output K)} {φ ξ : Jet K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem split (os : List (Output K)) (p : K) (g : K → K) :
    total (flatten p os) g =
      p*avg os (fun i => g i.r) + (1-p)*avg os (fun i => g i.s) := by
  induction os with
  | nil => simp [total,flatten,avg]; grind
  | cons i os ih =>
    simp only [total,flatten,avg,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,List.sum_cons] at ih ⊢
    grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem member {i : Atom K} (hi : i ∈ flatten p os) :
    ∃ o ∈ os, i = ⟨o.q*p,o.r⟩ ∨ i = ⟨o.q*(1-p),o.s⟩ := by
  obtain ⟨o,ho,h⟩ := List.mem_flatMap.mp hi
  exact ⟨o,ho,by simpa using h⟩

theorem base_of_channel (w : Channel os p a b L φ) : Base (flatten p os) a b L := by
  refine ⟨w.ha,w.hab,w.hb,w.mid,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨o,ho,h⟩ := member hi
    rcases h with e|e <;> subst i
    · exact OrderedRing.mul_pos (w.q0 _ ho) w.p0
    exact OrderedRing.mul_pos (w.q0 _ ho) (show 0 < 1-p by have := w.p1; grind)
  · intro i hi
    obtain ⟨o,ho,h⟩ := member hi
    obtain ⟨x,y,z,t⟩ := w.domain o ho
    rcases h with e|e <;> subst i
    · exact ⟨x,y⟩
    exact ⟨z,t⟩
  · rw [split,w.norm]; grind
  rw [split]
  change p * avg os Output.r + (1-p)*avg os Output.s = 1
  rw [w.firstMean,w.secondMean]
  grind

theorem entropy (w : Channel os p a b L φ) :
    2*total (flatten p os) φ.f = φ.f a + φ.f b := by
  rw [split]
  have := congrArg (fun z => p*z) w.firstCost
  have := congrArg (fun z => (1-p)*z) w.secondCost
  grind

theorem contacts (w : Channel os p a b L φ) :
    Supported (flatten p os) a b ↔ BSC os p a b := by
  constructor
  · intro all
    have form (i : Output K) (hi : i ∈ os) :
        (i.r = a ∧ i.s = b) ∨ (i.r = b ∧ i.s = a) := by
      have h := all ⟨i.q*p,i.r⟩ (List.mem_flatMap.mpr ⟨i,hi,by simp⟩)
      have k := all ⟨i.q*(1-p),i.s⟩ (List.mem_flatMap.mpr ⟨i,hi,by simp⟩)
      have m := w.mixture i hi
      have := w.hab
      have := w.mid
      change i.r = a ∨ i.r = b at h
      change i.s = a ∨ i.s = b at k
      rcases h with hr|hr <;> rcases k with hs|hs <;> rw [hr,hs] at m <;> grind
    refine ⟨?_,form⟩
    have ne : os ≠ [] := by
      intro e
      have := w.norm
      rw [e] at this
      simp [avg] at this
      grind
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil os ne
    have mix := w.mixture i hi
    have := w.mid
    have diff : 0 < b-a := by have := w.hab; grind
    have eq : (b-a)*(2*p-1) = 0 := by
      rcases form i hi with ⟨hr,hs⟩|⟨hr,hs⟩ <;> rw [hr,hs] at mix <;> grind
    have := cancel_pos diff eq
    grind
  intro bsc i hi
  obtain ⟨o,ho,h⟩ := member hi
  obtain h' := bsc.2 o ho
  rcases h with e|e <;> subst i
  · exact h'.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  exact h'.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)


/-- Twice the critical scalar inequality, in the coordinates r₊,r₋.
The three free coefficients multiply constraints with zero mean. -/
def slack (p a b : K) (φ ξ : Jet K) (β A B : K) (i : Output K) : K :=
  ξ.f a + ξ.f b - 2*mix p ξ.f i
    + β*(2*mix p φ.f i-φ.f a-φ.f b)
    + A*(φ.f i.r-φ.f i.s) + B*(i.r-1)

def Test (os : List (Output K)) (p a b : K) (φ ξ : Jet K) : Prop :=
  ∃ β A B, ∀ i ∈ os, 0 ≤ slack p a b φ ξ β A B i ∧
    (slack p a b φ ξ β A B i = 0 →
      (i.r = a ∧ i.s = b) ∨ (i.r = b ∧ i.s = a))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem slack_sum (os : List (Output K)) (p a b : K) (φ ξ : Jet K) (β A B : K) :
    avg os (slack p a b φ ξ β A B) =
      (ξ.f a+ξ.f b-β*(φ.f a+φ.f b)-B)*avg os (fun _ => 1) -
      2*total (flatten p os) ξ.f + β*2*total (flatten p os) φ.f +
      A*(avg os (fun i => φ.f i.r) - avg os (fun i => φ.f i.s)) + B*avg os Output.r := by
  induction os with
  | nil => simp [avg,total,flatten]; grind
  | cons i os ih =>
    simp only [total,flatten,avg,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,List.sum_cons,slack,mix] at ih ⊢
    grind

theorem avg_nonneg {g : Output K → K} (q : ∀ i ∈ os, 0 < i.q) (pos : ∀ i ∈ os, 0 ≤ g i) :
    0 ≤ avg os g ∧ (avg os g = 0 → ∀ i ∈ os, g i = 0) := by
  induction os with
  | nil => simp [avg]
  | cons i os ih =>
    obtain ⟨le,eq⟩ := ih (fun j hj => q j (by simp [hj])) (fun j hj => pos j (by simp [hj]))
    have hq := q i (by simp)
    have := OrderedRing.mul_nonneg (show 0 ≤ i.q by grind) (pos i (by simp))
    simp only [avg,List.map_cons,List.sum_cons] at le eq ⊢
    refine ⟨by grind,?_⟩
    intro ht j hj
    rcases List.mem_cons.mp hj with e|e
    · subst j; exact cancel_pos hq (by grind)
    exact eq (by grind) j e

theorem critical_case (w : Channel os p a b L φ) (t : Test os p a b φ ξ) :
    2*total (flatten p os) ξ.f ≤ ξ.f a + ξ.f b ∧
    (2*total (flatten p os) ξ.f = ξ.f a + ξ.f b ↔ BSC os p a b) := by
  obtain ⟨β,A,B,h⟩ := t
  let g := slack p a b φ ξ β A B
  obtain ⟨pos,eq⟩ := avg_nonneg w.q0 (g:=g) (fun i hi => (h i hi).1)
  have e : avg os g = ξ.f a + ξ.f b - 2*total (flatten p os) ξ.f := by
    have := congrArg (fun z => β*z) (entropy w)
    have t : avg os (fun i => φ.f i.r) = avg os (fun i => φ.f i.s) := by
      have := w.firstCost
      have := w.secondCost
      grind
    unfold g
    rw [slack_sum,w.norm,w.firstMean,t]
    grind
  refine ⟨by grind,?_,fun bsc => two_point (base_of_channel w) ((contacts w).mpr bsc) _⟩
  intro value
  have zero := eq (show avg os g = 0 by grind)
  apply (contacts w).mp
  intro i hi
  obtain ⟨o,ho,he⟩ := member hi
  have h' := (h o ho).2 (zero o ho)
  rcases he with e|e <;> subst i
  · exact h'.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  exact h'.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)

#print axioms base_of_channel
#print axioms entropy
#print axioms contacts
#print axioms slack_sum
#print axioms critical_case
end BinaryUpper
