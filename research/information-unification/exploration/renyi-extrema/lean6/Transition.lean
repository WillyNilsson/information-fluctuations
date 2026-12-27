import Std
open Lean.Grind
namespace BinaryTransition
variable {K X : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- X consists of admissible oriented channels modulo equivalence.
The argument of the normalized score is the order α itself. -/
def Wins (score : K → X → K) (a : K) (x : X) := ∀ y, score a y ≤ score a x

variable {score : K → X → K} {U : K → X} {Z : X} {p : X → K}

structure Window (score : K → X → K) (U : K → X) (Z : X) (p : X → K)
    (a : K) : Prop where
  range : ∀ x, 2*p x ≤ 1
  near : ∀ x, 10000*p x ≤ 4967 → x ≠ Z → score a x < score a Z
  planes : ∀ x, 4967 ≤ 10000*p x → 100000*p x ≤ 49995 → score a x < score a Z
  bias : ∀ x, 49995 ≤ 100000*p x → 2*p x < 1 → score a x < score a (U a)
  uniform : ∀ x, 2*p x = 1 → x ≠ U a → score a x < score a (U a)

theorem reduce {a : K} (w : Window score U Z p a) (x : X) :
    x = U a ∨ x = Z ∨ score a x < score a Z ∨ score a x < score a (U a) := by
  by_cases u : x = U a
  · exact .inl u
  by_cases z : x = Z
  · exact .inr (.inl z)
  have := w.range x
  by_cases h : 10000*p x ≤ 4967
  · exact .inr (.inr (.inl (w.near x h z)))
  by_cases k : 100000*p x ≤ 49995
  · exact .inr (.inr (.inl (w.planes x (by grind) k)))
  right
  right
  right
  by_cases q : 2*p x = 1
  · exact w.uniform x q u
  exact w.bias x (by grind) (by grind)

theorem winners {a : K} (w : Window score U Z p a) (x : X) :
    Wins score a x ↔
      (x = U a ∧ score a Z ≤ score a (U a)) ∨
      (x = Z ∧ score a (U a) ≤ score a Z) := by
  constructor
  · intro win
    have := win Z
    have := win (U a)
    have := reduce w x
    grind
  · intro hx y
    have := reduce w y
    grind

/-- The order bounds are cleared of decimal denominators. -/
def Inside (a : K) := 27307735 ≤ 1000000*a ∧ 100*a ≤ 2731

def Bracket (a : K) :=
  2730773513924514 < 100000000000000*a ∧ 100000000000000*a < 2730773513924515

structure Curves (score : K → X → K) (U : K → X) (Z : X) : Prop where
  falling : ∀ a b, Inside a → Inside b → a < b → score b (U b) ≤ score a (U a)
  rising : ∀ a b, Inside a → Inside b → a < b → score a Z < score b Z

theorem crossing {l h : K} (c : Curves score U Z)
    (lo : 100000000000000*l = 2730773513924514)
    (hi : 100000000000000*h = 2730773513924515)
    (left : score l Z < score l (U l)) (right : score h (U h) < score h Z)
    (ivt : ∀ y, score l Z - score l (U l) ≤ y → y ≤ score h Z - score h (U h) →
      ∃ a, l ≤ a ∧ a ≤ h ∧ score a Z - score a (U a) = y) :
    ∃ r, Bracket r ∧ Inside r ∧ score r Z = score r (U r) ∧
      (∀ a, Inside a → a < r → score a Z < score a (U a)) ∧
      (∀ a, Inside a → r < a → score a (U a) < score a Z) := by
  obtain ⟨r,lr,rh,eq⟩ := ivt 0 (by grind) (by grind)
  have ltr : l < r := by grind
  have rth : r < h := by grind
  have inside : Inside r := by unfold Inside; grind
  refine ⟨r, by unfold Bracket; grind, inside, by grind, ?_, ?_⟩
  · intro a ha ar
    have := c.falling a r ha inside ar
    have := c.rising a r ha inside ar
    grind
  · intro a ha ra
    have := c.falling r a inside ha ra
    have := c.rising r a inside ha ra
    grind

/-- The prior jump distinguishes the two equivalence classes at the tie.
The high-order comparison supplies the unbounded part of the conclusion. -/
theorem transition {l h : K} (c : Curves score U Z)
    (lo : 100000000000000*l = 2730773513924514)
    (hi : 100000000000000*h = 2730773513924515)
    (left : score l Z < score l (U l)) (right : score h (U h) < score h Z)
    (ivt : ∀ y, score l Z - score l (U l) ≤ y → y ≤ score h Z - score h (U h) →
      ∃ a, l ≤ a ∧ a ≤ h ∧ score a Z - score a (U a) = y)
    (window : ∀ a, Inside a → Window score U Z p a)
    (tail : ∀ a, 2731 ≤ 100*a → ∀ x, x ≠ Z → score a x < score a Z)
    (uPrior : ∀ a, Inside a → 2*p (U a) = 1) (zPrior : 2*p Z < 1) :
    ∃ r, Bracket r ∧ U r ≠ Z ∧
      (∀ a, Inside a → (score a Z = score a (U a) ↔ a = r)) ∧
      (∀ a, 27307735 ≤ 1000000*a → a < r → ∀ x, Wins score a x ↔ x = U a) ∧
      (∀ x, Wins score r x ↔ x = U r ∨ x = Z) ∧
      (∀ a, r < a → ∀ x, Wins score a x ↔ x = Z) := by
  obtain ⟨r,b,i,eq,before,after⟩ := crossing c lo hi left right ivt
  have hp := uPrior r i
  have rb := i.1
  have rt := i.2
  refine ⟨r,b,by grind,?_,?_,?_,?_⟩
  · intro a ha
    have := before a ha
    have := after a ha
    grind
  · intro a base ar x
    have ha : Inside a := by unfold Inside; grind
    have := before a ha ar
    rw [winners (window a ha)]
    grind
  · intro x
    rw [winners (window r i)]
    grind
  · intro a ra x
    by_cases h : 2731 ≤ 100*a
    · constructor
      · intro w
        have := w Z
        have := tail a h x
        grind
      · intro e y
        have := tail a h y
        grind
    · have ha : Inside a := by unfold Inside; grind
      have := after a ha ra
      rw [winners (window a ha)]
      grind

#print axioms reduce
#print axioms winners
#print axioms crossing
#print axioms transition
end BinaryTransition
