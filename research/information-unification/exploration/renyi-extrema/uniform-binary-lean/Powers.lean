import Interpolation
open Lean.Grind
namespace BinaryUpper

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- Only powers of strictly positive bases are used in the curvature
comparison. Values of the original power moment at zero are separate. -/
structure Powers (K : Type) [Field K] [LT K] where
  pow : K → K → K
  pos : ∀ {x}, 0 < x → ∀ t, 0 < pow x t
  inc : ∀ {x y t}, 0 < x → x < y → 0 < t → pow x t < pow y t
  dec : ∀ {x y t}, 0 < x → x < y → t < 0 → pow y t < pow x t
  comp : ∀ {x}, 0 < x → ∀ t u, pow (pow x t) u = pow x (u*t)
  mvt : ∀ {x y}, 0 < x → x < y → ∀ u,
    ∃ z, x < z ∧ z < y ∧ pow y u - pow x u = (y-x)*(u*pow z (u-1))

variable {L α T : K}

def critical (P : Powers K) (T x : K) := P.pow x T
def transform (P : Powers K) (α x : K) := α*(α-1)*P.pow x (α-1)

theorem exponent_facts (a : 0 < α) (t : 0 < T) (small : α < 1+T) (nontrivial : α ≠ 1) :
    (α-1)/T < 1 ∧ 0 < α*(α-1)*((α-1)/T) := by
  have e : (α-1)/T*T = α-1 := Field.div_mul_cancel (by grind)
  constructor
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ (α-1)/T-1 by grind) (show 0 ≤ T by grind)
    grind
  have sq : 0 < (α-1)*(α-1) := by
    by_cases h : α < 1
    · have := OrderedRing.mul_pos (show 0 < 1-α by grind) (show 0 < 1-α by grind)
      grind
    exact OrderedRing.mul_pos (by grind) (by grind)
  have := OrderedRing.mul_pos a sq
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ -(α*(α-1)*((α-1)/T)) by grind)
    (show 0 ≤ T by grind)
  have := congrArg (fun x => α*(α-1)*x) e
  grind

/-- The transformation is strictly increasing and strictly concave
for the whole open range, including powers between zero and one. -/
theorem power_chords (P : Powers K) (L : K) (a : 0 < α) (t : 0 < T)
    (small : α < 1+T) (nontrivial : α ≠ 1) :
    Rises L (critical P T) ∧ Rises L (transform P α) ∧
    Chords L (transform P α) (critical P T) := by
  let h := critical P T
  let k := transform P α
  let q := (α-1)/T
  let D := fun v => (α*(α-1)*q)*P.pow v (q-1)
  have bound : q < 1 ∧ 0 < α*(α-1)*q := exponent_facts a t small nontrivial
  have hr : Rises L h := fun hx hxy _ => P.inc hx hxy t
  have pos (v : K) (hv : 0 < v) : 0 < D v := OrderedRing.mul_pos bound.2 (P.pos hv _)
  have fall (u v : K) (hu : 0 < u) (uv : u < v) : D v < D u := by
    have dec : P.pow v (q-1) < P.pow u (q-1) := P.dec hu uv (by grind)
    have := OrderedRing.mul_pos bound.2
      (show 0 < P.pow u (q-1)-P.pow v (q-1) by grind)
    unfold D
    grind
  have step {x y : K} (hx : 0 < x) (xy : x < y) (hy : y < L) :
      ∃ v, h x < v ∧ v < h y ∧ k y-k x = (h y-h x)*D v := by
    have hy' : 0 < y := by grind
    have id : q*T = α-1 := Field.div_mul_cancel (by grind)
    obtain ⟨v,xv,vy,eq⟩ := P.mvt (P.pos hx T) (P.inc hx xy t) q
    rw [P.comp hx,P.comp hy',id] at eq
    refine ⟨v,xv,vy,?_⟩
    have := congrArg (fun z => α*(α-1)*z) eq
    unfold h k critical transform D
    grind
  refine ⟨hr,?_,?_⟩
  · intro x y hx xy hy
    obtain ⟨v,xv,_,eq⟩ := step hx xy hy
    have vx : 0 < h x := P.pos hx T
    have := OrderedRing.mul_pos (show 0 < h y-h x by have := hr hx xy hy; grind)
      (pos v (by grind))
    change k x < k y
    grind
  intro x y z hx xy yz hz
  have hy : y < L := by grind
  have hy' : 0 < y := by grind
  obtain ⟨u,xu,uy,e₁⟩ := step hx xy hy
  obtain ⟨v,yv,vz,e₂⟩ := step hy' yz hz
  have px : 0 < h x := P.pos hx T
  have := fall u v (by grind) (by grind)
  have d₁ : 0 < h y-h x := by have := hr hx xy hy; grind
  have d₂ : 0 < h z-h y := by have := hr hy' yz hz; grind
  have proof := OrderedRing.mul_pos (OrderedRing.mul_pos d₁ d₂)
    (show 0 < D u-D v by grind)
  have := congrArg (fun w => w*(h z-h y)) e₁
  have := congrArg (fun w => w*(h y-h x)) e₂
  change (k z-k x)*(h y-h x) < (k y-k x)*(h z-h x)
  grind

/-- Solve the threshold test without division by three. -/
theorem eight_thirds (t : 3*T = 5) (lt : 3*α < 8) : 0 < T ∧ α < 1+T := by
  grind

#print axioms exponent_facts
#print axioms power_chords
#print axioms eight_thirds
end BinaryUpper
