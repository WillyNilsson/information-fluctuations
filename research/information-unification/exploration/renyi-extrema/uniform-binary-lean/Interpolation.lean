import Shape
open Lean.Grind
namespace BinaryUpper

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- Analytic hypotheses for the extension from the critical test.
For the binary theorem, φ is the Shannon integrand, T the normalized
critical power, h(x)=x^(5/3), and f is the requested power. -/
structure Curves (L : K) (φ T f : Jet K) (h k : K → K) : Prop where
  convex : Regular φ L
  positive : ∀ x, 0 < x → x < L → 0 < φ.dd x
  mTest : ∀ c, Regular (sub T φ c) L
  mComb : ∀ c z, Regular (sub (sub f φ c) T z) L
  test : ∀ x, 0 < x → x < L → T.dd x = φ.dd x*h x
  other : ∀ x, 0 < x → x < L → f.dd x = φ.dd x*k x
  hr : Rises L h
  kr : Rises L k
  strict : Chords L k h

variable {L a b : K} {φ T f : Jet K} {h k : K → K}

/-- The concave transform lies strictly above each chord in its
interior and strictly below the same line outside. -/
theorem line_shape (hr : Rises L h) (s : Chords L k h)
    {u v c z : K} (hu : 0 < u) (uv : u < v) (hv : v < L)
    (eu : k u = c+z*h u) (ev : k v = c+z*h v) :
    (∀ x, 0 < x → x < u → k x < c+z*h x) ∧
    (∀ x, u < x → x < v → c+z*h x < k x) ∧
    (∀ x, v < x → x < L → k x < c+z*h x) := by
  have rise : 0 < h v-h u := by have := hr hu uv hv; grind
  refine ⟨?_,?_,?_⟩
  · intro x hx xu
    have line := s hx xu uv hv
    rw [eu,ev] at line
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ k x-(c+z*h x) by grind)
      (show 0 ≤ h v-h u by grind)
    grind
  · intro x ux xv
    have line := s hu ux xv hv
    rw [eu,ev] at line
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ c+z*h x-k x by grind)
      (show 0 ≤ h v-h u by grind)
    grind
  intro x vx hx
  have line := s hu uv vx hx
  rw [eu,ev] at line
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ k x-(c+z*h x) by grind)
    (show 0 ≤ h v-h u by grind)
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rem_sub (j q : Jet K) (a b c : K) :
    remainder (sub j q c) a b = remainder j a b - c*remainder q a b := by
  unfold remainder sub
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem gap_sub (j q : Jet K) (a b c : K) :
    changeD (sub j q c) a b = changeD j a b - c*changeD q a b := by
  unfold changeD sub
  grind

/-- After subtracting a multiple of φ to force equal secant and
left tangent slopes, the right tangent slope is strictly larger. -/
theorem norm_pos (ha : 0 < a) (hab : a < b) (hb : b < L)
    (hp : ∀ x, 0 < x → x < L → 0 < φ.dd x)
    (hf : ∀ x, 0 < x → x < L → f.dd x = φ.dd x*k x)
    (rk : Rises L k) (c : K) (m : Regular (sub f φ c) L)
    (hc : remainder f a b = c*remainder φ a b) :
    0 < changeD f a b - c*changeD φ a b := by
  rw [← gap_sub]
  apply derivative_gap m ha hab hb
  · rw [rem_sub, hc]; grind
  intro u v hu uv hv e
  have up := hp u hu (by grind)
  have he : φ.dd u*(k u-c) = 0 := by
    change f.dd u - c*φ.dd u = 0 at e
    rw [hf u hu (by grind)] at e
    grind
  have := cancel_pos up he
  have rise := rk hu uv hv
  have pos := OrderedRing.mul_pos (hp v (by grind) hv) (show 0 < k v - c by grind)
  change 0 < f.dd v - c*φ.dd v
  rw [hf v (by grind) hv]
  grind

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem factored (d : Curves L φ T f h k) (c z x : K) (hx : 0 < x) (hL : x < L) :
    (sub (sub f φ c) T z).dd x = φ.dd x * (k x - (c+z*h x)) := by
  change (f.dd x - c*φ.dd x)-z*T.dd x = _
  rw [d.test x hx hL, d.other x hx hL]
  grind

theorem negative_between_tangencies (d : Curves L φ T f h k)
    (ha : 0 < a) (hab : a < b) (hb : b < L) (c z : K)
    (ev : remainder (sub (sub f φ c) T z) a b = 0)
    (ed : changeD (sub (sub f φ c) T z) a b = 0)
    {x : K} (hx : 0 ≤ x) (hL : x ≤ L) (na : x ≠ a) (nb : x ≠ b) :
    remainder (sub (sub f φ c) T z) a x < 0 := by
  apply two_tangents (d.mComb c z) ha hab hb ev (by unfold changeD at ed; grind)
    _ hx hL na nb
  intro u v hu uv hv eu ev'
  rw [factored d c z u hu (by grind)] at eu
  rw [factored d c z v (by grind) hv] at ev'
  have := cancel_pos (d.positive u hu (by grind)) eu
  have := cancel_pos (d.positive v (by grind) hv) ev'
  obtain ⟨l,m,r⟩ := line_shape d.hr d.strict hu uv hv
    (c:=c) (z:=z) (by grind) (by grind)
  refine ⟨?_,?_,?_⟩
  · intro y hy yu
    have := l y hy yu
    rw [factored d c z y hy (by grind)]
    have := OrderedRing.mul_pos (d.positive y hy (by grind))
      (show 0 < (c+z*h y)-k y by grind)
    grind
  · intro y uy yv
    have := m y uy yv
    rw [factored d c z y (by grind) (by grind)]
    exact OrderedRing.mul_pos (d.positive y (by grind) (by grind)) (by grind)
  intro y vy hy
  have := r y vy hy
  rw [factored d c z y (by grind) hy]
  have := OrderedRing.mul_pos (d.positive y (by grind) hy)
    (show 0 < (c+z*h y)-k y by grind)
  grind


def affine (φ T : Jet K) (c z u v x : K) : K := c*φ.f x + z*T.f x + u*x + v

/-- A majorant exact at both support values. The test coefficient is
strictly positive. No coefficient or contact is supplied as a premise. -/
theorem majorant (d : Curves L φ T f h k) (ha : 0 < a) (hab : a < b) (hb : b < L) :
    ∃ c z u v : K, 0 < z ∧ f.f a = affine φ T c z u v a ∧
      f.f b = affine φ T c z u v b ∧
      ∀ x, 0 ≤ x → x ≤ L → x ≠ a → x ≠ b → f.f x < affine φ T c z u v x := by
  have np := rem_positive d.convex ha hab hb d.positive
  let r := remainder f a b / remainder φ a b
  let t := remainder T a b / remainder φ a b
  have er : remainder f a b = r*remainder φ a b := (Field.div_mul_cancel (by grind)).symm
  have et : remainder T a b = t*remainder φ a b := (Field.div_mul_cancel (by grind)).symm
  have reg : Regular (sub f φ r) L := by
    have e : sub (sub f φ r) T 0 = sub f φ r := by
      simp only [sub, Semiring.zero_mul]
      congr 1 <;> funext x <;> grind
    rw [← e]
    exact d.mComb r 0
  have rpos := norm_pos ha hab hb d.positive d.other d.kr r reg er
  have tpos := norm_pos ha hab hb d.positive d.test d.hr t (d.mTest t) et
  let z := (changeD f a b-r*changeD φ a b)/(changeD T a b-t*changeD φ a b)
  let c := r-z*t
  have ez : z*(changeD T a b-t*changeD φ a b) = changeD f a b-r*changeD φ a b :=
    Field.div_mul_cancel (by grind)
  have rem : remainder (sub (sub f φ c) T z) a b = 0 := by
    rw [rem_sub,rem_sub,er,et]
    unfold c
    grind
  have gap : changeD (sub (sub f φ c) T z) a b = 0 := by
    rw [gap_sub,gap_sub]
    unfold c
    grind
  let j := sub (sub f φ c) T z
  let u := j.d a
  let v := j.f a - u*a
  have form (x : K) : f.f x - affine φ T c z u v x = remainder j a x := by
    simp only [remainder, affine, v, u, j, sub]
    grind
  refine ⟨c,z,u,v,quotient_pos rpos tpos,?_,?_,?_⟩
  · have := form a
    rw [rem_self] at this
    grind
  · have := form b
    change remainder j a b = 0 at rem
    grind
  intro x hx hL na nb
  have neg := negative_between_tangencies d ha hab hb c z rem gap hx hL na nb
  have := form x
  change remainder j a x < 0 at neg
  grind

#print axioms line_shape
#print axioms norm_pos
#print axioms negative_between_tangencies
#print axioms majorant
end BinaryUpper
