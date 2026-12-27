import Posterior
open Lean.Grind
namespace BinaryUpper

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

variable {p a b L T α : K} {os : List (Output K)} {φ ξ f j : Jet K}

theorem flat (m : Regular j L) (zero : ∀ z, 0 < z → z < L → j.dd z = 0)
    (ha : 0 < a) (al : a < L) {x : K} (hx : 0 ≤ x) (xl : x ≤ L) :
    j.f x = j.f a + (x-a)*j.d a := by
  have same {z : K} (hz : 0 < z) (zl : z < L) : j.d z = j.d a := by
    by_cases za : z < a
    · obtain ⟨y,h₁,h₂,e⟩ := m.slope hz za al
      rw [zero y (by grind) (by grind)] at e
      grind
    by_cases az : a < z
    · obtain ⟨y,h₁,h₂,e⟩ := m.slope ha az zl
      rw [zero y (by grind) (by grind)] at e
      grind
    rw [show z = a by grind]
  by_cases xa : x < a
  · obtain ⟨z,h₁,h₂,e⟩ := m.value hx xa (by grind)
    rw [same (by grind) (by grind)] at e
    grind
  by_cases ax : a < x
  · obtain ⟨z,h₁,h₂,e⟩ := m.value (by grind) ax xl
    rw [same (by grind) (by grind)] at e
    grind
  rw [show x = a by grind]
  grind

/-- This covers both endpoints where the strictly concave transform
is unavailable. Equal curvatures differ by an affine term. -/
theorem affine_case (w : Channel os p a b L φ) (c : K)
    (m : Regular (sub (sub f φ 0) ξ c) L)
    (eq : ∀ x, 0 < x → x < L → f.dd x = c*ξ.dd x) :
    2*total (flatten p os) f.f - (f.f a+f.f b) =
      c*(2*total (flatten p os) ξ.f - (ξ.f a+ξ.f b)) := by
  let J := sub (sub f φ 0) ξ c
  let v := J.f a - J.d a*a
  let G := affine φ ξ 0 c (J.d a) v
  have zero (x : K) (hx : 0 < x) (xl : x < L) : J.dd x = 0 := by
    simp only [J,sub,eq x hx xl]
    grind
  have form (x : K) (hx : 0 ≤ x) (xl : x ≤ L) : f.f x = G x := by
    have := flat (j:=J) m zero w.ha (by have := w.hab; have := w.hb; grind) hx xl
    simp only [J,sub,G,v,affine] at this ⊢
    grind
  have b0 := base_of_channel w
  have v₁ : total (flatten p os) f.f ≤ total (flatten p os) G :=
    (total_le b0.positive (fun i hi => by
      rw [form i.x (b0.domain i hi).1 (b0.domain i hi).2]; exact Std.le_refl _)).1
  have v₂ : total (flatten p os) G ≤ total (flatten p os) f.f :=
    (total_le b0.positive (fun i hi => by
      rw [form i.x (b0.domain i hi).1 (b0.domain i hi).2]; exact Std.le_refl _)).1
  have h := w.ha
  have h' := w.hab
  have h'' := w.hb
  rw [show total (flatten p os) f.f = total (flatten p os) G by grind,
    form a (by grind) (by grind), form b (by grind) (by grind)]
  unfold G
  rw [total_affine,b0.mass,b0.mean]
  unfold affine
  have := congrArg (fun z => J.d a*z) w.mid
  grind

/-- All orders through eight thirds, including the affine and critical
endpoints, from the one pointwise test and ordinary calculus inputs. -/
theorem binary_upper (P : Powers K) (a0 : 0 < α) (a8 : 3*α ≤ 8) (t : 3*T = 5)
    (w : Channel os p a b L φ) (pointwise : Test os p a b φ ξ)
    (convex : Regular φ L) (pos : ∀ x, 0 < x → x < L → 0 < φ.dd x)
    (test : ∀ c, Regular (sub ξ φ c) L)
    (comb : ∀ c z, Regular (sub (sub f φ c) ξ z) L)
    (dd1 : ∀ x, 0 < x → x < L → ξ.dd x = φ.dd x*critical P T x)
    (dd2 : ∀ x, 0 < x → x < L → f.dd x = φ.dd x*transform P α x) :
    2*total (flatten p os) f.f ≤ f.f a + f.f b ∧
    (2*total (flatten p os) f.f = f.f a + f.f b ↔ α = 1 ∨ BSC os p a b) := by
  obtain ⟨le,iff⟩ := critical_case w pointwise
  by_cases one : α = 1
  · have eq (x : K) (hx : 0 < x) (xl : x < L) : f.dd x = 0*ξ.dd x := by
      rw [dd2 x hx xl,one]
      unfold transform
      grind
    have := affine_case w 0 (comb 0 0) eq
    grind
  by_cases small : 3*α < 8
  · obtain ⟨u,i⟩ := powers_below P a0 small one t convex pos test comb dd1 dd2
      (base_of_channel w) (entropy w) le
    exact ⟨u,fun h => Or.inr ((contacts w).mp (i.mp h)),fun h =>
      i.mpr ((contacts w).mpr (h.resolve_left one))⟩
  have isT : α-1 = T := by grind
  have pc := OrderedRing.mul_pos a0 (show 0 < T by grind)
  have eq (x : K) (hx : 0 < x) (xl : x < L) : f.dd x = (α*T)*ξ.dd x := by
    rw [dd2 x hx xl,dd1 x hx xl]
    unfold transform critical
    rw [isT]
    grind
  have h := affine_case w (α*T) (comb 0 (α*T)) eq
  have bound := OrderedRing.mul_le_mul_of_nonneg_left le (show 0 ≤ α*T by grind)
  refine ⟨by grind,?_,?_⟩
  · intro equality
    have := cancel_pos pc
      (show α*T*(2*total (flatten p os) ξ.f - (ξ.f a+ξ.f b)) = 0 by grind)
    exact Or.inr (iff.mp (by grind))
  intro e
  exact two_point (base_of_channel w) ((contacts w).mpr (e.resolve_left one)) _

/-- Positive power extended at zero, with range restricted to the
nonnegative likelihood ratios by the channel hypothesis. -/
noncomputable def raw (P : Powers K) (α x : K) : K := by
  classical
  exact if 0 < x then P.pow x α else 0

noncomputable def rawJet (P : Powers K) (α : K) (φ : Jet K) (der : K → K) : Jet K where
  f := raw P α
  d := der
  dd x := φ.dd x*transform P α x

/-- Raw moment form with target pair 1-x,1+x. -/
theorem binary_power (P : Powers K) (a0 : 0 < α) (a8 : 3*α ≤ 8) (t : 3*T = 5)
    (x : K) (w : Channel os p (1-x) (1+x) L φ)
    (pointwise : Test os p (1-x) (1+x) φ ξ)
    (convex : Regular φ L) (pos : ∀ y, 0 < y → y < L → 0 < φ.dd y)
    (test : ∀ c, Regular (sub ξ φ c) L)
    (der : K → K) (comb : ∀ c z, Regular (sub (sub (rawJet P α φ der) φ c) ξ z) L)
    (dd1 : ∀ y, 0 < y → y < L → ξ.dd y = φ.dd y*critical P T y) :
    2*total (flatten p os) (raw P α) ≤ raw P α (1-x) + raw P α (1+x) ∧
    (2*total (flatten p os) (raw P α) = raw P α (1-x) + raw P α (1+x) ↔
      α = 1 ∨ BSC os p (1-x) (1+x)) :=
  binary_upper P a0 a8 t w pointwise convex pos test comb dd1 (fun _ _ _ => rfl)

#print axioms binary_power
#print axioms flat
#print axioms affine_case
#print axioms binary_upper
end BinaryUpper
