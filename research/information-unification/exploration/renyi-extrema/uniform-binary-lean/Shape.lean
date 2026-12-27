import Std
open Lean.Grind
namespace BinaryUpper

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- Values at the endpoints are used for the function only. -/
structure Jet (K : Type) where
  f : K → K
  d : K → K
  dd : K → K

def sub (j h : Jet K) (c : K) : Jet K where
  f x := j.f x - c*h.f x
  d x := j.d x - c*h.d x
  dd x := j.dd x - c*h.dd x

/-- Two ordinary mean value theorem instances. No endpoint differentiability. -/
structure Regular (j : Jet K) (L : K) : Prop where
  value : ∀ {x y}, 0 ≤ x → x < y → y ≤ L →
    ∃ z, x < z ∧ z < y ∧ j.f y - j.f x = (y-x)*j.d z
  slope : ∀ {x y}, 0 < x → x < y → y < L →
    ∃ z, x < z ∧ z < y ∧ j.d y - j.d x = (y-x)*j.dd z

def remainder (j : Jet K) (a x : K) : K := j.f x - j.f a - (x-a)*j.d a

def changeD (j : Jet K) (a b : K) : K := j.d b - j.d a

def Rises (L : K) (k : K → K) : Prop :=
  ∀ {x y}, 0 < x → x < y → y < L → k x < k y

/-- Strict concavity of k as a function of h, written without quotients. -/
def Chords (L : K) (k h : K → K) : Prop :=
  ∀ {x y z}, 0 < x → x < y → y < z → z < L →
    (k z - k x)*(h y - h x) < (k y - k x)*(h z - h x)

variable {j : Jet K} {L a b x y : K}

theorem cancel_pos {d z : K} (hd : 0 < d) (he : d*z = 0) : z = 0 := by
  by_cases hn : z < 0
  · have := OrderedRing.mul_pos hd (show 0 < -z by grind)
    grind
  by_cases hp : 0 < z
  · have := OrderedRing.mul_pos hd hp
    grind
  grind

theorem quotient_pos (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have he : a / b * b = a := Field.div_mul_cancel (by grind)
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ -(a / b) by grind) (show 0 ≤ b by grind)
  grind

theorem d_rise (m : Regular j L) (hx : 0 < x) (hxy : x < y) (hy : y < L)
    (pos : ∀ z, x < z → z < y → 0 < j.dd z) : j.d x < j.d y := by
  obtain ⟨z,h₁,h₂,e⟩ := m.slope hx hxy hy
  have := OrderedRing.mul_pos (show 0 < y-x by grind) (pos z h₁ h₂)
  grind

theorem d_fall (m : Regular j L) (hx : 0 < x) (hxy : x < y) (hy : y < L)
    (neg : ∀ z, x < z → z < y → j.dd z < 0) : j.d y < j.d x := by
  obtain ⟨z,h₁,h₂,e⟩ := m.slope hx hxy hy
  have := OrderedRing.mul_pos (show 0 < y-x by grind)
    (show 0 < -j.dd z by have := neg z h₁ h₂; grind)
  grind

theorem rem_mvt (m : Regular j L) (a : K) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ L) :
    ∃ z, x < z ∧ z < y ∧ remainder j a y - remainder j a x =
        (y-x)*(j.d z-j.d a) := by
  obtain ⟨z,h₁,h₂,e⟩ := m.value hx hxy hy
  refine ⟨z,h₁,h₂,?_⟩
  unfold remainder
  grind

theorem rem_rise (m : Regular j L) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ L)
    (pos : ∀ z, x < z → z < y → j.d a < j.d z) :
    remainder j a x < remainder j a y := by
  obtain ⟨z,h₁,h₂,e⟩ := rem_mvt m a hx hxy hy
  have := OrderedRing.mul_pos (show 0 < y-x by grind)
    (show 0 < j.d z-j.d a by have := pos z h₁ h₂; grind)
  grind

theorem rem_fall (m : Regular j L) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ L)
    (neg : ∀ z, x < z → z < y → j.d z < j.d a) :
    remainder j a y < remainder j a x := by
  obtain ⟨z,h₁,h₂,e⟩ := rem_mvt m a hx hxy hy
  have := OrderedRing.mul_pos (show 0 < y-x by grind)
    (show 0 < j.d a-j.d z by have := neg z h₁ h₂; grind)
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rem_self (j : Jet K) (a : K) : remainder j a a = 0 := by
  unfold remainder
  grind

theorem rem_positive (m : Regular j L) (ha : 0 < a) (hab : a < b) (hb : b < L)
    (pos : ∀ z, 0 < z → z < L → 0 < j.dd z) : 0 < remainder j a b := by
  rw [← rem_self j a]
  apply rem_rise m (by grind) hab (by grind)
  intro z az zb
  exact d_rise m ha az (by grind) (fun u _ _ => pos u (by grind) (by grind))

theorem third_tangent (m : Regular j L) (ha : 0 < a) (hab : a < b) (hb : b < L)
    (h : remainder j a b = 0) : ∃ c, a < c ∧ c < b ∧ j.d c = j.d a := by
  obtain ⟨z,h₁,h₂,e⟩ := rem_mvt m a (by grind) hab (by grind)
  rw [h,rem_self] at e
  have := cancel_pos (show 0 < b-a by grind) (show (b-a)*(j.d z-j.d a) = 0 by grind)
  exact ⟨z,h₁,h₂,by grind⟩

theorem second_zero (m : Regular j L) (ha : 0 < a) (hab : a < b) (hb : b < L)
    (h : j.d b = j.d a) : ∃ c, a < c ∧ c < b ∧ j.dd c = 0 := by
  obtain ⟨z,h₁,h₂,e⟩ := m.slope ha hab hb
  exact ⟨z,h₁,h₂,cancel_pos (show 0 < b-a by grind) (by grind)⟩

/-- A tangent at a meeting the graph again at b must have a smaller
slope than the graph there if the second derivative crosses upward once. -/
theorem derivative_gap (m : Regular j L) (ha : 0 < a) (hab : a < b) (hb : b < L)
    (h : remainder j a b = 0)
    (up : ∀ u v, 0 < u → u < v → v < L → j.dd u = 0 → 0 < j.dd v) :
    0 < changeD j a b := by
  obtain ⟨c,ac,cb,ec⟩ := third_tangent m ha hab hb h
  obtain ⟨u,au,uc,eu⟩ := second_zero m ha ac (by grind) ec
  have hr := d_rise m (by grind) cb hb
    (fun z _ _ => up u z (by grind) (by grind) (by grind) eu)
  unfold changeD
  grind

/-- The prescribed two crossings give strict negativity of the error
outside the two tangent contacts, including at the support endpoints. -/
theorem two_tangents (m : Regular j L) (ha : 0 < a) (hab : a < b) (hb : b < L)
    (val : remainder j a b = 0) (der : j.d b = j.d a)
    (shape : ∀ u v, 0 < u → u < v → v < L → j.dd u = 0 → j.dd v = 0 →
      (∀ z, 0 < z → z < u → j.dd z < 0) ∧
      (∀ z, u < z → z < v → 0 < j.dd z) ∧
      (∀ z, v < z → z < L → j.dd z < 0))
    (hx : 0 ≤ x) (hL : x ≤ L) (na : x ≠ a) (nb : x ≠ b) :
    remainder j a x < 0 := by
  obtain ⟨c,ac,cb,ec⟩ := third_tangent m ha hab hb val
  obtain ⟨u,au,uc,eu⟩ := second_zero m ha ac (by grind) ec
  obtain ⟨v,cv,vb,ev⟩ := second_zero m (by grind) cb hb (by grind)
  obtain ⟨left,mid,right⟩ := shape u v (by grind) (by grind) (by grind) eu ev
  by_cases xa : x < a
  · rw [← rem_self j a]
    apply rem_rise m hx xa (by grind)
    intro z xz za
    exact d_fall m (by grind) za (by grind)
      (fun r _ _ => left r (by grind) (by grind))
  by_cases bx : b < x
  · rw [← val]
    apply rem_fall m (by grind) bx hL
    intro z bz zx
    rw [← der]
    exact d_fall m (by grind) bz (by grind)
      (fun r _ _ => right r (by grind) (by grind))
  by_cases xc : x ≤ c
  · rw [← rem_self j a]
    apply rem_fall m (by grind) (by grind) hL
    intro z az zx
    by_cases zu : z ≤ u
    · exact d_fall m ha az (by grind)
        (fun r _ _ => left r (by grind) (by grind))
    rw [← ec]
    exact d_rise m (by grind) (by grind) (by grind) (fun r _ _ => mid r (by grind) (by grind))
  rw [← val]
  apply rem_rise m hx (by grind) (by grind)
  intro z xz zb
  by_cases vz : v ≤ z
  · rw [← der]
    exact d_fall m (by grind) zb hb
      (fun r _ _ => right r (by grind) (by grind))
  rw [← ec]
  exact d_rise m (by grind) (by grind) (by grind) (fun r _ _ => mid r (by grind) (by grind))

#print axioms derivative_gap
#print axioms two_tangents
end BinaryUpper
