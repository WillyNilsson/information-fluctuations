import Std
open Lean.Grind
namespace BinaryPlanes

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- Chord excess multiplied by the cell width. -/
def excess (f : K → K) (x y z : K) :=
  (y-x)*f z - (y-z)*f x - (z-x)*f y

theorem interpolate {f : K → K} {x y z e : K}
    (xy : x < y) (xz : x ≤ z) (zy : z ≤ y)
    (left : e < f x) (right : e < f y)
    (bound : -(y-x)*e ≤ excess f x y z) : 0 < f z := by
  unfold excess at bound
  have a := OrderedRing.mul_nonneg (show 0 ≤ y-z by grind) (show 0 ≤ f x-e by grind)
  have b := OrderedRing.mul_nonneg (show 0 ≤ z-x by grind) (show 0 ≤ f y-e by grind)
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ -f z by grind)
  by_cases h : z < y
  · have := OrderedRing.mul_pos (show 0 < y-z by grind) (show 0 < f x-e by grind)
    grind
  · have := OrderedRing.mul_pos (show 0 < z-x by grind) (show 0 < f y-e by grind)
    grind

theorem tangent {s t r d slope : K} {f : K → K}
    (st : s ≤ t) (tr : t ≤ r)
    (line : f t ≤ f s + (t-s)*slope)
    (a : f s < d) (b : f s + (r-s)*slope < d) : f t < d := by
  by_cases h : 0 ≤ slope
  · have := OrderedRing.mul_nonneg (show 0 ≤ r-t by grind) h
    grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ t-s by grind) (show 0 ≤ -slope by grind)
    grind

/-- Two tangent tests at each end of the prior interval. -/
theorem box {D : K → K} {F : K → K → K} {l p h s t r : K}
    (lh : l < h) (lp : l ≤ p) (ph : p ≤ h) (st : s ≤ t) (tr : t ≤ r)
    (concave : 0 ≤ excess (fun i => D i - F i t) l h p)
    (tests : ∀ i, i = l ∨ i = h → ∃ slope,
      F i t ≤ F i s + (t-s)*slope ∧ F i s < D i ∧ F i s + (r-s)*slope < D i) :
    F p t < D p := by
  have ends (i) (hi : i = l ∨ i = h) : 0 < D i - F i t := by
    obtain ⟨m,line,a,b⟩ := tests i hi
    have := tangent (f := F i) st tr line a b
    grind
  have := interpolate (f := fun i => D i - F i t) (e := 0) lh lp ph
    (ends l (.inl rfl)) (ends h (.inr rfl)) (by grind)
  grind

structure Plane (K : Type) where
  u : K
  v : K
  d₁ : K
  d₀ : K

def Plane.eval (P : Plane K) (a b z : K) :=
  P.u*a + P.v*b + P.d₁*z + P.d₀*(1-z)

def residual (P : Plane K) (L H : K → K) (z : K) :=
  L z - P.eval (H z) (H (1-z)) z

open scoped Classical
noncomputable section
def charge (c e : K) := if 0 ≤ c then c*e else 0

private theorem allowance {c w e a : K} (lo : 0 ≤ a) (hi : a ≤ w*e) :
    c*a ≤ w*charge c e := by
  unfold charge
  split
  · rename_i h
    have := OrderedRing.mul_nonneg h (show 0 ≤ w*e-a by grind)
    grind
  · rename_i h
    have := OrderedRing.mul_nonneg (show 0 ≤ -c by grind) lo
    grind

/-- The entropy chord error allowance supplied by the analytic estimate. -/
def error (x w : K) := if x = 0 then w else w*w/(8*x)

def budget (P : Plane K) (x y : K) :=
  charge P.u (error x (y-x)) + charge P.v (error (1-y) (y-x))

/-- A recursive partition with the two numerical tests on each leaf. -/
inductive Checked (P : Plane K) (L H : K → K) : K → K → Prop where
  | leaf {x y} (width : x < y)
      (left : budget P x y < residual P L H x)
      (right : budget P x y < residual P L H y) : Checked P L H x y
  | split {x m y} (left : Checked P L H x m) (right : Checked P L H m y) :
      Checked P L H x y

def EntropyBounds (H : K → K) := ∀ x y z, 0 ≤ x → x < y → y ≤ 1 →
  x ≤ z → z ≤ y → 0 ≤ excess H x y z ∧ excess H x y z ≤ (y-x)*error x (y-x)

def Concave (L : K → K) := ∀ x y z, 0 ≤ x → x < y → y ≤ 1 →
  x ≤ z → z ≤ y → 0 ≤ excess L x y z

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
private theorem identity (P : Plane K) (L H : K → K) (x y z : K) :
    excess (residual P L H) x y z = excess L x y z -
      P.u*excess H x y z - P.v*excess H (1-y) (1-x) (1-z) := by
  unfold excess residual Plane.eval
  grind

theorem spatial {P : Plane K} {L H : K → K} {x y : K}
    (c : Concave L) (e : EntropyBounds H) (tree : Checked P L H x y)
    (hx : 0 ≤ x) (hy : y ≤ 1) (z : K) (xz : x ≤ z) (zy : z ≤ y) :
    P.eval (H z) (H (1-z)) z ≤ L z := by
  have increasing {a b : K} (tree' : Checked P L H a b) : a < b := by
    induction tree' with
    | leaf w _ _ => exact w
    | split _ _ ih jh => grind
  induction tree with
  | @split x m y a b ih jh =>
    have := increasing a
    have := increasing b
    by_cases h : z ≤ m
    · exact ih hx (by grind) xz h
    · exact jh (by grind) hy (by grind) zy
  | @leaf x y w left right =>
    have la := c x y z hx w hy xz zy
    obtain ⟨a,b⟩ := e x y z hx w hy xz zy
    obtain ⟨d,f⟩ := e (1-y) (1-x) (1-z) (by grind) (by grind) (by grind)
      (by grind) (by grind)
    rw [show 1-x-(1-y)=y-x by grind] at f
    have hu := allowance (c := P.u) a b
    have hv := allowance (c := P.v) d f
    have pos := interpolate w xz zy left right (by
      rw [identity]
      unfold budget
      grind)
    unfold residual at pos
    grind

variable {R : Type}

def E (rs : List R) (w f : R → K) := (rs.map fun i => w i * f i).sum

private theorem average {P : Plane K} {rs : List R} {w a b z m : R → K} {ξ k : K}
    (wt : ∀ i ∈ rs, 0 ≤ w i)
    (bound : ∀ i ∈ rs, P.eval (a i) (b i) (z i) ≤ 1 - z i + ξ*z i - k*m i) :
    P.u*E rs w a + P.v*E rs w b + P.d₁*E rs w z +
    P.d₀*(E rs w (fun _ => 1) - E rs w z) ≤
    E rs w (fun _ => 1) - E rs w z + ξ*E rs w z - k*E rs w m := by
  induction rs with
  | nil => simp [E]; grind
  | cons i rs ih =>
    have tail := ih (fun j hj => wt j (by simp [hj])) (fun j hj => bound j (by simp [hj]))
    have head := OrderedRing.mul_le_mul_of_nonneg_left (bound i (by simp)) (wt i (by simp))
    unfold Plane.eval at head
    simp only [E,List.map_cons,List.sum_cons] at tail ⊢
    grind

/-- A row of the certificate at a particular prior and order.
A and B encode the two entropy constraints, ξ is (q/p)^t, k is q^t,
and m is the per-output contribution to the competing moment. -/
theorem beat {P : Plane K} {rs : List R} {w z m : R → K}
    {L H : K → K} {A B ξ k p MZ : K}
    (wt : ∀ i ∈ rs, 0 ≤ w i) (norm : E rs w (fun _ => 1) = 1)
    (post : ∀ i ∈ rs, 0 ≤ z i ∧ z i ≤ 1) (mean : E rs w z = p)
    (ent₁ : E rs w (fun i => H (z i)) = A) (ent₀ : E rs w (fun i => H (1-z i)) = B)
    (pos : 0 < k)
    (minor : ∀ i ∈ rs, L (z i) ≤ 1 - z i + ξ*z i - k*m i)
    (c : Concave L) (e : EntropyBounds H) (tree : Checked P L H 0 1)
    (gap : 1 - p + ξ*p - k*MZ < P.eval A B p) : E rs w m < MZ := by
  have bound (i) (hi : i ∈ rs) :
      P.eval (H (z i)) (H (1-z i)) (z i) ≤ 1 - z i + ξ*z i - k*m i := by
    obtain ⟨a,b⟩ := post i hi
    have := spatial c e tree (by grind) (by grind) (z i) a b
    have := minor i hi
    grind
  have h := average (P := P) (a := fun i => H (z i)) (b := fun i => H (1-z i))
    (z := z) (m := m) (ξ := ξ) (k := k) wt bound
  rw [norm, mean, ent₁, ent₀] at h
  unfold Plane.eval at gap
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ k by grind) (show 0 ≤ E rs w m - MZ by grind)
  grind

/-- Apply one certificate row. A,B are the prescribed entropy means,
ξ and k the two scale factors, Z the reference moment, and W the
posterior power function at the target order. Analytic inequalities
and the leaf and corner checks remain explicit inputs. -/
theorem row {P : Plane K} {rs : List R} {w z m : R → K}
    {L H W A B Z : K → K} {ξ k : K → K → K} {l p h s t r : K}
    (wt : ∀ i ∈ rs, 0 ≤ w i) (norm : E rs w (fun _ => 1) = 1)
    (post : ∀ i ∈ rs, 0 ≤ z i ∧ z i ≤ 1) (mean : E rs w z = p)
    (ent₁ : E rs w (fun i => H (z i)) = A p)
    (ent₀ : E rs w (fun i => H (1-z i)) = B p)
    (pos : 0 < k p t)
    (moment : ∀ i ∈ rs, k p t*m i = ξ p t*W (z i) + W (1-z i))
    (minor : ∀ x, 0 ≤ x → x ≤ 1 →
      L x ≤ ξ p t*(x-W x)+(1-x)-W (1-x))
    (c : Concave L) (e : EntropyBounds H) (tree : Checked P L H 0 1)
    (lh : l < h) (lp : l ≤ p) (ph : p ≤ h) (st : s ≤ t) (tr : t ≤ r) :
    let D := fun i => P.eval (A i) (B i) i
    let F := fun i j => 1 - i + ξ i j*i - k i j*Z j
    0 ≤ excess (fun i => D i - F i t) l h p →
    (∀ i, i = l ∨ i = h → ∃ slope,
      F i t ≤ F i s + (t-s)*slope ∧ F i s < D i ∧ F i s + (r-s)*slope < D i) →
    E rs w m < Z t := by
  intro D F concave tests
  have gap := box (D := D) (F := F) lh lp ph st tr concave tests
  apply beat (ξ := ξ p t) wt norm post mean ent₁ ent₀ pos _ c e tree gap
  intro i hi
  obtain ⟨a,b⟩ := post i hi
  have := minor (z i) a b
  rw [moment i hi]
  grind

#print axioms box
#print axioms spatial
#print axioms beat
#print axioms row
end
end BinaryPlanes
