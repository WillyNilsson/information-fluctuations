import Average
open Lean.Grind
namespace UniformShift.Compressed
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

/-- Endpoint comparison. y is the chosen nonnegative partner envelope,
usually the positive part of the specified affine formula. -/
structure Stage (I K : Type) where
  c : K
  X : I → K
  y : I → I → K
  F : I → I → K
  g : I → K
  z : I → K

structure Valid (d : Data I K) (w : Rows I K) (s : Stage I K) : Prop where
  pos : 0 < s.c
  drift : ∀ i ∈ d.M, 0 ≤ s.g i
  row : ∀ i ∈ d.M, ∀ j ∈ d.M, 0 ≤ s.y i j ∧
    w.α i*w.α i*s.X i*s.y i j ≤ s.c*w.D i*(s.F i j-(2-2*w.α i))

/-- The unnormalized interpolation uses barycentric weights u,v.
Only the higher endpoint is required to have positive weight. -/
structure Between (d : Data I K) (w : Rows I K) (s t : Stage I K) (u v : K) : Prop where
  weights : 0 ≤ u ∧ 0 < v ∧ u+v=1
  scale : w.c=u*s.c+v*t.c
  rows : ∀ i ∈ d.M, d.X i ≤ u*s.X i+v*t.X i
  partners : ∀ i ∈ d.M, ∀ j ∈ d.M,
    (w.q i).ker d j ≤ u*s.y i j+v*t.y i j ∧
      0 ≤ (t.X i-s.X i)*(t.y i j-s.y i j)

/-- Direct proof of the required chord estimate. The sign of the
actual kernel y is unrestricted. In particular, if the X endpoints
coincide then no monotonicity of the y endpoints is needed. -/
theorem chord {u v X y X₀ X₁ y₀ y₁ : K}
    (wt : 0 ≤ u ∧ 0 < v ∧ u+v=1) (nx : 0 ≤ X) (n₀ : 0 ≤ y₀) (n₁ : 0 ≤ y₁)
    (xcap : X ≤ u*X₀+v*X₁) (ycap : y ≤ u*y₀+v*y₁)
    (co : 0 ≤ (X₁-X₀)*(y₁-y₀)) :
    X*y ≤ u*(X₀*y₀)+v*(X₁*y₁) := by
  obtain ⟨nu,pv,sum⟩ := wt
  have nv : 0 ≤ v := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left ycap nx
  have ny : 0 ≤ u*y₀+v*y₁ := by
    have := OrderedRing.mul_nonneg nu n₀
    have := OrderedRing.mul_nonneg nv n₁
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_right xcap ny
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg nu nv) co
  have := congrArg (fun z => z*(u*(X₀*y₀)+v*(X₁*y₁))) sum
  grind

/-- Division by the actual scale c changes the interpolation weights. -/
theorem rates {u v c a b : K} (wt : 0 ≤ u ∧ 0 < v ∧ u+v=1)
    (pc : 0 < c) (pa : 0 < a) (pb : 0 < b) (mix : c=u*a+v*b) :
    ∃ l r, 0 ≤ l ∧ 0 < r ∧ l+r=1 ∧ l*c=u*a ∧ r*c=v*b := by
  have el : u*a/c*c=u*a := Field.div_mul_cancel (by grind)
  have er : v*b/c*c=v*b := Field.div_mul_cancel (by grind)
  refine ⟨u*a/c,v*b/c,?_,divpos (OrderedRing.mul_pos wt.2.1 pb) pc,?_,el,er⟩
  · have := OrderedRing.mul_nonneg wt.1 (show 0 ≤ a by grind)
    apply le_cancel pc
    grind
  · apply cancel pc
    grind

variable {d : Data I K} {w : Rows I K} {s t : Stage I K} {u v l r : K}

theorem interpolate (a : Balanced d) (lo : Valid d w s) (hi : Valid d w t)
    (between : Between d w s t u v) (lc : l*w.c=u*s.c) (rc : r*w.c=v*t.c) :
    Bound d w (fun i j => l*s.F i j+r*t.F i j) := by
  intro i ii j jj
  have nx : 0 ≤ d.X i := by unfold Data.X; have := a.row i ii; grind
  obtain ⟨ny₀,f₀⟩ := lo.row i ii j jj
  obtain ⟨ny₁,f₁⟩ := hi.row i ii j jj
  obtain ⟨ycap,co⟩ := between.partners i ii j jj
  have ch := chord between.weights nx ny₀ ny₁ (between.rows i ii) ycap co
  have := OrderedRing.mul_le_mul_of_nonneg_left ch (sq (w.α i))
  have := OrderedRing.mul_le_mul_of_nonneg_left f₀ between.weights.1
  have := OrderedRing.mul_le_mul_of_nonneg_left f₁ (show 0 ≤ v by have := between.weights; grind)
  have := congrArg (fun z => z*w.D i*s.F i j) lc
  have := congrArg (fun z => z*w.D i*t.F i j) rc
  have := congrArg (fun z => z*w.D i*(2-2*w.α i)) between.scale
  grind

/-- Main retained-row exclusion. The same P controls both endpoints
and is tested against the actual row values. All tests include i=j. -/
theorem exclude (a : Balanced d) (h : Pressures d w)
    (lo : Valid d w s) (hi : Valid d w t) (between : Between d w s t u v)
    {P : I → K} (cap : ∀ i ∈ d.M, d.X i*P i ≤ d.B)
    (weak : ∀ i ∈ d.M, ∀ j ∈ d.M, sym s.F i j ≤ sym (target s.g P s.z) i j)
    (strict : ∀ i ∈ d.M, ∀ j ∈ d.M, sym t.F i j < sym (target t.g P t.z) i j) :
    d.gain < d.b := by
  apply Classical.byContradiction
  intro hn
  have bad : d.b ≤ d.gain := by grind
  obtain ⟨wt,norm⟩ := tilt a (reached a bad).1
  have driftP := drift a bad cap
  have low := stage_le wt norm lo.drift driftP weak
  have high := stage_lt wt norm hi.drift driftP strict
  obtain ⟨l,r,nl,pr,sum,lc,rc⟩ := rates between.weights h.scale.1 lo.pos hi.pos between.scale
  have := blend_lt nl pr sum low high
  have := necessary a bad h (interpolate a lo hi between lc rc)
  grind

#print axioms chord
#print axioms rates
#print axioms interpolate
#print axioms exclude
end UniformShift.Compressed

