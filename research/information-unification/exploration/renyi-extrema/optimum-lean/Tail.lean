import Std
open Lean.Grind
namespace TernarySlope
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- Cauchy's inequality in a form common to all three tail regimes. -/
theorem absorb {t U V : K} (hu : 0 ≤ U) (hv : 0 ≤ V)
    (bound : t*t ≤ 9 * U * V) : 2*t ≤ 3*(U+V) := by
  apply Classical.byContradiction
  intro hn
  have pos := OrderedRing.mul_pos
    (show 0 < 2*t - 3*(U+V) by grind) (show 0 < 2*t + 3*(U+V) by grind)
  have sq := OrderedRing.sq_nonneg (a:=U-V)
  grind

/-- At x ≤ 0 write t = (c_*−c)y, d = F−A and ρ = −s x.
The weak constants suffice even when the tangent-gap bound pays a factor 1.2.
Here a = c_*−c. -/
theorem tail_left {a y S s d c ρ : K}
    (hS : 0 < S) (hd : 0 ≤ d)
    (hsmall : 10*s ≤ 1) (hc : c ≤ s) (hr : ρ ≤ s)
    (ha : 5*(a*a) ≤ 6*s*d) (hy : 10*S*(y*y) ≤ 31) :
    24*ρ + 20*S*(a*y) ≤ 30*S*d + 5*((1-c)*(1-c)) := by
  have haa := OrderedRing.sq_nonneg (a:=a)
  have ha1 := OrderedRing.mul_le_mul_of_nonneg_right hsmall hd
  have hs2 := OrderedRing.mul_le_mul_of_nonneg_left hy
    (show 0 ≤ S*(a*a) from OrderedRing.mul_nonneg (by grind) (by grind))
  have hs3 := OrderedRing.mul_le_mul_of_nonneg_left (show 50*(a*a) ≤ 6*d by grind)
    (show 0 ≤ S by grind)
  have sq := OrderedRing.sq_nonneg (a:=250*S*(a*y)-31)
  have sc := OrderedRing.mul_nonneg (show 0 ≤ 1-10*c by grind) (show 0 ≤ 19-10*c by grind)
  grind

/-- Positive-branch chord regime. Multiply the desired inequality by S.
Here a = c − c_*, y is the second displacement, and P = 0.8 s x. -/
theorem tail_chord {a y S c B P : K}
    (hS : 0 < S) (hc : c ≤ 1) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (ha : a*a ≤ 1) (hy : S*(y*y) ≤ 2*(1-c)) (hp : 2 ≤ 9*B*P) :
    2*S*(-a*y) ≤ 3*(S*B*(1-c)+P) := by
  have hz : 0 ≤ 1-c := by grind
  have hS' : 0 ≤ S := by grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hy
    (OrderedRing.mul_nonneg hS' (show 0 ≤ a*a by have := OrderedRing.sq_nonneg (a:=a); grind))
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left ha (OrderedRing.mul_nonneg hS' hz)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left hp (OrderedRing.mul_nonneg hS' hz)
  have hu := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hS' hB) hz
  have h := absorb (t:=S*(-a*y)) hu hP (by grind)
  grind

/-- Early positive branch 0 ≤ c ≤ 2/5, using the common bound 4/15.
The remainder coefficient is g/18 and a = c − c_*. -/
theorem tail_early {a y S c g : K}
    (hS : 0 < S) (hc : 0 ≤ c) (hcu : 5*c ≤ 2)
    (ha : a ≤ c) (hal : -1 ≤ 10*a) (hg : 3 ≤ g)
    (neg : y ≤ 0 → S*(y*y) ≤ 2*(1-c) ∧ 4 ≤ g)
    (pos : 0 < y → 10*S*(y*y) ≤ 31*(1-c)) :
    60*S*(-a*y) ≤ 24*S + 5*g*((1-c)*(1-c)) := by
  have hS' : 0 ≤ S := by grind
  have hz : 0 ≤ 1-c := by grind
  have u := OrderedRing.mul_nonneg hS' hz
  have w := OrderedRing.mul_nonneg u hz
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hg w
  have hu : 0 ≤ 24*S := by grind
  have hv := OrderedRing.mul_nonneg (show 0 ≤ 5*g by grind)
    (show 0 ≤ (1-c)*(1-c) from OrderedRing.mul_nonneg hz hz)
  have han := OrderedRing.mul_nonneg hS'
    (show 0 ≤ a*a by have := OrderedRing.sq_nonneg (a:=a); grind)
  by_cases hn : y ≤ 0
  · obtain ⟨hy,hg'⟩ := neg hn
    by_cases h : 0 ≤ a
    · have h2 := OrderedRing.mul_nonneg (show 0 ≤ 2-5*c by grind) (show 0 ≤ 2+3*c by grind)
      have h3 := OrderedRing.mul_nonneg (show 0 ≤ c-a by grind) (show 0 ≤ c+a by grind)
      have h4 := OrderedRing.mul_le_mul_of_nonneg_left (show 15*a*a ≤ 4*(1-c) by grind) u
      have h5 := OrderedRing.mul_le_mul_of_nonneg_left hy han
      have h6 := OrderedRing.mul_le_mul_of_nonneg_left hg' w
      have h7 := absorb (t:=90*S*(-a*y)) hu hv (by grind)
      grind
    · have h2 := OrderedRing.mul_nonneg hS'
        (OrderedRing.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -y by grind))
      grind
  · have hy := pos (by grind)
    by_cases h : 0 ≤ a
    · have h2 := OrderedRing.mul_nonneg hS' (OrderedRing.mul_nonneg h (show 0 ≤ y by grind))
      grind
    · have h2 := OrderedRing.mul_nonneg (show 0 ≤ 1+10*a by grind) (show 0 ≤ 1-10*a by grind)
      have h3 := OrderedRing.mul_le_mul_of_nonneg_left (show 60*a*a ≤ 1-c by grind) u
      have h4 := OrderedRing.mul_le_mul_of_nonneg_left hy han
      have h5 := absorb (t:=90*S*(-a*y)) hu hv (by grind)
      grind

/-- Scaled row inequality in the two-rare tail. Here a = c−c_*,
P = 0.8 s x, g = 18γ. The analytic estimates and chord inequalities
are explicit hypotheses. Any G dominating F and 4/15 works. -/
theorem tail_row {x y s S c a g P A F G : K}
    (hS : 0 < S) (hs : 0 ≤ s) (hsmall : 10*s ≤ 1) (hx : -1 ≤ x)
    (hc : 0 ≤ c) (hcu : c ≤ 1) (ha : a ≤ c) (hal : 10*(c-a) ≤ 1)
    (hp : 5*P = 4*s*x) (hg : 3 ≤ g)
    (neg : y ≤ 0 → S*(y*y) ≤ 2*(1-c) ∧ 4 ≤ g)
    (pos : 0 < y → 10*S*(y*y) ≤ 31*(1-c))
    (left : x ≤ 0 → c ≤ s ∧ A ≤ F ∧ 5*(a*a) ≤ 6*s*(F-A))
    (early : 0 ≤ x → 5*c ≤ 2 → A ≤ 0)
    (late : 0 ≤ x → 2 ≤ 5*c →
      ∃ B, 0 ≤ B ∧ A ≤ F-B*(1-c) ∧ 2 ≤ 9*B*P)
    (hF : F ≤ G) (hG : 4 ≤ 15*G) :
    90*S*A-90*P-60*S*(a*y)-5*g*((1-c)*(1-c)) ≤ 90*S*G := by
  have hS' : 0 ≤ S := by grind
  have h0 := OrderedRing.mul_le_mul_of_nonneg_left hF hS'
  have hz : 0 ≤ 1-c := by grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hg (OrderedRing.mul_nonneg hz hz)
  have h2 := OrderedRing.mul_nonneg hz hz
  by_cases hn : x ≤ 0
  · obtain ⟨hl,hd,he⟩ := left hn
    have hu := OrderedRing.mul_le_mul_of_nonneg_left hx hs
    have hy : 10*S*(y*y) ≤ 31 := by
      by_cases k : y ≤ 0
      · have := (neg k).1
        grind
      · have := pos (by grind)
        grind
    have h := tail_left (ρ:=-s*x) (d:=F-A) (a:=-a) hS (by grind)
      hsmall hl (by grind) (by grind) hy
    grind
  have hxp : 0 ≤ x := by grind
  have hp0 : 0 ≤ P := by have := OrderedRing.mul_nonneg hs hxp; grind
  by_cases k : 5*c ≤ 2
  · have h := tail_early hS hc k ha (by grind) hg neg pos
    have h3 := OrderedRing.mul_le_mul_of_nonneg_left hG hS'
    have h4 := OrderedRing.mul_le_mul_of_nonneg_left (early hxp k) hS'
    grind
  obtain ⟨B,hB,hA,hpB⟩ := late hxp (by grind)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left hA hS'
  by_cases hny : y ≤ 0
  · have ha' := OrderedRing.mul_nonneg (show 0 ≤ 1-a by grind) (show 0 ≤ 1+a by grind)
    have h := tail_chord (a:=a) hS hcu hB hp0 (by grind) (neg hny).1 hpB
    grind
  · have h4 := OrderedRing.mul_nonneg hS' (OrderedRing.mul_nonneg hB hz)
    have h5 := OrderedRing.mul_nonneg hS'
      (OrderedRing.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ y by grind))
    grind

#print axioms tail_row
#print axioms tail_early
#print axioms absorb
#print axioms tail_left
#print axioms tail_chord
end TernarySlope
