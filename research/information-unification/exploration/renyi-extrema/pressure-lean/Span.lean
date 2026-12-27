import Signs
open Lean.Grind
namespace Pressure
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- Difference coefficients from the three segment integrations.
A,Z,B,f are bounds on α,ω,b,g respectively. D is the price coefficient.
The variable z is a deficit, so its sign is reversed relative to Δu. -/
structure Secant (c d : Column K) (A Z B f D : K) where
  α : K
  ω : K
  a : K
  b : K
  g : K
  dh : c.h-d.h = α*((c.l-d.l)+ω*(c.s-d.s))
  dz : c.z-d.z = a*(c.l-d.l)-b*(c.s-d.s)
  df : c.F-d.F = g*(c.l-d.l)
  hlo : 1 ≤ α*ω
  hhi : α*ω ≤ A*Z
  upper : α ≤ A
  an : 0 ≤ a
  bn : 0 ≤ b
  bcap : b ≤ B
  gn : 0 ≤ g
  gcap : g ≤ f
  denom : 0 < 1-A-f
  formula : (1-A-f)*D = A*Z-1+B

variable {c d : Column K} {A Z B f D q M j : K} {τ : K → K}

/-- The exact identity before taking the secant bounds. -/
theorem difference (e : Secant c d A Z B f D) :
    (1-e.α+e.a-e.g)*(c.l-d.l) = (e.α*e.ω-1+e.b)*(c.s-d.s) := by
  have hh := e.dh
  have hz := e.dz
  have hf := e.df
  unfold Column.F Column.A at hf
  grind

/-- On ordering the multipliers, both price and F are ordered too. -/
theorem price_span (e : Secant c d A Z B f D) (ord : d.s ≤ c.s) :
    0 ≤ c.l-d.l ∧ c.l-d.l ≤ D*(c.s-d.s) ∧ c.F-d.F ≤ f*D*(c.s-d.s) := by
  have de := e.denom
  have ds : 0 ≤ c.s-d.s := by grind
  have eq := difference e
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ e.α*e.ω-1+e.b by
    have := e.hlo; have := e.bn; grind) ds
  have den : 1-A-f ≤ 1-e.α+e.a-e.g := by
    have := e.upper; have := e.an; have := e.gcap; grind
  have dl : 0 ≤ c.l-d.l := by
    apply cancel (show 0 < 1-e.α+e.a-e.g by grind)
    grind
  have upper : c.l-d.l ≤ D*(c.s-d.s) := by
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left den dl
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_left
      (show e.α*e.ω-1+e.b ≤ A*Z-1+B by have := e.hhi; have := e.bcap; grind) ds
    have h₄ := congrArg (fun x => x*(c.s-d.s)) e.formula
    apply cancel de
    grind
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left e.gcap dl
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left upper
    (show 0 ≤ f by have := e.gn; have := e.gcap; grind)
  have := e.df
  exact ⟨dl,upper,by grind⟩

theorem same (e : Secant c d A Z B f D) (eq : c.s = d.s) :
    c.l = d.l ∧ c.h = d.h ∧ c.z = d.z := by
  have := price_span e (by grind)
  have hl : c.l = d.l := by grind
  have h₁ := e.dh
  have h₂ := e.dz
  rw [hl,eq] at h₁ h₂
  grind

private theorem top_term (x : Contact τ c) (sign : 0 ≤ c.J)
    (base : q ≤ c.q) (cap : c.L ≤ M) :
    q*(c.s-c.F) ≤ M*c.J := by
  have eq := (equations x).2.1
  have h₁ := OrderedRing.mul_nonneg sign (show 0 ≤ c.L by have := x.lengthpos; grind)
  have nn : 0 ≤ c.s-c.F := by apply cancel x.slope; grind
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left base nn
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left cap sign
  grind

private theorem bottom_term (x : Contact τ c) (sign : c.J ≤ 0)
    (base : q ≤ c.q) (cap : c.L ≤ M) :
    M*c.J ≤ q*(c.s-c.F) := by
  have eq := (equations x).2.1
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ -c.J by grind)
    (show 0 ≤ c.L by have := x.lengthpos; grind)
  have nn : 0 ≤ c.F-c.s := by apply cancel x.slope; grind
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left base nn
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left cap (show 0 ≤ -c.J by grind)
  grind

/-- Full finite-law saturated contraction from the two extremal contacts.
The numerical certificate is supplied as a strict comparison after clearing q. -/
theorem saturated {I : Type} {rows : List I} {p r y w Y V : I → K}
    (t : Shape τ) (x : Contact τ c) (u : Contact τ d)
    (high : Price τ c rows p r y w) (low : Price τ d rows p r Y V)
    (top : ∀ i ∈ rows, r i ≤ c.s) (bot : ∀ i ∈ rows, d.s ≤ r i)
    (e : Secant c d A Z B f D)
    (qp : 0 < q) (qc : q ≤ c.q) (qd : q ≤ d.q)
    (mc : c.L ≤ M) (md : d.L ≤ M)
    (slope : c.J-d.J ≤ j*(c.s-d.s))
    (factor : q*f*D+M*j < q) :
    c.s = d.s ∧ c.l = d.l ∧ c.h = d.h ∧ c.z = d.z ∧ ∀ i ∈ rows, r i = c.s := by
  have ord : d.s ≤ c.s := by
    have := high.ne
    cases rows with
    | nil => contradiction
    | cons i rows =>
      have := top i (by simp)
      have := bot i (by simp)
      grind
  have eq : c.s = d.s := by
    apply Classical.byContradiction
    intro hn
    have h₁ := top_term x (maximum t x high top).2 qc mc
    have h₂ := bottom_term u (minimum t u low bot).2 qd md
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_left slope
      (show 0 ≤ M by have := x.lengthpos; grind)
    have h₄ := OrderedRing.mul_le_mul_of_nonneg_left (price_span e ord).2.2
      (show 0 ≤ q by grind)
    have h₅ := OrderedRing.mul_pos (show 0 < c.s-d.s by grind)
      (show 0 < q-(q*f*D+M*j) by grind)
    grind
  obtain ⟨hl,hh,hz⟩ := same e eq
  refine ⟨eq,hl,hh,hz,?_⟩
  intro i hi
  have := top i hi
  have := bot i hi
  grind

#print axioms difference
#print axioms price_span
#print axioms same
#print axioms saturated

private theorem split (x : Contact τ c) {R : K} (defn : c.J = R*c.q) :
    c.s = c.F+R*c.L := by
  have eq := (equations x).2.1
  rw [defn] at eq
  have h₁ : c.s ≤ c.F+R*c.L := by apply cancel x.slope; grind
  have h₂ : c.F+R*c.L ≤ c.s := by apply cancel x.slope; grind
  grind

/-- Relaxed contraction. The variation of R_* and that of L enter
separately. No sign hypothesis on either difference is required. -/
theorem relaxed {r t T N : K}
    (x : Contact τ c) (u : Contact τ d) (ord : d.s ≤ c.s)
    (e : Secant c d A Z B f D)
    (rh : c.J = r*c.q) (rl : d.J = t*d.q)
    (lo : 0 ≤ t) (cap : t ≤ T) (len : c.L ≤ M)
    (jn : 0 ≤ j) (nn : 0 ≤ N)
    (slope : r-t ≤ j*(c.s-d.s))
    (length : c.L-d.L ≤ N*(c.s-d.s))
    (factor : f*D+M*j+T*N < 1) :
    c.s = d.s ∧ c.l = d.l ∧ c.h = d.h ∧ c.z = d.z := by
  have eq : c.s = d.s := by
    apply Classical.byContradiction
    intro hn
    have ds : 0 < c.s-d.s := by grind
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left slope
      (show 0 ≤ c.L by have := x.lengthpos; grind)
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left length lo
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_left len
      (OrderedRing.mul_nonneg jn (show 0 ≤ c.s-d.s by grind))
    have h₄ := OrderedRing.mul_le_mul_of_nonneg_left cap
      (OrderedRing.mul_nonneg nn (show 0 ≤ c.s-d.s by grind))
    have h₅ := OrderedRing.mul_pos ds
      (show 0 < 1-(f*D+M*j+T*N) by grind)
    have h₆ := (price_span e ord).2.2
    have e₁ := split x rh
    have e₂ := split u rl
    grind
  exact ⟨eq,same e eq⟩

/-- Last step after the columns agree. The two high rows have the same
common low costs in every column except the two interchanged positions. -/
theorem scales {a b high low rest : K} (gap : low < high)
    (cost₁ : a*high+b*low+rest = 1)
    (cost₂ : a*low+b*high+rest = 1) : a = b := by
  have h : 0 < high-low := by grind
  have h₁ : a ≤ b := by apply cancel h; grind
  have h₂ : b ≤ a := by apply cancel h; grind
  grind

#print axioms relaxed
#print axioms scales
end Pressure
