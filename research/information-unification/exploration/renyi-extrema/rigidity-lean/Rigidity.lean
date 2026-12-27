import Std
open Lean.Grind

/-!
Finite algebra in the contraction step of exact-large.tex.
All variables lie in an arbitrary linearly ordered field. Logarithms,
low roots and price corrections enter only by their values.
-/
namespace Rigidity

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

/-- At a column, Z stands for log H, and u for the auxiliary low
root U(price,m). A is Λ(price) and T is Θ(m). -/
structure Point (K : Type) where
  H : K
  price : K
  m : K
  Z : K
  u : K
  A : K
  T : K

def b (x : Point K) : K := 2*x.u/(2+x.m)
def eps (x : Point K) : K := x.m*x.Z-x.H+2

/-- Component stationarity and the column and row contact quotients. -/
structure Contact (x : Point K) : Prop where
  pos : 0 < x.m
  high : 2*(x.H-1)-(2+x.m)*x.Z = x.price
  col : x.price-x.A = x.H+x.u-2-x.m
  row : (x.m-x.T)*(x.Z-1+b x) = x.H+x.u-2-x.m

private theorem cancel {x a b : K} (hx : 0 < x) (h : a*x = b*x) : a = b := by
  have hh := congrArg (fun y => y*x⁻¹) h
  have inv := Field.mul_inv_cancel (show x ≠ 0 by grind)
  simp only [Semiring.mul_assoc,inv,Semiring.mul_one] at hh
  exact hh

/-- The quotient of the two entropy costs uses only the difference
of the two stationary root equations. z stands for log u. -/
theorem cost_difference (x : Point K) (z : K) (pos : 0 < x.m)
    (hi : 2*(x.H-1)-(2+x.m)*x.Z = x.price)
    (lo : 2*(x.u-1)-(2+x.m)*z = x.price) :
    (x.H*x.Z-x.H+1)-(x.u*z-x.u+1) = (x.H-x.u)*(x.Z-1+b x) := by
  have h : b x*(2+x.m) = 2*x.u := Field.div_mul_cancel (by grind)
  have he : (x.Z-z)*(2+x.m) = 2*(x.H-x.u) := by grind
  have h₁ := congrArg (fun y => y*x.u) he
  have h₂ := congrArg (fun y => y*(x.H-x.u)) h
  apply cancel (show 0 < 2+x.m by grind)
  grind

/-- Recover Contact from the paired P,P',Q,Q' identities at a
singleton high of mass p and scale a. No differentiation is assumed. -/
theorem paired (x : Point K) (z p a P dP Q dQ : K) (pos : 0 < x.m)
    (hp : 0 < p) (ha : 0 < a) (sep : x.u < x.H)
    (hi : 2*(x.H-1)-(2+x.m)*x.Z = x.price)
    (lo : 2*(x.u-1)-(2+x.m)*z = x.price)
    (idP : P = p*(x.H-x.u)*(x.H+x.u-2-x.m))
    (iddP : dP = p*(x.H-x.u))
    (idQ : Q = a*(x.H-x.u)*(x.H+x.u-2-x.m))
    (iddQ : dQ = a*((x.H*x.Z-x.H+1)-(x.u*z-x.u+1)))
    (dQpos : 0 < dQ)
    (adjP : x.A = x.price-P/dP) (adjQ : x.T = x.m-Q/dQ) :
    Contact x := by
  have gap : 0 < x.H-x.u := by grind
  have pp := OrderedRing.mul_pos hp gap
  have pa := OrderedRing.mul_pos ha gap
  have hP : P/dP*dP = P := Field.div_mul_cancel (by grind)
  have hQ : Q/dQ*dQ = Q := Field.div_mul_cancel (by grind)
  rw [cost_difference x z pos hi lo] at iddQ
  refine ⟨pos,hi,?_,?_⟩
  · apply cancel pp
    rw [adjP]
    rw [iddP,idP] at hP
    rw [iddP,idP]
    grind
  · apply cancel pa
    have e : (x.m-x.T)*dQ = Q := by grind
    rw [iddQ,idQ] at e
    grind

/-- Rearrangement of both stationarity identities. -/
theorem normal_form (x : Point K) (hx : Contact x) :
    x.price = x.H-2*x.Z-eps x ∧
    x.m = 2*x.Z-2+eps x+x.u+x.A ∧
    eps x = 2*b x-x.u+x.T*(x.Z-1+b x) := by
  obtain ⟨pos,hi,col,row⟩ := hx
  have h : b x*(2+x.m) = 2*x.u := Field.div_mul_cancel (by grind)
  unfold eps
  grind

#print axioms cost_difference
#print axioms paired
#print axioms normal_form
end Rigidity
