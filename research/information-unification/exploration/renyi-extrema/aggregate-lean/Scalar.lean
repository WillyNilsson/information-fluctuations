import Std
open Lean.Grind
namespace Stability
attribute [local instance] Lean.Grind.Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- The larger correction multiplied by 10⁶. -/
noncomputable def correction (I p0 : K) : K := by
  classical
  exact if 180000*I ≤ 125000*I+20000*p0 then 125000*I+20000*p0 else 180000*I

/-- All additional exceptionals are counted by the natural number N.
D + .0056 N ≤ .000006 + max(.18 I, .125 I + .02 p0). -/
def allowance (N : Nat) (D I p0 : K) : Prop :=
  1000000*D + 5600*(N:K) ≤ 6 + correction I p0

variable {N : Nat} {D I p0 u : K}

private theorem sq (x : K) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact OrderedRing.mul_nonneg hx hx
  · have := OrderedRing.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

/-- Put u = sqrt(D/1.88) in the real application. Only an upper
bound on u² is needed. The square at u=.06 gives a rational tangent. -/
theorem scalar_tangent (mass : 500*p0 ≤ 73+500*u) (rad : 47*u*u ≤ 25*D) :
    0 ≤ D ∧ 17625*p0 ≤ 3102+78125*D := by
  have := sq u
  have := sq (50*u-3)
  grind

/-- An exact upper bound after eliminating both linear branches.
No sign condition on I or interval restriction on p0 is needed. -/
theorem scalar_bounds (slope : 13000*I ≤ 171+10000*D)
    (budget : allowance N D I p0)
    (mass : 500*p0 ≤ 73+500*u) (rad : 47*u*u ≤ 25*D) :
    N = 0 ∧ 1494250000*D ≤ 9477033 ∧ 37356250*I ≤ 673629 ∧
      11954000*p0 ≤ 2439969 := by
  obtain ⟨hd,hp⟩ := scalar_tangent mass rad
  have nn : 0 ≤ (N:K) := OrderedRing.natCast_nonneg
  have cut : (N:K) < 1 ∧ 1494250000*D ≤ 9477033 := by
    unfold allowance correction at budget
    split at budget <;> grind
  have hn : N = 0 := by
    have hc := cut.1
    cases N with
    | zero => rfl
    | succ n =>
      rw [Semiring.natCast_succ] at hc
      have hh : 0 ≤ (n:K) := OrderedRing.natCast_nonneg
      grind
  exact ⟨hn,cut.2,by grind,by grind⟩

/-- The strict decimal conclusions, including the low-mass bound. -/
theorem scalar_cut (slope : 13000*I ≤ 171+10000*D)
    (budget : allowance N D I p0)
    (mass : 500*p0 ≤ 73+500*u) (rad : 47*u*u ≤ 25*D) :
    N = 0 ∧ 1000000*D < 6343 ∧ 1000000*I < 18033 ∧ 1000000*p0 < 204114 := by
  have := scalar_bounds slope budget mass rad
  grind

/-- An alternative application avoiding even the square root witness.
Use the inequality on the positive part of p0−.146 only. -/
theorem scalar_positive_part (slope : 13000*I ≤ 171+10000*D)
    (budget : allowance N D I p0) (hd : 0 ≤ D)
    (pos : 73 < 500*p0 → 47*(500*p0-73)*(500*p0-73) ≤ 6250000*D) :
    N = 0 ∧ 10000*D < 68 ∧ 10000*I < 184 := by
  by_cases high : 73 < 500*p0
  · let r := (500*p0-73)/500
    have hr : r*500 = 500*p0-73 := Field.div_mul_cancel (by grind)
    have hsq := congrArg (fun t => 47*t*t) hr
    have := pos high
    have rad : 47*r*r ≤ 25*D := by grind
    have := scalar_cut slope budget (show 500*p0 ≤ 73+500*r by grind) rad
    grind
  · have := scalar_cut slope budget (show 500*p0 ≤ 73+500*(0:K) by grind) (by grind)
    grind

#print axioms scalar_tangent
#print axioms scalar_bounds
#print axioms scalar_cut
#print axioms scalar_positive_part
end Stability
