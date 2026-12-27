import Slope
open Lean.Grind
namespace TernarySlope
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- At w=x/W this is the integer polynomial x*(P*x-a*W)
in check.py, with P=10^7 and W=2^20. -/
def raw (a w : K) :=
  (1048576*w)*(10000000*(1048576*w)-a*1048576)

def cap (K : Type) [Field K] : K :=
  25533364136722475648 / 10995116277760000000

private theorem normalize (a b w z : K)
    (bound : raw a w + raw b z ≤ 25533364136722475648) :
    (w*w-a/10000000*w) + (z*z-b/10000000*z) ≤ cap K := by
  have ha : a / 10000000 * 10000000 = a := Field.div_mul_cancel (by grind)
  have hb : b / 10000000 * 10000000 = b := Field.div_mul_cancel (by grind)
  have hw := congrArg (fun t => t*w) ha
  have hz := congrArg (fun t => t*z) hb
  have hc : cap K * 10995116277760000000 = 25533364136722475648 :=
    Field.div_mul_cancel (by grind)
  unfold raw at bound
  grind

/-- Each row lies in one actual bin rectangle. The four polynomial bounds
and geometric coverage are the external certificate hypotheses. -/
def covered (a b w z : K) : Prop :=
  ∃ l r d u, l ≤ w ∧ w ≤ r ∧ d ≤ z ∧ z ≤ u ∧
   raw a l + raw b d ≤ 25533364136722475648 ∧
   raw a l + raw b u ≤ 25533364136722475648 ∧
   raw a r + raw b d ≤ 25533364136722475648 ∧
   raw a r + raw b u ≤ 25533364136722475648

/-- Certificate conclusion, with the actual reported integer numerator
and both scaling denominators. -/
theorem replay_bound {rows : List (Row K)} {a b : K}
    (h : balanced rows) (cover : ∀ r ∈ rows, covered a b r.w r.z) :
    E rows (fun w z => w*w+z*z) < 23223 / 10000 := by
  have ht : E rows (fun w z => w*w+z*z) ≤ cap K := by
    refine compact_bound (A := a/10000000) (B := b/10000000) h ?_
    intro r hr
    obtain ⟨l,u,d,v,h₁,h₂,h₃,h₄,c₁,c₂,c₃,c₄⟩ := cover r hr
    exact ⟨l,u,d,v,h₁,h₂,h₃,h₄,normalize _ _ _ _ c₁,normalize _ _ _ _ c₂,
      normalize _ _ _ _ c₃,normalize _ _ _ _ c₄⟩
  have hc : cap K * 10995116277760000000 = 25533364136722475648 :=
    Field.div_mul_cancel (by grind)
  have hd : (23223 : K) / 10000 * 10000 = 23223 := Field.div_mul_cancel (by grind)
  grind

#print axioms replay_bound
end TernarySlope
