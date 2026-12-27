import Slope
open Lean.Grind
namespace TernarySlope
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- At scale s the rare ratio is 1+x. Cost x is φ(1+x).
The second coordinate z is the unscaled quadratic coordinate. -/
def oneRare (cost : K → K) (s : K) (rows : List (Row K)) : Prop :=
  balanced rows ∧ ∀ r ∈ rows, -1 ≤ r.w ∧ s * cost r.w + r.z*r.z = 1

def score (s x z : K) := s*(x*x) + 2*(z*z)
def gap (cost : K → K) (x : K) := x*x - 2*cost x

theorem upper_one_rare {cost : K → K} {s m b : K} {rows : List (Row K)}
    (hs : 0 < s) (h : oneRare cost s rows)
    (support : ∀ x, -1 ≤ x → s*cost x ≤ 1 → gap cost x ≤ m*x + b) :
    E rows (score s) ≤ 2 + s*b := by
  refine mean_price (A:=s*m) (B:=0) h.1 ?_
  intro r hr
  obtain ⟨hl,hu⟩ := h.2 r hr
  have hz : 0 ≤ r.z * r.z := by
    have := OrderedRing.sq_nonneg (a:=r.z)
    grind
  have hline := support r.w hl (by grind)
  have he := OrderedRing.mul_le_mul_of_nonneg_left hline (show 0 ≤ s by grind)
  unfold score
  unfold gap at he
  grind

private theorem positive_ratio {x y : K} (hx : 0 < x) (hy : 0 < y) : 0 < x/y := by
  have h : x/y*y=x := Field.div_mul_cancel (by grind)
  apply Classical.byContradiction
  intro hn
  have z := OrderedRing.mul_nonneg (show 0 ≤ -(x/y) by grind) (show 0 ≤ y by grind)
  grind

theorem weights {X Y : K} (hx : 0 < X) (hy : Y < 0) :
    ∃ p q : K, 0 < p ∧ 0 < q ∧ p + q + q = 1 ∧ p*X + q*Y + q*Y = 0 := by
  let p := -Y / (X-Y)
  let r := X / (X-Y)
  let q := r / 2
  have hd : 0 < X-Y := by grind
  have hp : 0 < p := positive_ratio (by grind) hd
  have hr : 0 < r := positive_ratio hx hd
  have hq : 0 < q := positive_ratio hr (by grind)
  have pq : p+r=1 := by
    unfold p r
    rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
    have z := Field.mul_inv_cancel (show X-Y ≠ 0 by grind)
    grind
  have two : q * 2 = r := Field.div_mul_cancel (by grind)
  have line : p * (X-Y) = -Y := Field.div_mul_cancel (by grind)
  refine ⟨p,q,hp,hq,by grind,?_⟩
  have eql : p+q+q = 1 := by grind
  have y := congrArg (fun t => t * Y) eql
  grind

theorem supported_score {cost : K → K} {s x z m b : K}
    (unit : s*cost x + z*z = 1) (contact : gap cost x = m*x + b) :
    score s x z = 2 + s*b + (s*m)*x := by
  have h := congrArg (fun t => s*t) contact
  unfold score
  unfold gap at h
  grind

/-- Two contact ratios and a symmetric quadratic pair give an optimal profile
among all finite profiles at this scale. The scalar tangent and the root
defining Z are hypotheses. No square-root implementation is required. -/
theorem one_rare_optimum {cost : K → K} {s m b X Y Z : K}
    (hs : 0 < s) (hx : 0 < X) (hy : Y < 0) (hymin : -1 ≤ Y)
    (top : s * cost X = 1) (low : s * cost Y + Z*Z = 1)
    (tx : gap cost X = m*X + b) (ty : gap cost Y = m*Y + b)
    (support : ∀ x, -1 ≤ x → s*cost x ≤ 1 → gap cost x ≤ m*x + b) :
    (∃ rows : List (Row K), rows.length = 3 ∧ oneRare cost s rows ∧
        E rows (score s) = 2 + s*b) ∧
      (∀ rows : List (Row K), oneRare cost s rows → E rows (score s) ≤ 2 + s*b) := by
  refine ⟨?_,fun _ h => upper_one_rare hs h support⟩
  obtain ⟨p,q,hp,hq,wt,mean⟩ := weights hx hy
  let rows : List (Row K) := [⟨p,X,0⟩,⟨q,Y,Z⟩,⟨q,Y,-Z⟩]
  have low' : s * cost Y + (-Z)*(-Z) = 1 := by grind
  have top' : s * cost X + 0*0 = 1 := by grind
  refine ⟨rows,rfl,?_,?_⟩
  · unfold oneRare balanced
    simp [rows,E]
    grind
  · have sx := supported_score top' tx
    have sy := supported_score low ty
    have sy' := supported_score low' ty
    have wt' := congrArg (fun t => t * (2+s*b)) wt
    have mean' := congrArg (fun t => t * (s*m)) mean
    simp only [E,rows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sx,sy,sy']
    grind

#print axioms upper_one_rare
#print axioms one_rare_optimum
end TernarySlope
