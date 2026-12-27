import Rigidity
open Lean.Grind

namespace Rigidity

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

noncomputable def mag (x : K) : K := by
  classical
  exact if x < 0 then -x else x

/-- The sum norm; it lies between the paper's maximum norm and
three times that norm. Only H, price, m are included. -/
noncomputable def dist (x y : Point K) : K :=
  mag (x.H-y.H) + mag (x.price-y.price) + mag (x.m-y.m)

def Within (z d : K) : Prop := -d ≤ z ∧ z ≤ d

private theorem abs_le {v r : K} (h : Within v r) : mag v ≤ r := by
  unfold Within at h
  unfold mag
  split <;> grind

private theorem nonneg (v : K) : 0 ≤ mag v := by
  unfold mag
  split <;> grind

private theorem vanish {v : K} (h : mag v ≤ 0) : v = 0 := by
  unfold mag at h
  split at h <;> grind

/-- Explicit secant estimates. The scalar d bounds the seven
small changes. For the application d can be C·dist/(log k)^2.
There is no assumed bound on Δm, Δprice, ΔH or Δeps here. -/
structure Estimates (x y : Point K) (d : K) : Prop where
  zpos : 0 ≤ x.Z
  dsize : 64*d ≤ dist x y
  zsize : 64*x.Z*d ≤ dist x y
  mlog : Within (8*y.m*(x.Z-y.Z)) (dist x y)
  log : Within (x.Z-y.Z) d
  low : Within (x.u-y.u) d
  col : Within (x.A-y.A) d
  correction : Within (b x-b y) d
  row : Within ((x.Z-1+b x)*(x.T-y.T)) d
  weightedLog : Within (y.T*(x.Z-y.Z)) d
  weightedCorrection : Within (y.T*(b x-b y)) d

/-- The small changes in the reduced contact equations give explicit
bounds on the multiplier and the correction. -/
theorem changes (x y : Point K) (d : K) (hx : Contact x) (hy : Contact y)
    (e : Estimates x y d) :
    Within (eps x-eps y) (6*d) ∧ Within (x.m-y.m) (8*d) := by
  obtain ⟨_,mx,ex⟩ := normal_form x hx
  obtain ⟨_,my,ey⟩ := normal_form y hy
  have hb := e.correction
  have ht := e.row
  have hz := e.weightedLog
  have hw := e.weightedCorrection
  have hu := e.low
  have hZ := e.log
  have hA := e.col
  have h : Within ((eps x+x.u)-(eps y+y.u)) (5*d) := by
    unfold Within at hb ht hz hw ⊢
    grind
  unfold Within at h hu hZ hA ⊢
  grind

/-- A quantitative contraction in the sum norm. Integer coefficients
avoid hidden conventions for field division. -/
theorem shrink (x y : Point K) (d : K) (hx : Contact x) (hy : Contact y)
    (e : Estimates x y d) :
    16*dist x y ≤ 15*dist x y := by
  obtain ⟨he,hm⟩ := changes x y d hx hy e
  have hN := e.dsize
  have hZN := e.zsize
  have hz := e.log
  have hem := e.mlog
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hm.1 e.zpos
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hm.2 e.zpos
  have hH : Within (x.H-y.H) (8*x.Z*d+6*d+dist x y*(1/8)) := by
    have Hx : x.H = x.m*x.Z+2-eps x := by unfold eps; grind
    have Hy : y.H = y.m*y.Z+2-eps y := by unfold eps; grind
    have q : (1:K)/8*8 = 1 := Field.div_mul_cancel (by grind)
    have hq := congrArg (fun t => t*dist x y) q
    unfold Within at he hem ⊢
    grind
  have hp : Within (x.price-y.price) (8*x.Z*d+14*d+dist x y*(1/8)) := by
    have px := (normal_form x hx).1
    have py := (normal_form y hy).1
    unfold Within at hz he hH ⊢
    grind
  have mh := abs_le hH
  have mp := abs_le hp
  have mm := abs_le hm
  have q : (1:K)/8*8 = 1 := Field.div_mul_cancel (by grind)
  have hq := congrArg (fun t => t*dist x y) q
  have en : dist x y = mag (x.H-y.H)+mag (x.price-y.price)+mag (x.m-y.m) := rfl
  grind

/-- Two contact triples satisfying the finite estimates coincide. -/
theorem contract (x y : Point K) (d : K) (hx : Contact x) (hy : Contact y)
    (e : Estimates x y d) :
    x.H = y.H ∧ x.price = y.price ∧ x.m = y.m := by
  have h := shrink x y d hx hy e
  unfold dist at h
  have nh := nonneg (x.H-y.H)
  have np := nonneg (x.price-y.price)
  have nm := nonneg (x.m-y.m)
  have eh := vanish (v := x.H-y.H) (by grind)
  have ep := vanish (v := x.price-y.price) (by grind)
  have em := vanish (v := x.m-y.m) (by grind)
  grind

#print axioms changes
#print axioms shrink
#print axioms contract
end Rigidity
