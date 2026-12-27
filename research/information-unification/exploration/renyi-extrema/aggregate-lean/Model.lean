import Finite
open Lean.Grind PairwiseCount SlackCount
namespace Endpoint
attribute [local instance] Lean.Grind.Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}

/-- M and J are the retained and additional high rows. Row zero and the
least-price high a are described separately. Variables x, xa are s−2.
The array raw i j represents W₂(λᵢ)−b D_{sⱼ}(λᵢ). -/
structure Model (R K : Type) where
  M : List R
  J : List R
  p : R → K
  x : R → K
  T : R → K
  g : R → K
  ell : R → K
  r : R → K
  small : R → K
  center : R → K
  raw : R → R → K
  F : R → R → K
  Δ : R → K
  P : R → K
  b : K
  c : K
  v : K
  q : K
  p0 : K
  pa : K
  xa : K
  h0 : K
  T0 : K
  δ : K
  e : K
  α : K

namespace Model
variable (d : Model R K)

def γ (i : R) := d.p i*d.x i
def z (i : R) := d.γ i/d.c
def rate (i : R) := d.x i/(d.c*d.Δ i)
def inv (i : R) := 1/d.x i
def y (i : R) := d.b*d.inv i-1
def π := tilt d.p d.x d.v
def N := d.J.length
def I := E d.M d.p d.inv
def G := E d.M d.π d.g
def D := d.v*E d.M d.π d.ell
def S := total d.M (fun i => d.c*(1-d.z i)*(1-d.z i))
def extra := d.α*d.v*E d.M d.π d.small*E d.M d.π d.center
def D' := d.S+d.D+d.extra+d.e
noncomputable def neg : K := by
  classical
  exact if d.δ < 0 then -d.δ else 0
end Model

/-- Finite hypotheses. The analytic input for F is pointwise. Both
cases use the price bounds before weighting over M. -/
structure Premises (d : Model R K) : Prop where
  law : Law d.M d.p d.x d.q d.v
  card : d.M.length+d.N = 423
  base : 6794 < 100*d.b ∧ 100*d.b < 6795
  scale : 423*d.c = d.b
  vrange : 57 < d.v ∧ d.v < 83
  value : d.v = d.b+d.e-d.δ
  excess : 0 ≤ d.e
  low : 0 ≤ d.p0 ∧ 100*d.p0 ≤ 32
  least : 0 ≤ d.pa ∧ d.xa ≤ 10 ∧ 0 ≤ d.h0
  wtJ : ∀ i ∈ d.J, 0 < d.p i
  xJ : ∀ i ∈ d.J, d.x i ≤ 7
  excluded : d.q = d.p0+d.pa+E d.J d.p (fun _ => 1)
  delta : d.δ = d.pa*d.xa+E d.J d.p d.x-d.p0*d.h0
  contact : d.pa*d.xa = E d.M d.p d.T+E d.J d.p d.T+d.p0*d.T0
  least_bound :
    ((∀ i ∈ d.M, 8*d.x i*d.T i ≤ 1) ∧ 50*(d.T0-d.h0) ≤ 1) ∨
    ((∀ i ∈ d.M, 50*d.x i*d.T i ≤ 9) ∧ d.T0 ≤ d.h0)
  charge : ∀ i ∈ d.J, 10000*d.p i*(d.x i+d.T i-d.G*(d.b-d.x i)) ≤ 10000*d.c-56
  retained : ∀ i ∈ d.M, 7 ≤ d.x i
  gap : ∀ i ∈ d.M, 0 < d.Δ i
  single : ∀ i ∈ d.M, d.P i = d.p i*d.Δ i
  gpos : ∀ i ∈ d.M, 0 ≤ d.g i
  ellpos : ∀ i ∈ d.M, 0 ≤ d.ell i
  reciprocal : ∀ i ∈ d.M, 5200*d.inv i*d.inv i ≤ 4000*d.ell i+1
  part : ∀ i ∈ d.M, 0 ≤ d.r i ∧ 171 ≤ 200*(d.r i+d.b*d.inv i)
  quadratic : ∀ i ∈ d.M, 7*d.r i*d.r i ≤ 250*d.ell i
  indicators : ∀ i ∈ d.M, 0 ≤ d.small i ∧ 0 ≤ d.center i
  penalty : 25*d.α = 3
  pairs : ∀ i ∈ d.M, ∀ j ∈ d.M, d.F i j + d.F j i ≤
    2+d.g i*d.y j+d.g j*d.y i-d.ell i-d.ell j-
    d.α*(d.small i*d.center j+d.small j*d.center i)

/-- The two price-error estimates are derived separately in Price. -/
structure Inputs (d : Model R K) : Prop extends Premises d where
  short : ∀ i ∈ d.M, d.x i < 48 →
    100*(d.P i-E d.M d.π (d.raw i)) ≤ 21 ∧
    ∀ j ∈ d.M, d.rate i*(100*d.raw i j+24) ≤ 100*d.F i j
  long : ∀ i ∈ d.M, 48 ≤ d.x i →
    100000000*(d.P i-E d.M d.π (d.raw i)-d.neg) ≤ 545 ∧
    10000*d.rate i ≤ 94 ∧
    ∀ j ∈ d.M, d.rate i*d.raw i j ≤ d.F i j

variable {d : Model R K}

theorem scale_pos (a : Inputs d) : 0 < d.c := by
  have := a.scale
  have := a.base
  grind

theorem prob (a : Inputs d) :
    (∀ i ∈ d.M, 0 < d.π i) ∧ E d.M d.π (fun _ => 1) = 1 :=
  probability a.law

theorem neg_pos (d : Model R K) : 0 ≤ d.neg := by
  unfold Model.neg
  split <;> grind

/-- The diagonal multiplier in the averaged square identity. -/
theorem diagonal (a : Inputs d) {i : R} (hi : i ∈ d.M) :
    0 < d.rate i ∧ d.rate i*d.P i = d.z i ∧ d.γ i = d.z i*d.c := by
  have pc := scale_pos a
  have pd := a.gap i hi
  have px := a.law.high i hi
  have h := OrderedRing.mul_pos pc pd
  have hr : d.rate i*(d.c*d.Δ i) = d.x i := Field.div_mul_cancel (by grind)
  have hz : d.z i*d.c = d.γ i := Field.div_mul_cancel (by grind)
  refine ⟨divpos px h,?_,hz.symm⟩
  apply PairwiseCount.cancel pc
  rw [a.single i hi,hz]
  unfold Model.γ
  have := congrArg (fun t => d.p i*t) hr
  grind

/-- Expand the square for each retained row, then use |M|+N=423. -/
theorem square_sum (a : Inputs d) :
    d.b-(d.N:K)*d.c = 2*d.v-d.v*E d.M d.π d.z + d.S := by
  have pc := scale_pos a
  have pv := mean_pos a.law
  have aux (rs : List R) (sub : ∀ i ∈ rs, i ∈ d.M) :
      (rs.length:K)*d.c = 2*E rs d.p d.x - d.v*E rs d.π d.z +
        total rs (fun i => d.c*(1-d.z i)*(1-d.z i)) := by
    induction rs with
    | nil =>
      simp only [E,total,List.length_nil,List.map_nil,List.sum_nil,Semiring.natCast_zero]
      grind
    | cons i rs ih =>
      have hi := sub i (by simp)
      have hz := (diagonal a hi).2.2
      unfold Model.γ at hz
      have hw : d.π i*d.v = d.p i*d.x i := Field.div_mul_cancel (by grind)
      have hh := congrArg (fun t => t*d.z i) (hw.trans hz)
      have h := ih (fun j hj => sub j (by simp [hj]))
      simp only [E,total,List.map_cons,List.sum_cons,List.length_cons,Semiring.natCast_succ] at h ⊢
      grind
  have h := aux d.M (fun _ hi => hi)
  rw [a.law.mean] at h
  have count : (d.M.length:K)+(d.N:K) = 423 := by
    rw [← Semiring.natCast_add,a.card,← Semiring.ofNat_eq_natCast]
  have hc := congrArg (fun t => t*d.c) count
  have := a.scale
  unfold Model.S
  grind

#print axioms diagonal
#print axioms square_sum
end Endpoint
