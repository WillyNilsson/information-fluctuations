import Normalize
open Lean.Grind PairwiseCount SlackCount
namespace Endpoint
attribute [local instance] Lean.Grind.Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}

variable {d : Model R K}


/-- For one retained price, W = W₂ and f(j) = D_{sⱼ}. -/
structure Price (R K : Type) where
  W : K
  f : R → K
  f0 : K
  fa : K

def Price.avg (t : Price R K) (d : Model R K) := E d.M d.π t.f
def Price.omitted (t : Price R K) (d : Model R K) :=
  E d.J d.p (fun j => d.x j*(t.avg d-t.f j))

/-- The only information used about the excluded masses in Section 4. -/
structure Caps (d : Model R K) : Prop where
  Jpos : ∀ j ∈ d.J, 0 ≤ d.x j
  low : 100*d.p0*d.h0 ≤ 21
  least : 0 ≤ d.pa*d.xa ∧ d.pa*d.xa ≤ 1

/-- Per-price hypotheses preceding the finite comparison. -/
structure AtPrice (d : Model R K) (i : R) (t : Price R K) : Prop where
  full : d.P i = E d.M d.p (fun j => t.W-d.x j*t.f j) +
    E d.J d.p (fun j => t.W-d.x j*t.f j) +
    d.pa*(t.W-d.xa*t.fa) + d.p0*(t.W+d.h0*t.f0)
  raw : ∀ j ∈ d.M, d.raw i j = t.W-d.b*t.f j
  bounded : ∀ j ∈ d.M, 0 ≤ t.f j ∧ t.f j ≤ 1
  low : t.f0 ≤ 1
  Jdom : ∀ j ∈ d.J, ∀ k ∈ d.M, t.f k ≤ t.f j
  adom : (∀ k ∈ d.M, t.f k ≤ t.fa) ∨
    (10*d.pa*d.xa ≤ 7 ∧ ∀ k ∈ d.M, 7*t.f k ≤ 10*t.fa)
  tail : 48 ≤ d.x i → 2000000*(1-t.fa) ≤ 9 ∧
    ∀ j ∈ d.J, 2000000*(1-t.f j) ≤ 9

variable {i : R} {t : Price R K}

private theorem diff (rs : List R) (p x f : R → K) (w : K) :
    E rs p (fun j => w-x j*f j) =
      w*E rs p (fun _ => 1)-E rs p (fun j => x j*f j) := by
  have h := SlackCount.linear rs p (fun _ => 1) (fun j => x j*f j) w (-1)
  simp only [Semiring.mul_one] at h
  have h₀ : (fun j => w-x j*f j) = (fun j => w+(-1)*(x j*f j)) := by
    funext j; grind
  rw [h₀,h]
  grind

/-- Exact error identity for the retained and full laws. -/
theorem price_identity (a : Premises d) (h : AtPrice d i t) :
    d.P i-E d.M d.π (d.raw i) =
      -d.e*t.avg d+d.p0*d.h0*(t.f0-t.avg d)+t.omitted d+d.pa*d.xa*(t.avg d-t.fa) := by
  have law := a.law
  have mass : E d.M d.π (fun _ => 1) = 1 := (probability law).2
  have pv := mean_pos law
  have w : E d.M d.π t.f*d.v = E d.M d.p (fun j => d.x j*t.f j) := by
    have e : E d.M d.π t.f = E d.M d.π (fun j => d.x j*t.f j/d.x j) := by
      apply agree
      intro j hj
      apply PairwiseCount.cancel (law.high j hj)
      have := law.high j hj
      rw [Field.div_mul_cancel (by grind)]
      grind
    rw [e]
    exact SlackCount.change pv law.high d.p (fun j => d.x j*t.f j)
  have raw : E d.M d.π (d.raw i) = t.W + (-d.b)*E d.M d.π t.f := by
    rw [← affine mass]
    apply agree
    intro j hj
    rw [h.raw j hj]; grind
  have om : t.omitted d = E d.M d.π t.f*E d.J d.p d.x +
      (-1)*E d.J d.p (fun j => d.x j*t.f j) := by
    rw [← SlackCount.linear]
    apply agree
    intro j _
    unfold Price.avg
    grind
  have full := h.full
  rw [diff,diff] at full
  have hh : E d.M d.p (fun _ => 1)+E d.J d.p (fun _ => 1)+d.pa+d.p0=1 := by
    have := a.excluded
    have := law.mass
    grind
  have bal : d.v+d.pa*d.xa+E d.J d.p d.x-d.p0*d.h0=d.b+d.e := by
    have := a.delta
    have := a.value
    grind
  have := congrArg (fun z => t.W*z) hh
  have := congrArg (fun z => E d.M d.π t.f*z) bal
  rw [om,raw]
  unfold Price.avg
  grind

private theorem common (a : Premises d) (c : Caps d) (h : AtPrice d i t) :
    0 ≤ t.avg d ∧ t.avg d ≤ 1 ∧ t.omitted d ≤ 0 ∧
    d.P i-E d.M d.π (d.raw i) ≤
      d.p0*d.h0*(1-t.avg d)+t.omitted d+d.pa*d.xa*(t.avg d-t.fa) := by
  have wt : ∀ j ∈ d.M, 0 < d.π j := (probability a.law).1
  have mass : E d.M d.π (fun _ => 1) = 1 := (probability a.law).2
  have h₀ : 0 ≤ t.avg d := (nonnegative (f:=t.f) wt (fun j hj => (h.bounded j hj).1)).1
  have h₁ : t.avg d ≤ 1 := by
    have le : E d.M d.π t.f ≤ E d.M d.π (fun _ => 1) :=
      mean_le wt (fun j hj => (h.bounded j hj).2)
    rw [mass] at le
    exact le
  have om : t.omitted d ≤ 0 := by
    have le : t.omitted d ≤ E d.J d.p (fun _ => 0) := by
      apply mean_le a.wtJ
      intro j hj
      have l : t.avg d ≤ t.f j := by
        have l : E d.M d.π t.f ≤ E d.M d.π (fun _ => t.f j) := mean_le wt (h.Jdom j hj)
        rw [constant mass] at l
        exact l
      have := OrderedRing.mul_le_mul_of_nonneg_left l (c.Jpos j hj)
      grind
    have zero := SlackCount.scale d.J d.p (fun _ => 1) (0:K)
    simp only [Semiring.one_mul] at zero
    grind
  have := OrderedRing.mul_nonneg a.excess h₀
  have := OrderedRing.mul_le_mul_of_nonneg_left h.low (OrderedRing.mul_nonneg a.low.1 a.least.2.2)
  rw [price_identity a h]
  grind

/-- At every retained price the error is at most .21. -/
theorem short_price (a : Premises d) (c : Caps d) (h : AtPrice d i t) :
    100*(d.P i-E d.M d.π (d.raw i)) ≤ 21 := by
  obtain ⟨nm,cap,om,fee⟩ := common a c h
  have wt : ∀ j ∈ d.M, 0 < d.π j := (probability a.law).1
  have mass : E d.M d.π (fun _ => 1) = 1 := (probability a.law).2
  have := OrderedRing.mul_le_mul_of_nonneg_left c.low (show 0 ≤ 1-t.avg d by grind)
  rcases h.adom with l | ⟨high,dom⟩
  · have le : E d.M d.π t.f ≤ E d.M d.π (fun _ => t.fa) := mean_le wt l
    rw [constant mass] at le
    have := OrderedRing.mul_le_mul_of_nonneg_left (show t.avg d ≤ t.fa from le) c.least.1
    grind
  · have le : E d.M d.π (fun k => 0+7*t.f k) ≤ E d.M d.π (fun _ => 10*t.fa) := by
      apply mean_le wt
      intro k hk
      have := dom k hk
      grind
    rw [affine mass,constant mass] at le
    have h' : 0+7*t.avg d ≤ 10*t.fa := le
    have := OrderedRing.mul_le_mul_of_nonneg_left h' c.least.1
    have := OrderedRing.mul_le_mul_of_nonneg_left high nm
    grind

/-- The large-price estimate retains the sign of δ. For small
1−avg we discard J. Otherwise we recombine J with the least high. -/
theorem long_price (a : Premises d) (c : Caps d) (h : AtPrice d i t)
    (large : 48 ≤ d.x i) : 100000000*(d.P i-E d.M d.π (d.raw i)-d.neg) ≤ 545 := by
  obtain ⟨nm,cap,om,fee⟩ := common a c h
  obtain ⟨ta,tj⟩ := h.tail large
  let z := 2000000*(1-t.avg d)
  have nz : 0 ≤ z := by unfold z; grind
  have uz : z ≤ 2000000 := by unfold z; grind
  have nneg := neg_pos d
  have nl := OrderedRing.mul_nonneg a.low.1 a.least.2.2
  have l := c.low
  have ga := c.least
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left ta ga.1
  have h₂ : d.p0*d.h0*z = 2000000*d.p0*d.h0*(1-t.avg d) := by unfold z; grind
  have h₃ : d.pa*d.xa*z = 2000000*d.pa*d.xa*(1-t.avg d) := by unfold z; grind
  by_cases small : z ≤ 9
  · have := OrderedRing.mul_le_mul_of_nonneg_left small nl
    have := OrderedRing.mul_nonneg ga.1 nz
    grind
  · have cmp : E d.J d.p (fun j => (d.x j*(t.avg d-t.f j))*2000000) ≤
        E d.J d.p (fun j => d.x j*(9-z)) := by
      apply mean_le a.wtJ
      intro j hj
      have := OrderedRing.mul_le_mul_of_nonneg_left (tj j hj) (c.Jpos j hj)
      unfold z
      grind
    rw [SlackCount.scale,SlackCount.scale] at cmp
    have bj : t.omitted d*2000000 ≤ E d.J d.p d.x*(9-z) := cmp
    have hδ : -d.δ ≤ d.neg := by unfold Model.neg; split <;> grind
    have := OrderedRing.mul_le_mul_of_nonneg_left hδ (show 0 ≤ z-9 by grind)
    have := OrderedRing.mul_le_mul_of_nonneg_left uz nneg
    have := a.delta
    have := congrArg (fun y => y*z) a.delta
    grind

/-- Sufficient local hypotheses without either averaged price error. -/
structure Certificates (d : Model R K) : Prop extends Premises d where
  caps : Caps d
  data : ∀ i ∈ d.M, ∃ t, AtPrice d i t
  lower : ∀ i ∈ d.M, d.x i < 48 →
    ∀ j ∈ d.M, d.rate i*(100*d.raw i j+24) ≤ 100*d.F i j
  upper : ∀ i ∈ d.M, 48 ≤ d.x i →
    10000*d.rate i ≤ 94 ∧
    ∀ j ∈ d.M, d.rate i*d.raw i j ≤ d.F i j

theorem inputs (a : Certificates d) : Inputs d where
  toPremises := a.toPremises
  short i hi small := by
    obtain ⟨t,h⟩ := a.data i hi
    exact ⟨short_price a.toPremises a.caps h,a.lower i hi small⟩
  long i hi large := by
    obtain ⟨t,h⟩ := a.data i hi
    exact ⟨long_price a.toPremises a.caps h large,a.upper i hi large⟩

/-- Complete weighted implication from per-row assumptions in §§4–5. -/
theorem from_certificates (a : Certificates d) :
    d.N = 0 ∧ 1000000*d.D' < 6343 ∧ 1000000*d.I < 18033 ∧
      1000000*d.p0 < 204114 :=
  endpoint (inputs a)

#print axioms price_identity
#print axioms short_price
#print axioms long_price
#print axioms inputs
#print axioms from_certificates
end Endpoint
