import Contraction
open Lean.Grind

namespace Rigidity

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

/-- L bounds log H. The interval [r,M] bounds the multiplier.
B bounds |Θ|. The rates g, d, t are secant bounds for log, both
U and Λ, and Θ respectively. -/
structure Rates (K : Type) where
  L : K
  r : K
  M : K
  B : K
  g : K
  d : K
  t : K

structure Small (c : Rates K) : Prop where
  L : 1 ≤ c.L
  B : 1 ≤ c.B
  log : 0 ≤ c.g
  col : 0 ≤ c.d
  row : 0 ≤ c.t
  range : 4*c.B ≤ c.r
  corr : 4*c.B ≤ c.r*c.r*c.d
  slow : 64*c.L*c.d ≤ 1
  mlog : 8*c.M*c.g ≤ 1
  tlog : c.B*c.g ≤ c.d
  rowLip : c.L*c.t ≤ c.d

structure Box (c : Rates K) (x : Point K) : Prop where
  log : 0 ≤ x.Z ∧ x.Z ≤ c.L
  mult : c.r ≤ x.m ∧ x.m ≤ c.M
  low : 0 ≤ x.u ∧ x.u ≤ 1
  theta : Within x.T c.B

/-- Only four scalar function differences are imported. -/
structure Secants (c : Rates K) (x y : Point K) : Prop where
  log : Within (x.Z-y.Z) (c.g*dist x y)
  low : Within (x.u-y.u) (c.d*dist x y)
  col : Within (x.A-y.A) (c.d*dist x y)
  row : Within (x.T-y.T) (c.t*dist x y)

private theorem wbig {x a b : K} (h : Within x a) (hle : a ≤ b) : Within x b := by
  unfold Within at *
  grind

private theorem wmul {x y a b : K} (h : Within x a) (k : Within y b) :
    Within (x*y) (a*b) := by
  unfold Within at *
  by_cases hx : 0 ≤ x
  · have l := OrderedRing.mul_le_mul_of_nonneg_left k.1 hx
    have r := OrderedRing.mul_le_mul_of_nonneg_left k.2 hx
    have u := OrderedRing.mul_le_mul_of_nonneg_left h.2 (show 0 ≤ b by grind)
    grind
  · have l := OrderedRing.mul_le_mul_of_nonneg_left k.1 (show 0 ≤ -x by grind)
    have r := OrderedRing.mul_le_mul_of_nonneg_left k.2 (show 0 ≤ -x by grind)
    have u := OrderedRing.mul_le_mul_of_nonneg_left h.1 (show 0 ≤ b by grind)
    grind

private theorem remove {x a z : K} (hz : 0 < z)
    (h : Within (z*x) (z*a)) : Within x a := by
  unfold Within at *
  constructor
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos hz (show 0 < -a-x by grind)
    grind
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos hz (show 0 < x-a by grind)
    grind

private theorem magbound (v : K) : Within v (mag v) := by
  unfold Within mag
  split <;> grind

private theorem distbound (x y : Point K) : Within (x.m-y.m) (dist x y) := by
  have hh := magbound (x.H-y.H)
  have hp := magbound (x.price-y.price)
  have hm := magbound (x.m-y.m)
  unfold Within at hh hp hm ⊢
  unfold dist
  grind

private theorem bbound (x : Point K) (c : Rates K) (s : Small c) (bx : Box c x) :
    0 ≤ b x ∧ b x ≤ 1 ∧ c.r*b x ≤ 2 := by
  have h := s.range
  have hh := s.B
  have hm := bx.mult.1
  have hu := bx.low
  have p : 0 < 2+x.m := by grind
  have hb : b x*(2+x.m) = 2*x.u := Field.div_mul_cancel (by grind)
  have hp : 0 ≤ b x := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos p (show 0 < -b x by grind)
    grind
  have ub := OrderedRing.mul_le_mul_of_nonneg_left hm hp
  have lo := OrderedRing.mul_le_mul_of_nonneg_left (show 4 ≤ c.r by grind) hp
  grind

/-- Control the correction 2u/(2+m), even after multiplication
by Θ. This uses the change in m bounded by the input distance,
so no Lipschitz estimate for the correction is assumed. -/
theorem correction (x y : Point K) (c : Rates K) (s : Small c)
    (bx : Box c x) (byy : Box c y) (e : Secants c x y)
    (q : K) (hq : Within q c.B) :
    Within (q*(b x-b y)) (c.d*dist x y) := by
  have hb := s.B
  have hr := s.range
  have hm := bx.mult.1
  have hm' := byy.mult.1
  have rp : 0 < c.r := by grind
  have mp : 0 < 2+x.m := by grind
  have xp : b x*(2+x.m) = 2*x.u := Field.div_mul_cancel (by grind)
  have yp : b y*(2+y.m) = 2*y.u := Field.div_mul_cancel (by grind)
  have dM := distbound x y
  have n0 : 0 ≤ dist x y := by unfold Within at dM; grind
  have d0 := OrderedRing.mul_nonneg s.col n0
  have ry : Within (c.r*b y) 2 := by
    obtain ⟨hl,_,hu⟩ := bbound y c s byy
    have := OrderedRing.mul_nonneg (show 0 ≤ c.r by grind) hl
    unfold Within
    grind
  have first := wmul hq e.low
  have second := wmul ry (wmul hq dM)
  have diff : (2+x.m)*(b x-b y) = 2*(x.u-y.u)-b y*(x.m-y.m) := by grind
  have lhs := congrArg (fun z => z*(c.r*q)) diff
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left first.1 (show 0 ≤ c.r by grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left first.2 (show 0 ≤ c.r by grind)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hr
      (OrderedRing.mul_nonneg (show 0 ≤ c.r by grind) d0)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left s.corr n0
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_left (show c.r ≤ 2+x.m by grind)
      (OrderedRing.mul_nonneg (show 0 ≤ c.r by grind) d0)
  apply remove (OrderedRing.mul_pos mp rp)
  unfold Within at second ⊢
  grind

#print axioms correction

/-- The four secant bounds imply all the weighted estimates needed
for the finite contraction, with the explicit constant 64. -/
theorem estimates (x y : Point K) (c : Rates K) (s : Small c)
    (bx : Box c x) (byy : Box c y) (e : Secants c x y) :
    Estimates x y (c.d*dist x y) := by
  have hh := distbound x y
  have n0 : 0 ≤ dist x y := by unfold Within at hh; grind
  have d0 := OrderedRing.mul_nonneg s.col n0
  have z0 := OrderedRing.mul_nonneg s.log n0
  have hL := bx.log
  have hB := s.B
  have L := s.L
  have r := s.range
  have M := byy.mult
  have slow := OrderedRing.mul_le_mul_of_nonneg_left s.slow n0
  have tl := OrderedRing.mul_le_mul_of_nonneg_left s.tlog n0
  have bc := correction x y c s bx byy e 1 (by unfold Within; grind)
  refine ⟨hL.1,?_,?_,?_,?_,e.low,e.col,?_,?_,?_,correction x y c s bx byy e y.T byy.theta⟩
  · have := OrderedRing.mul_le_mul_of_nonneg_left L d0
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left hL.2 d0
    grind
  · have mb : Within (8*y.m) (8*c.M) := by unfold Within; grind
    have := OrderedRing.mul_le_mul_of_nonneg_left s.mlog n0
    exact wbig (wmul mb e.log) (by grind)
  · have := OrderedRing.mul_le_mul_of_nonneg_left hB z0
    exact wbig e.log (by grind)
  · simpa only [Semiring.one_mul] using bc
  · have bb := bbound x c s bx
    have z : Within (x.Z-1+b x) c.L := by unfold Within; grind
    have := OrderedRing.mul_le_mul_of_nonneg_left s.rowLip n0
    exact wbig (wmul z e.row) (by grind)
  · exact wbig (wmul byy.theta e.log) (by grind)

/-- Direct contraction from the four ordinary secant estimates. -/
theorem from_secants (x y : Point K) (c : Rates K) (s : Small c)
    (bx : Box c x) (byy : Box c y) (e : Secants c x y)
    (hx : Contact x) (hy : Contact y) :
    x.H = y.H ∧ x.price = y.price ∧ x.m = y.m :=
  contract _ _ _ hx hy (estimates x y c s bx byy e)

#print axioms estimates
#print axioms from_secants
end Rigidity
