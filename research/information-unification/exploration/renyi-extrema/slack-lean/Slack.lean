import Weights
open Lean.Grind PairwiseCount
namespace SlackCount
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

def drift (rows : List I) (p x Δ L : I → K) (W : I → I → K) (c : K) (i : I) :=
  G c Δ x i * E rows p (fun j => L i-W i j)

def residual (b c : K) (x g Δ L : I → K) (W : I → I → K) (i j : I) :=
  x i*x j+x i*g i*(b-x j)-G c Δ x i*mix b (x j) (L i) (W i j)

def boundKernel (b c : K) (x Δ L : I → K) (W : I → I → K) (i j : I) :=
  G c Δ x i*mix b (x j) (L i) (W i j)

variable {rows : List I} {p x Δ P L g : I → K} {W N : I → I → K} {μ b c v : K}

private theorem row_value (h : Law rows p x μ v) (b c : K) (g Δ L : I → K) (W : I → I → K)
    (i : I) (price : μ*L i+E rows p (W i) = P i) :
    E rows p (residual b c x g Δ L W i) =
      v*(U c Δ P i-x i-loss c Δ P x i) +
      (b*(1-μ)-v)*(x i*g i)+(b-v)*drift rows p x Δ L W c i := by
  have rep : residual b c x g Δ L W i =
      (fun j => 1*((x i-x i*g i)*x j + (b*x i*g i)*(1:K)) +
                 (-G c Δ x i)*mix b (x j) (L i) (W i j)) := by
    funext j
    unfold residual
    grind
  rw [rep,linear,linear,h.mean,price_identity h,price]
  have := congrArg (fun t => b*x i*g i*t) h.mass
  unfold loss drift
  grind

private theorem combine (rows : List I) (p U x D F A : I → K) (v r t : K) :
    E rows p (fun i => v*(U i-x i-D i) + r*F i + t*A i) =
      v*(E rows p U-E rows p x-E rows p D)+r*E rows p F+t*E rows p A := by
  induction rows with
  | nil => simp [E]; grind
  | cons i rows ih =>
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    grind

/-- Exact error formula. No comparison between v and b is assumed. The sign
of the slack correction is explicit on the right. -/
theorem decomposition (h : Law rows p x μ v)
    (price : ∀ i ∈ rows, μ*L i+E rows p (W i) = P i)
    (total : E rows p (U c Δ P) = b) (g : I → K) :
    (b-v)*(v+E rows p (drift rows p x Δ L W c)+E rows p (fun i => x i*g i)) =
      pair rows p (residual b c x g Δ L W) + v*E rows p (loss c Δ P x) +
        b*μ*E rows p (fun i => x i*g i) := by
  have rowsum := agree rows p
    (fun i => E rows p (residual b c x g Δ L W i))
    (fun i => v*(U c Δ P i-x i-loss c Δ P x i) +
      (b*(1-μ)-v)*(x i*g i)+(b-v)*drift rows p x Δ L W c i)
      (fun i hi => row_value h b c g Δ L W i (price i hi))
  unfold pair
  rw [rowsum,combine,h.mean,total]
  grind

/-- J is any raw pair residual. Only one supported ordered pair needs a
strict gap if every symmetrized residual is nonnegative. -/
theorem pair_sign (h : Law rows p x μ v) {J : I → I → K}
    (test : ∀ i ∈ rows, ∀ j ∈ rows, 0 ≤ sym J i j) :
    0 ≤ pair rows p J ∧
    (pair rows p J = 0 ↔ ∀ i ∈ rows, ∀ j ∈ rows, sym J i j = 0) := by
  obtain ⟨le,iff⟩ := pair_zero h.wt test
  rw [sym_mean] at le iff
  exact ⟨by grind,fun eq => iff.mp (by grind), fun eq => by have := iff.mpr eq; grind⟩

/-- All analytic and count inputs to the comparison. In applications
L i = W(λᵢ,2), and W i j = W(λᵢ,sⱼ). -/
structure Data (rows : List I) (p x Δ P L g : I → K) (W : I → I → K) (μ v b c : K) : Prop where
  law : Law rows p x μ v
  base : 0 < b
  scale : 0 < c
  gap : ∀ i ∈ rows, 0 < Δ i
  pos : ∀ i ∈ rows, 0 < P i
  mono : ∀ i ∈ rows, ∀ j ∈ rows, W i j ≤ L i
  adjust : ∀ i ∈ rows, 0 ≤ g i
  price : ∀ i ∈ rows, μ*L i+E rows p (W i) = P i
  total : E rows p (U c Δ P) = b

/-- The non-strict comparison together with an equality characterization.
Positive slack and one positive adjustment preclude equality. -/
theorem compare (d : Data rows p x Δ P L g W μ v b c)
    (test : ∀ i ∈ rows, ∀ j ∈ rows, 0 ≤ sym (residual b c x g Δ L W) i j) :
    v ≤ b ∧ (v = b ↔
      (∀ i ∈ rows, ∀ j ∈ rows, sym (residual b c x g Δ L W) i j = 0) ∧
      (∀ i ∈ rows, x i = U c Δ P i) ∧ μ*E rows p (fun i => x i*g i) = 0) := by
  let A := E rows p (drift rows p x Δ L W c)
  let Y := E rows p (fun i => x i*g i)
  have pv := mean_pos d.law
  have pa : 0 ≤ A := by
    apply (nonnegative d.law.wt _).1
    intro i hi
    have xi := d.law.high i hi
    have pg : 0 < G c Δ x i := divpos (OrderedRing.mul_pos xi xi)
      (OrderedRing.mul_pos d.scale (d.gap i hi))
    have nw := (nonnegative (f:=fun j => L i-W i j) d.law.wt
      (fun j hj => by have := d.mono i hi j hj; grind)).1
    exact OrderedRing.mul_nonneg (by grind) nw
  have py : 0 ≤ Y := (nonnegative (f:=fun i => x i*g i) d.law.wt
    (fun i hi => OrderedRing.mul_nonneg (by have := d.law.high i hi; grind) (d.adjust i hi))).1
  have fac : 0 < v+A+Y := by grind
  have h := decomposition d.law d.price d.total g
  have ps := d.base
  obtain ⟨pr,er⟩ := pair_sign d.law test
  have tl (i) (hi : i ∈ rows) := tangent (f:=x) d.scale i (d.gap i hi) (d.pos i hi)
  obtain ⟨pl,el⟩ := nonnegative (f:=loss c Δ P x) d.law.wt (fun i hi => (tl i hi).1)
  have pl' := OrderedRing.mul_nonneg (show 0 ≤ v by grind) pl
  have pm := OrderedRing.mul_nonneg d.law.slack py
  have pm' := OrderedRing.mul_nonneg (show 0 ≤ b by grind) pm
  change (b-v)*(v+A+Y) = _ + v*E rows p (loss c Δ P x) + b*μ*Y at h
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos (show 0 < v-b by grind) fac
    grind
  · intro eq
    have z : (b-v)*(v+A+Y) = 0 := by rw [eq]; grind
    have h₁ : E rows p (loss c Δ P x) = 0 := by apply cancel pv; grind
    have h₂ : μ*Y = 0 := by apply cancel ps; grind
    exact ⟨er.mp (by grind),fun i hi => (tl i hi).2.mp (el.mp h₁ i hi),h₂⟩
  · rintro ⟨e₁,e₂,e₃⟩
    have h₁ := er.mpr e₁
    have h₂ := el.mpr (fun i hi => (tl i hi).2.mpr (e₂ i hi))
    have h₃ := congrArg (fun t => b*t) (show μ*Y = 0 from e₃)
    rw [h₁,h₂] at h
    apply cancel fac
    grind

#print axioms decomposition
#print axioms pair_sign
#print axioms compare

/-- The strict raw inequality supplied by the kernel certificate. -/
def Test (rows : List I) (x g : I → K) (N : I → I → K) (b : K) : Prop :=
  ∀ i ∈ rows, ∀ j ∈ rows, N i j + N j i <
    2*x i*x j + x i*g i*(b-x j) + x j*g j*(b-x i)

theorem strict (d : Data rows p x Δ P L g W μ v b c)
    (major : ∀ i ∈ rows, ∀ j ∈ rows, boundKernel b c x Δ L W i j ≤ N i j)
    (test : Test rows x g N b) : v < b := by
  have pos : ∀ i ∈ rows, ∀ j ∈ rows, 0 < sym (residual b c x g Δ L W) i j := by
    intro i hi j hj
    have h₁ := major i hi j hj
    have h₂ := major j hj i hi
    have h₃ := test i hi j hj
    unfold boundKernel at h₁ h₂
    unfold sym residual
    grind
  have res := compare d (fun i hi j hj => by have := pos i hi j hj; grind)
  have ex : ∃ i, i ∈ rows := by
    have := d.law.ne
    cases rows with
    | nil => contradiction
    | cons i rows => exact ⟨i,by simp⟩
  obtain ⟨i,hi⟩ := ex
  have ne : v ≠ b := by
    intro eq
    have := (res.2.mp eq).1 i hi i hi
    have := pos i hi i hi
    grind
  have := res.1
  grind

/-- Complete smaller-count comparison. Only high rows occur in groups,
but the price used for each high includes the low row, of mass μ. -/
theorem from_groups {groups : List (List I)}
    (cover : groups.flatten = rows) (counts : Partition groups p Δ P)
    (h : Law rows p x μ v) (pb : 0 < b) (pk : 0 < (columns groups : K))
    (ratio : c = b / columns groups)
    (gap : ∀ i ∈ rows, 0 < Δ i)
    (price : ∀ i ∈ rows, μ*L i+E rows p (W i) = P i)
    (mono : ∀ i ∈ rows, ∀ j ∈ rows, W i j ≤ L i)
    (ng : ∀ i ∈ rows, 0 ≤ g i)
    (major : ∀ i ∈ rows, ∀ j ∈ rows, boundKernel b c x Δ L W i j ≤ N i j)
    (test : Test rows x g N b) :
    v < b ∧ μ*2+E rows p (fun i => x i+2) < b+2 := by
  have pc : 0 < c := by rw [ratio]; exact divpos pb pk
  have id : c*columns groups = b := by rw [ratio]; exact Field.div_mul_cancel (by grind)
  have total := budget counts id
  rw [cover] at total
  have pp : ∀ i ∈ rows, 0 < P i := by
    intro i hi
    rw [← cover] at hi
    obtain ⟨group,hg,hj⟩ := List.mem_flatten.mp hi
    obtain ⟨t,pt,_,same⟩ := counts group hg
    rw [same i hj]
    exact pt
  have d : Data rows p x Δ P L g W μ v b c :=
    ⟨h,pb,pc,gap,pp,mono,ng,price,total⟩
  have lt := strict d major test
  have rep : (fun i => x i+2) = (fun i => 1*x i+2*(1:K)) := by funext i; grind
  refine ⟨lt,?_⟩
  rw [rep,linear,h.mean]
  have := h.mass
  grind

#print axioms strict
#print axioms from_groups
end SlackCount

