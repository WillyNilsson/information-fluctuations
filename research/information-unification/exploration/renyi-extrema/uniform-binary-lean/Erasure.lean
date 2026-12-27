import Posterior
open Lean.Grind
namespace BinaryUpper

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- The gap has a strictly convex middle (a second derivative zero at
the center itself is allowed), concave tails and nonnegative endpoints.
The coordinates are shifted by one, so the support is [0,2]. -/
structure Bowl (j : Jet K) (z : K) : Prop where
  regular : Regular j 2
  left : 0 ≤ j.f 0
  right : 0 ≤ j.f 2
  touch : j.f z = 0
  slope : j.d z = 0
  shape : ∃ u v, 0 ≤ u ∧ u < z ∧ z < v ∧ v ≤ 2 ∧
    (∀ x, 0 < x → x < u → j.dd x ≤ 0) ∧
    (∀ x, u < x → x < v → x ≠ z → 0 < j.dd x) ∧
    (∀ x, v < x → x < 2 → j.dd x ≤ 0)

variable {j : Jet K} {z l x r : K}

/-- Positivity inside a concave tail is forced by its endpoint values. -/
theorem tail_positive (m : Regular j 2) (hl : 0 ≤ l) (lx : l < x)
    (xr : x < r) (hr : r ≤ 2) (el : 0 ≤ j.f l) (er : 0 ≤ j.f r)
    (strict : 0 < j.f l ∨ 0 < j.f r)
    (tail : ∀ w, l < w → w < r → j.dd w ≤ 0) : 0 < j.f x := by
  obtain ⟨a,la,ax,ea⟩ := m.value hl lx (by grind)
  obtain ⟨b,xb,br,eb⟩ := m.value (by grind) xr hr
  obtain ⟨c,ac,cb,ec⟩ := m.slope (x:=a) (y:=b) (by grind) (by grind) (by grind)
  have := tail c (by grind) (by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ -j.dd c by grind)
  have down : j.d b ≤ j.d a := by grind
  apply Classical.byContradiction
  intro hn
  by_cases rise : 0 < j.d a
  · have := OrderedRing.mul_pos (show 0 < x-l by grind) rise
    grind
  by_cases fall : j.d b < 0
  · have := OrderedRing.mul_pos (show 0 < r-x by grind) (show 0 < -j.d b by grind)
    grind
  rw [show j.d a = 0 by grind] at ea
  rw [show j.d b = 0 by grind] at eb
  grind

theorem interior_positive (b : Bowl j z) (hx : 0 < x) (h2 : x < 2) (ne : x ≠ z) :
    0 < j.f x := by
  obtain ⟨u,v,pu,uz,zv,pv,left,inner,right⟩ := b.shape
  have mid (y : K) (uy : u ≤ y) (yv : y ≤ v) (yz : y ≠ z) : 0 < j.f y := by
    have slope := b.slope
    have touch := b.touch
    by_cases h : y < z
    · obtain ⟨a,ya,az,eq⟩ := b.regular.value (by grind) h (by grind)
      have := d_rise b.regular (by grind) az (by grind)
        (fun w _ _ => inner w (by grind) (by grind) (by grind))
      have := OrderedRing.mul_pos (show 0 < z-y by grind) (show 0 < -j.d a by grind)
      grind
    obtain ⟨a,za,ay,eq⟩ := b.regular.value (x:=z) (y:=y) (by grind) (by grind) (by grind)
    have := d_rise b.regular (by grind) za (by grind)
      (fun w _ _ => inner w (by grind) (by grind) (by grind))
    have := OrderedRing.mul_pos (show 0 < y-z by grind) (show 0 < j.d a by grind)
    grind
  by_cases xu : x < u
  · have su := mid u (by grind) (by grind) (by grind)
    exact tail_positive b.regular (by grind) hx xu (by grind) b.left (by grind) (Or.inr su) left
  by_cases vx : v < x
  · have sv := mid v (by grind) (by grind) (by grind)
    exact tail_positive b.regular (by grind) vx h2 (by grind) (by grind) b.right (Or.inl sv) right
  exact mid x (by grind) (by grind) ne

def erasureGap (p A B : K) (φ : Jet K) (f : K → K) (i : Output K) : K :=
  2*mix p f i - 2 - A*φ.f i.r - B*φ.f i.s

def BEC (os : List (Output K)) (p : K) : Prop :=
  2*p = 1 ∧ ∀ i ∈ os,
    (i.r = 1 ∧ i.s = 1) ∨ (i.r = 0 ∧ i.s = 2) ∨ (i.r = 2 ∧ i.s = 0)

def isContact (p : K) (i : Output K) : Prop :=
  (i.r = 1 ∧ i.s = 1) ∨
    (2*p = 1 ∧ ((i.r = 0 ∧ i.s = 2) ∨ (i.r = 2 ∧ i.s = 0)))

variable {p a b L A B : K} {os : List (Output K)} {φ : Jet K} {f : K → K}

theorem per_output (w : Channel os p a b L φ) (bowl : Bowl j (2*p))
    (endL : j.f 0 = 0 ↔ 2*p = 1) (endR : j.f 2 = 0 ↔ 2*p = 1)
    {i : Output K} (hi : i ∈ os) :
    0 ≤ j.f (2*p*i.r) ∧ (j.f (2*p*i.r) = 0 ↔ isContact p i) := by
  have bal := w.mixture i hi
  have hp := w.p0
  have hq : 0 < 1-p := by have := w.p1; grind
  have px := OrderedRing.mul_nonneg (show 0 ≤ p by grind) (w.domain i hi).1
  have qy := OrderedRing.mul_nonneg (show 0 ≤ 1-p by grind) (w.domain i hi).2.2.1
  have touch := bowl.touch
  have left := bowl.left
  have right := bowl.right
  have mid : 2*p*i.r = 2*p ↔ (i.r = 1 ∧ i.s = 1) := by
    constructor
    · intro h
      have := cancel_pos hp (show p*(i.r-1) = 0 by grind)
      have := cancel_pos hq (show (1-p)*(i.s-1) = 0 by grind)
      grind
    intro h
    rw [h.1]; grind
  have uniform (h : 2*p = 1) : 2*p*i.r = i.r ∧ i.r+i.s = 2 := by
    have := congrArg (fun z => z*i.r) h
    have := congrArg (fun z => z*i.s) h
    grind
  by_cases e : 2*p*i.r = 0
  · rw [e]
    refine ⟨left,?_⟩
    unfold isContact
    grind
  by_cases e' : 2*p*i.r = 2
  · rw [e']
    refine ⟨right,?_⟩
    unfold isContact
    grind
  by_cases hit : 2*p*i.r = 2*p
  · unfold isContact
    grind
  have := interior_positive bowl (x:=2*p*i.r) (by grind) (by grind) hit
  unfold isContact
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem erasure_sum (os : List (Output K)) (p A B : K) (φ : Jet K) (f : K → K) :
    avg os (erasureGap p A B φ f) =
      2*total (flatten p os) f - 2*avg os (fun _ => 1) -
      A*avg os (fun i => φ.f i.r) - B*avg os (fun i => φ.f i.s) := by
  induction os with
  | nil => simp [avg,total,flatten]; grind
  | cons i os ih =>
    simp only [total,flatten,avg,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,List.sum_cons,erasureGap,mix] at ih ⊢
    grind

theorem nonzero_row (w : Channel os p a b L φ) (positive : 0 < φ.f a + φ.f b)
    (base : φ.f 1 = 0) : ∃ i ∈ os, i.r ≠ 1 := by
  apply Classical.byContradiction
  intro hn
  have all (i : Output K) (hi : i ∈ os) : φ.f i.r = 0 := by
    have : i.r = 1 := by
      apply Classical.byContradiction
      intro ne
      exact hn ⟨i,hi,ne⟩
    rw [this,base]
  have zero (s : List (Output K)) (sub : ∀ i ∈ s, i ∈ os) :
      avg s (fun i => φ.f i.r) = 0 := by
    induction s with
    | nil => simp [avg]
    | cons i s ih =>
      have e := ih (fun j hj => sub j (by simp [hj]))
      have f := all i (sub i (by simp))
      simp only [avg,List.map_cons,List.sum_cons] at e ⊢
      rw [f,e]
      grind
  have := w.firstCost
  rw [zero os (fun _ h => h)] at this
  grind

/-- Raw moment erasure bound. For the tilt in erasure.tex,
A+B = 2(2^(α−1)−1)/log 2. -/
theorem erasure_lower (w : Channel os p a b L φ) (positive : 0 < φ.f a + φ.f b)
    (base : φ.f 1 = 0) (bowl : Bowl j (2*p))
    (endL : j.f 0 = 0 ↔ 2*p = 1) (endR : j.f 2 = 0 ↔ 2*p = 1)
    (eval : ∀ i ∈ os, j.f (2*p*i.r) = erasureGap p A B φ f i) :
    4+(A+B)*(φ.f a+φ.f b) ≤ 4*total (flatten p os) f ∧
    (4+(A+B)*(φ.f a+φ.f b) = 4*total (flatten p os) f ↔ BEC os p) := by
  let d := erasureGap p A B φ f
  have tests (i : Output K) (hi : i ∈ os) : 0 ≤ d i ∧ (d i = 0 ↔ isContact p i) := by
    have e := per_output w bowl endL endR hi
    rw [eval i hi] at e
    exact e
  obtain ⟨pos,eq⟩ := avg_nonneg w.q0 (g:=d) (fun i hi => (tests i hi).1)
  have relation : 2*avg os d =
      4*total (flatten p os) f - (4+(A+B)*(φ.f a+φ.f b)) := by
    unfold d
    rw [erasure_sum,w.norm]
    have := congrArg (fun x => A*x) w.firstCost
    have := congrArg (fun x => B*x) w.secondCost
    grind
  refine ⟨by grind,?_,?_⟩
  · intro equality
    have all (i : Output K) (hi : i ∈ os) : isContact p i :=
      (tests i hi).2.mp (eq (by grind) i hi)
    obtain ⟨i,hi,hne⟩ := nonzero_row w positive base
    have h := all i hi
    unfold isContact at h
    refine ⟨by grind,?_⟩
    intro o ho
    have h' := all o ho
    unfold isContact at h'
    grind
  intro bec
  have h : avg os d = 0 := by
    have aux (s : List (Output K)) (sub : ∀ i ∈ s, i ∈ os) : avg s d = 0 := by
      induction s with
      | nil => simp [avg]
      | cons i s ih =>
        have hi := sub i (by simp)
        have e := ih (fun j hj => sub j (by simp [hj]))
        have f := bec.2 i hi
        have z : d i = 0 := (tests i hi).2.mpr (by unfold isContact; have := bec.1; grind)
        simp only [avg,List.map_cons,List.sum_cons] at e ⊢
        rw [z,e]
        grind
    exact aux os (fun _ h => h)
  grind

#print axioms tail_positive
#print axioms interior_positive
#print axioms per_output
#print axioms erasure_sum
#print axioms erasure_lower
end BinaryUpper
