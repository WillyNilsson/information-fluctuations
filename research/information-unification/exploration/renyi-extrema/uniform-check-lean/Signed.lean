import Cubic
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}
variable {rs : List R} {p v s : R → K}

/-- The Hessian condition for every centered direction. -/
def Hessian (rs : List R) (p s : R → K) : Prop :=
  ∀ w, dot rs p w = 0 → 0 ≤ dot rs p (fun i => (s i-2)*(w i*w i))

/-- The two-coordinate test leaves at most one negative shifted multiplier. -/
theorem Hessian.exceptional (h : Hessian rs p s) (nd : rs.Nodup)
    (mass : ∀ i ∈ rs, 0 < p i) {a : R} (ha : a ∈ rs) (sa : s a < 2)
    {b : R} (hb : b ∈ rs) (ne : a ≠ b) : 2 < s b := by
  classical
  let w := fun r => if a = r then p b else if b = r then -p a else 0
  have wa : w a = p b := by simp [w]
  have wb : w b = -p a := by simp [w,ne]
  have memb : b ∈ rs.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  have ep := (List.perm_cons_erase ha).trans ((List.perm_cons_erase memb).cons a)
  have tail (r : R) (hr : r ∈ (rs.erase a).erase b) : w r = 0 := by
    have na : a ≠ r := by
      intro e
      subst r
      exact nd.not_mem_erase (List.mem_of_mem_erase hr)
    have nb : b ≠ r := by
      intro e
      subst r
      exact (nd.erase a).not_mem_erase hr
    simp [w,na,nb]
  have mw : dot rs p w = 0 := by
    rw [perm p w ep,cons,cons,zeroRight p tail,wa,wb]
    grind
  have e := h w mw
  have rem : dot ((rs.erase a).erase b) p (fun i => (s i-2)*(w i*w i)) = 0 := by
    apply zeroRight
    intro i hi
    simp only [tail i hi]
    grind
  rw [perm p _ ep,cons,cons,rem] at e
  simp only [wa,wb] at e
  have pa := mass a ha
  have pb := mass b hb
  have neg := OrderedRing.mul_pos pa (OrderedRing.mul_pos (show 0 < 2-s a by grind)
    (OrderedRing.mul_pos pb pb))
  apply Classical.byContradiction
  intro bad
  have other := OrderedRing.mul_nonneg (show 0 ≤ p b by grind)
    (OrderedRing.mul_nonneg (show 0 ≤ 2-s b by grind)
      (OrderedRing.mul_nonneg (show 0 ≤ p a by grind) (show 0 ≤ p a by grind)))
  grind

/-- A nonzero stationary quadratic column can be rescaled to the
reciprocal direction if no shifted multiplier is zero. -/
theorem reciprocal {μ : K} (stat : ∀ i ∈ rs, (s i-2)*v i = μ)
    (mean : dot rs p v = 0) (nz : ∃ i ∈ rs, v i ≠ 0)
    (off : ∀ i ∈ rs, s i ≠ 2) :
    ∃ z, dot rs p z = 0 ∧ ∀ i ∈ rs, (s i-2)*z i = 1 := by
  obtain ⟨j,hj,ne⟩ := nz
  have nμ : μ ≠ 0 := by
    have := stat j hj
    have := off j hj
    grind
  let t := (1:K)/μ
  have tμ : t*μ = 1 := Field.div_mul_cancel nμ
  refine ⟨fun i => t*v i,?_,?_⟩
  · rw [swap,scalePair,swap rs v p,mean]
    grind
  · intro i hi
    have := stat i hi
    grind

theorem positiveDirection {t z : K} (ht : 2 < t) (hz : (t-2)*z = 1) : 0 < z := by
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_nonneg (show 0 ≤ t-2 by grind) (show 0 ≤ -z by grind)
  grind

/-- If the normalized quadratic direction has vanishing third variation
then the exceptional multiplier must be strictly positive. -/
theorem Hessian.signedPositive (h : Hessian rs p s) (nd : rs.Nodup)
    (mass : ∀ i ∈ rs, 0 < p i) {a : R} (ha : a ∈ rs) (sa : s a < 2)
    (other : ∃ b ∈ rs, a ≠ b) (recip : ∀ i ∈ rs, (s i-2)*v i = 1)
    (third : dot rs p (fun i => s i*(v i*v i*v i)) = 0) : 0 < s a := by
  apply Classical.byContradiction
  intro bad
  have pos (i : R) (hi : i ∈ rs) (ne : a ≠ i) : 0 < p i * (s i*(v i*v i*v i)) := by
    have si := h.exceptional nd mass ha sa hi ne
    have vi := positiveDirection si (recip i hi)
    exact OrderedRing.mul_pos (mass i hi) (OrderedRing.mul_pos (by grind)
      (OrderedRing.mul_pos (OrderedRing.mul_pos vi vi) vi))
  have va : 0 < -v a := positiveDirection (t:=4-s a) (by grind) (by have := recip a ha; grind)
  have nn (i : R) (hi : i ∈ rs) : 0 ≤ p i * (s i*(v i*v i*v i)) := by
    by_cases ne : a = i
    · subst i
      have vv := OrderedRing.mul_pos (OrderedRing.mul_pos va va) va
      have nn := OrderedRing.mul_nonneg (show 0 ≤ p a by have := mass a hi; grind)
        (OrderedRing.mul_nonneg (show 0 ≤ -s a by grind) (show 0 ≤ -v a * -v a * -v a by grind))
      grind
    · have := pos i hi ne
      grind
  obtain ⟨b,hb,ne⟩ := other
  have := ellStrict (x:=p) (y:=fun i => s i*(v i*v i*v i)) nn hb (pos b hb ne)
  grind

#print axioms Hessian.exceptional
#print axioms reciprocal
#print axioms Hessian.signedPositive
end SparseLaw
