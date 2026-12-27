import Dual
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {R : Type}
variable {rs : List R} {p v s : R → K}

/-- A direction supported on the zero set of the shifted costs s_i-2. -/
def OnZero (rs : List R) (s v : R → K) : Prop :=
  ∀ r ∈ rs, s r ≠ 2 → v r = 0

def Cubic (rs : List R) (p s : R → K) : Prop :=
  ∀ w, OnZero rs s w → dot rs p w = 0 → dot rs p (fun r => w r*w r*w r) = 0

/-- A nonzero quadratic contact in the unsigned case is supported on s=2. -/
theorem onZeroOfContact (mass : ∀ i ∈ rs, 0 < p i)
    (lo : ∀ i ∈ rs, 2 ≤ s i)
    (eq : dot rs p (fun i => (s i-2)*(v i*v i)) = 0) : OnZero rs s v := by
  intro i hi ne
  apply Classical.byContradiction
  intro bad
  have good (j : R) (hj : j ∈ rs) : 0 ≤ p j * ((s j-2)*(v j*v j)) := by
    have := mass j hj
    have := lo j hj
    have sq : 0 ≤ v j * v j := by
      by_cases h : 0 ≤ v j
      · exact OrderedRing.mul_nonneg h h
      · have h : 0 ≤ -v j := by grind
        have := OrderedRing.mul_nonneg h h
        grind
    exact OrderedRing.mul_nonneg (by grind) (OrderedRing.mul_nonneg (by grind) sq)
  have sp : 0 < s i-2 := by have := lo i hi; grind
  have vp : 0 < v i*v i := by
    by_cases h : 0 < v i
    · exact OrderedRing.mul_pos h h
    · have h : 0 < -v i := by grind
      have := OrderedRing.mul_pos h h
      grind
  have e := ellStrict (x:=p) (y:=fun j => (s j-2)*(v j*v j)) good hi
    (OrderedRing.mul_pos (mass i hi) (OrderedRing.mul_pos sp vp))
  grind

/-- A centered nonzero direction has two distinct nonzero coordinates. -/
theorem twoCoordinates (nd : rs.Nodup) (mass : ∀ i ∈ rs, 0 < p i)
    (mean : dot rs p v = 0) (nz : ∃ i ∈ rs, v i ≠ 0) :
    ∃ a ∈ rs, ∃ b ∈ rs, a ≠ b ∧ v a ≠ 0 ∧ v b ≠ 0 := by
  classical
  obtain ⟨a,ha,va⟩ := nz
  refine ⟨a,ha,?_⟩
  apply Classical.byContradiction
  intro bad
  have tail : dot (rs.erase a) p v = 0 := by
    apply zeroRight
    intro b hb
    have ne : a ≠ b := by intro h; exact nd.not_mem_erase (h ▸ hb)
    exact Classical.byContradiction (fun h => bad ⟨b,List.mem_of_mem_erase hb,ne,va,h⟩)
  rw [perm p v (List.perm_cons_erase ha),cons,tail] at mean
  have := mass a ha
  grind

theorem cubicPair (rs : List R) (p v w : R → K) :
    dot rs p (fun i => (v i+w i)*(v i+w i)*(v i+w i)) -
      dot rs p (fun i => (v i-w i)*(v i-w i)*(v i-w i)) =
        6*dot rs p (fun i => v i*v i*w i) + 2*dot rs p (fun i => w i*w i*w i) := by
  induction rs with
  | nil => simp [dot]; grind
  | cons i rs ih => rw [cons,cons,cons,cons]; grind

theorem Cubic.polar (h : Cubic rs p s) (hv : OnZero rs s v) (mv : dot rs p v = 0)
    {w : R → K} (hw : OnZero rs s w) (mw : dot rs p w = 0) :
    dot rs p (fun i => v i*v i*w i) = 0 := by
  have ha : OnZero rs s (fun i => v i + w i) := by
    intro i hi ne
    simp only [hv i hi ne,hw i hi ne]
    grind
  have hb : OnZero rs s (fun i => v i - w i) := by
    intro i hi ne
    simp only [hv i hi ne,hw i hi ne]
    grind
  have ma : dot rs p (fun i => v i + w i) = 0 := by
    have e : (fun i => v i + w i) = (fun i => v i - (-1)*w i) := by funext i; grind
    rw [e,right,mv,mw]
    grind
  have mb : dot rs p (fun i => v i - w i) = 0 := by
    have e : (fun i => v i - w i) = (fun i => v i - 1*w i) := by funext i; grind
    rw [e,right,mv,mw]
    grind
  have hp := cubicPair rs p v w
  rw [h _ ha ma,h _ hb mb,h _ hw mw] at hp
  grind

/-- Polarize the cubic at a pair test to see that all quadratic
coordinates have equal square wherever the shifted cost vanishes. -/
theorem Cubic.squares (h : Cubic rs p s) (nd : rs.Nodup) (mass : ∀ i ∈ rs, 0 < p i)
    (hv : OnZero rs s v) (mv : dot rs p v = 0)
    {a b : R} (ha : a ∈ rs) (hb : b ∈ rs) (ne : a ≠ b) (sa : s a = 2) (sb : s b = 2) :
    v a*v a = v b*v b := by
  classical
  let w := fun r => if a = r then p b else if b = r then -p a else 0
  have wa : w a = p b := by simp [w]
  have wb : w b = -p a := by simp [w,ne]
  have hw : OnZero rs s w := by
    intro i _ hi
    have na : a ≠ i := by intro e; subst i; contradiction
    have nb : b ≠ i := by intro e; subst i; contradiction
    simp [w,na,nb]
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
  have e := h.polar hv mv hw mw
  have leftOver : dot ((rs.erase a).erase b) p (fun i => v i*v i*w i) = 0 := by
    apply zeroRight
    intro i hi
    simp only [tail i hi]
    grind
  rw [perm p _ ep,cons,cons,leftOver] at e
  simp only [wa,wb] at e
  have pp := OrderedRing.mul_pos (mass a ha) (mass b hb)
  have : p a*p b ≠ 0 := by grind
  have prod : (p a*p b)*(v a*v a - v b*v b) = 0 := by grind
  have : v a*v a - v b*v b = 0 := by grind
  grind

#print axioms Cubic.squares
#print axioms onZeroOfContact
#print axioms twoCoordinates
#print axioms Cubic.polar
end SparseLaw
