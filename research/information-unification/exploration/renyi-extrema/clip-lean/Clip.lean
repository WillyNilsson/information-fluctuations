import Std
open Lean.Grind
namespace Clip
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

noncomputable def larger (a b : K) : K := by
  classical
  exact if a ≤ b then b else a

noncomputable def smaller (a b : K) : K := by
  classical
  exact if a ≤ b then a else b

/-- z means W(0), w means W(t), and k is the cap on the loss at zero. -/
def threshold (B h Y z k : K) := (Y*z-h-k)/B
noncomputable def coeff (B h Y z k a : K) := larger a (threshold B h Y z k)

def base (B h Y a t w : K) := h-Y*w+a*(B-t)
def alt (B h Y z k t w : K) := t/B*h+(t-B)/B*k-Y*(w+(t-B)/B*z)
noncomputable def R (B h Y z k a t w : K) := base B h Y (coeff B h Y z k a) t w

noncomputable def piece (B h Y z k a t w : K) : K := by
  classical
  exact if t ≤ B then larger (base B h Y a t w) (alt B h Y z k t w)
        else smaller (base B h Y a t w) (alt B h Y z k t w)

variable {A B h Y z k a t w : K}

private theorem cancel {x a b : K} (hx : 0 < x) (h : a*x = b*x) : a = b := by
  have hh := congrArg (fun y => y*x⁻¹) h
  have inv := Field.mul_inv_cancel (show x ≠ 0 by grind)
  simp only [Semiring.mul_assoc,inv,Semiring.mul_one] at hh
  exact hh

theorem square_weight (pa : 0 < A) {f : K} (pf : 0 ≤ f) : 0 ≤ (f*f)/A := by
  have hh : (f*f)/A*A=f*f := Field.div_mul_cancel (by grind)
  have := OrderedRing.mul_nonneg pf pf
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (show 0 < -((f*f)/A) by grind) pa
  grind

/-- The selected coefficient is the smallest admissible upward adjustment. -/
theorem least (pb : 0 < B) (h Y z k a d : K) :
    coeff B h Y z k a ≤ d ↔ a ≤ d ∧ -k ≤ base B h Y d 0 z := by
  have eq : threshold B h Y z k*B=Y*z-h-k := Field.div_mul_cancel (by grind)
  have ord : threshold B h Y z k ≤ d ↔ -k ≤ base B h Y d 0 z := by
    unfold base
    constructor
    · intro he
      have := OrderedRing.mul_le_mul_of_nonneg_left he (show 0 ≤ B by grind)
      grind
    · intro he
      apply Classical.byContradiction
      intro hn
      have := OrderedRing.mul_pos pb (show 0 < threshold B h Y z k-d by grind)
      grind
  rw [← ord]
  unfold coeff larger
  split <;> grind

theorem raised (B h Y z k a : K) : a ≤ coeff B h Y z k a := by
  unfold coeff larger
  split <;> grind

theorem zero (pb : 0 < B) (h Y z k a : K) : -k ≤ R B h Y z k a 0 z :=
  ((least pb h Y z k a (coeff B h Y z k a)).mp (by grind)).2

/-- The residual corresponding to the second candidate coefficient. -/
theorem alternative (pb : 0 < B) (h Y z k t w : K) :
    base B h Y (threshold B h Y z k) t w = alt B h Y z k t w := by
  have e₁ : threshold B h Y z k*B=Y*z-h-k := Field.div_mul_cancel (by grind)
  have e₂ : t/B*B=t := Field.div_mul_cancel (by grind)
  have e₃ : (t-B)/B*B=t-B := Field.div_mul_cancel (by grind)
  have e₄ := congrArg (fun u => u*(B-t)) e₁
  have e₅ := congrArg (fun u => u*h) e₂
  have e₆ := congrArg (fun u => u*(k-Y*z)) e₃
  apply cancel pb
  unfold base alt
  grind

theorem left (pb : 0 < B) (le : t ≤ B) (h Y z k a w : K) :
    R B h Y z k a t w = larger (base B h Y a t w) (alt B h Y z k t w) := by
  rw [← alternative pb]
  have nn : 0 ≤ B-t := by grind
  unfold R coeff larger base
  split
  · rename_i ord
    have := OrderedRing.mul_le_mul_of_nonneg_left ord nn
    split <;> grind
  · rename_i ord
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (show threshold B h Y z k ≤ a by grind) nn
    split <;> grind

theorem right (pb : 0 < B) (le : B ≤ t) (h Y z k a w : K) :
    R B h Y z k a t w = smaller (base B h Y a t w) (alt B h Y z k t w) := by
  rw [← alternative pb]
  have nn : 0 ≤ t-B := by grind
  unfold R coeff larger smaller base
  split
  · rename_i ord
    have := OrderedRing.mul_le_mul_of_nonneg_left ord nn
    split <;> grind
  · rename_i ord
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (show threshold B h Y z k ≤ a by grind) nn
    split <;> grind

theorem form (pb : 0 < B) (h Y z k a t w : K) :
    R B h Y z k a t w = piece B h Y z k a t w := by
  unfold piece
  split
  · exact left pb (by assumption) h Y z k a w
  · exact right pb (by grind) h Y z k a w

/-- Clipping raises the intercept exactly to the requested floor if needed. -/
theorem intercept (pb : 0 < B) (h Y z k a : K) :
    R B h Y z k a 0 z = larger (base B h Y a 0 z) (-k) := by
  rw [left pb (show 0 ≤ B by grind),← alternative pb]
  have eq : threshold B h Y z k*B=Y*z-h-k := Field.div_mul_cancel (by grind)
  have id : base B h Y (threshold B h Y z k) 0 z = -k := by unfold base; grind
  rw [id]

/-- At the pivot B both formulas and the unclipped residual agree. -/
theorem pivot (pb : 0 < B) (h Y z k a w : K) :
    R B h Y z k a B w = h-Y*w ∧
    base B h Y a B w = h-Y*w ∧ alt B h Y z k B w = h-Y*w := by
  rw [← alternative pb]
  unfold R base
  grind

/-- For convex W on [0,B] this gives a chord bound from the endpoint
floor and the unchanged value at B. All denominators have been cleared. -/
theorem chord (pb : 0 < B) (le : t ≤ B) (py : 0 ≤ Y) {endval : K}
    (convex : B*w ≤ (B-t)*z+t*endval) (h k a : K) :
    (B-t)*(-k)+t*(h-Y*endval) ≤ B*R B h Y z k a t w := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left convex py
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (zero pb h Y z k a)
    (show 0 ≤ B-t by grind)
  unfold R base at h₂ ⊢
  grind

#print axioms square_weight
#print axioms least
#print axioms raised
#print axioms zero
#print axioms alternative
#print axioms left
#print axioms right
#print axioms form
#print axioms intercept
#print axioms pivot
#print axioms chord

/-- The original one-row specialization with h=2f−s and Y=f²/A. -/
theorem row (pa : 0 < A) (pb : 0 < B) {f : K} (pf : 0 ≤ f)
    (s k a : K) (W : K → K) :
    let h := 2*f-s
    let Y := (f*f)/A
    let d := larger a ((Y*W 0-h-k)/B)
    let r := fun t => h-Y*W t+d*(B-t)
    0 ≤ Y ∧ -k ≤ r 0 ∧
    (∀ t, t ≤ B → r t = larger (base B h Y a t (W t)) (alt B h Y (W 0) k t (W t))) ∧
    (∀ t, B ≤ t → r t = smaller (base B h Y a t (W t)) (alt B h Y (W 0) k t (W t))) := by
  exact ⟨square_weight pa pf,zero pb (2*f-s) (f*f/A) (W 0) k a,
    fun t ht => left pb ht (2*f-s) (f*f/A) (W 0) k a (W t),
    fun t ht => right pb ht (2*f-s) (f*f/A) (W 0) k a (W t)⟩

#print axioms row
end Clip
