import Output
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I R : Type}
variable {rs : List R} {cs : List I} {p : R → K} {q : I → K}
  {W : R → I → K} {φ : K → K} {C : K}

def ratios (W : R → I → K) (q : I → K) := fun i j => W i j/q j
def scaled (q : I → K) (C : K) := fun j => q j/C

/-- Finite active channel data with common row divergence C.
For Shannon capacity the external analytic input is the usual
optimal-prior row condition with φ(t) = t log t - t + 1. -/
structure Channel (rs : List R) (cs : List I) (p : R → K) (q : I → K)
    (W : R → I → K) (φ : K → K) (C : K) : Prop where
  active : ∀ i ∈ rs, 0 < p i
  observed : ∀ j ∈ cs, 0 < q j
  nn : ∀ i ∈ rs, ∀ j ∈ cs, 0 ≤ W i j
  prior : dot rs p (fun _ => 1) = 1
  norm : ∀ i ∈ rs, dot cs (W i) (fun _ => 1) = 1
  output : ∀ j ∈ cs, dot rs p (fun i => W i j) = q j
  cap : 0 < C
  kl : ∀ i ∈ rs, dot cs q (fun j => φ (ratios W q i j)) = C

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scaleRight (xs : List I) (x y : I → K) (t : K) :
    dot xs x y * t = dot xs x (fun i => y i*t) := by
  induction xs with
  | nil => simp [dot]; grind
  | cons i xs ih => rw [cons,cons]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem byCap (cs : List I) (q f : I → K) (h : C ≠ 0) :
    dot cs (scaled q C) f * C = dot cs q f := by
  induction cs with
  | nil => simp [dot]; grind
  | cons j cs ih =>
    rw [cons,cons]
    have e : scaled q C j*C = q j := Field.div_mul_cancel h
    grind

theorem rightCancel {x y t : K} (h : 0 < t) (e : x*t = y*t) : x = y := by
  have inv : t * t⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have := congrArg (fun a => a*t⁻¹) e
  grind

theorem prob (ch : Channel rs cs p q W φ C) :
    Stochastic rs cs q (ratios W q) := by
  constructor
  · have e := link rs cs p (fun _ => 1) W
    have e₁ : dot rs p (fun i => dot cs (fun _ => 1) (W i)) = 1 := by
      calc
        _ = dot rs p (fun _ => 1) := by
          apply replaceOn (fun _ _ => rfl)
          intro i hi
          rw [swap _ (fun _ => 1), ch.norm i hi]
        _ = 1 := ch.prior
    rw [e] at e₁
    rw [swap cs q]
    exact (replaceOn (fun _ _ => rfl) (fun j hj => (ch.output j hj).symm)).trans e₁
  · intro i hi
    rw [← ch.norm i hi]
    have e (j : I) (hj : j ∈ cs) : q j * ratios W q i j = W i j * 1 := by
      have := ch.observed j hj
      have : ratios W q i j * q j = W i j := Field.div_mul_cancel (by grind)
      grind
    unfold dot
    rw [List.map_congr_left e]

theorem normalize (ch : Channel rs cs p q W φ C) :
    Balanced rs cs p (scaled q C) (ratios W q) φ := by
  have cp := ch.cap
  refine ⟨ch.active,fun j hj => divpos (ch.observed j hj) cp,?_,ch.prior,?_,?_⟩
  · intro i hi j hj
    have nn := ch.nn i hi j hj
    have qp := ch.observed j hj
    have e : ratios W q i j * q j = W i j := Field.div_mul_cancel (by grind)
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos (show 0 < -ratios W q i j by grind) qp
    grind
  · intro j hj
    have qp := ch.observed j hj
    apply rightCancel qp
    rw [scaleRight,Semiring.one_mul]
    have h (i : R) (_ : i ∈ rs) : ratios W q i j * q j = W i j :=
      Field.div_mul_cancel (by grind)
    exact (replaceOn (fun _ _ => rfl) h).trans (ch.output j hj)
  · intro i hi
    apply rightCancel cp
    rw [byCap cs q _ (by grind),Semiring.one_mul]
    exact ch.kl i hi

#print axioms scaleRight
#print axioms byCap
#print axioms rightCancel
#print axioms prob
#print axioms normalize

end SparseLaw
