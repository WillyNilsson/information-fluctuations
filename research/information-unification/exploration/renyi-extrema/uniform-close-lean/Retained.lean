import Compress
open Lean.Grind
namespace UniformShift.Compressed
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

/-- First-row data, including the tangent parameter and the count scale. -/
structure Rows (I K : Type) where
  q : I → Column I K
  D : I → K
  α : I → K
  c : K

structure Pressures (d : Data I K) (w : Rows I K) : Prop where
  scale : 0 < w.c ∧ w.c*d.k=d.B
  row : ∀ i ∈ d.M, 0 < w.D i ∧ Secants d (w.q i) ∧ (w.q i).law d=d.p i*w.D i

def Bound (d : Data I K) (w : Rows I K) (F : I → I → K) : Prop :=
  ∀ i ∈ d.M, ∀ j ∈ d.M, w.α i*w.α i*d.X i*(w.q i).ker d j ≤
    w.c*w.D i*(F i j-(2-2*w.α i))

def pair (M : List I) (μ : I → K) (F : I → I → K) := E M μ (fun i => E M μ (F i))
def error (d : Data I K) (w : Rows I K) (i : I) := w.α i*d.p i*d.X i-w.c
def squareSum (d : Data I K) (w : Rows I K) :=
  E d.M (fun _ => 1) (fun i => error d w i*error d w i)

variable {d : Data I K} {w : Rows I K} {F : I → I → K}

/-- Average the cross-multiplied majorization before using the price bound. -/
theorem row_bound (a : Balanced d) (bad : d.b ≤ d.gain) (h : Pressures d w)
    (test : Bound d w F) {i : I} (hi : i ∈ d.M) :
    w.α i*w.α i*d.p i*d.X i ≤ w.c*(E d.M d.π (F i)-(2-2*w.α i)) := by
  obtain ⟨wt,norm⟩ := tilt a (reached a bad).1
  obtain ⟨pd,s,eq⟩ := h.row i hi
  have cmp : E d.M d.π (fun j => 0+(w.α i*w.α i*d.X i)*(w.q i).ker d j)
      ≤ E d.M d.π (fun j => -(w.c*w.D i*(2-2*w.α i))+(w.c*w.D i)*F i j) := by
    apply mean_le wt
    intro j hj
    have := test i hi j hj
    grind
  rw [one,one,norm] at cmp
  have p := price_bound a bad s
  rw [eq] at p
  have nx : 0 ≤ d.X i := by unfold Data.X; have := a.row i hi; grind
  have := OrderedRing.mul_le_mul_of_nonneg_left p
    (OrderedRing.mul_nonneg (sq (w.α i)) nx)
  apply le_cancel pd
  grind

/-- The diagonal remainder takes a simple form because each retained
column has just one high row. -/
theorem row_square (a : Balanced d) (bad : d.b ≤ d.gain) (h : Pressures d w)
    (test : Bound d w F) {i : I} (hi : i ∈ d.M) :
    error d w i * error d w i + 2*w.c*(d.p i*d.X i) ≤
      w.c*w.c + w.c*(d.p i*d.X i)*E d.M d.π (F i) := by
  have nx : 0 ≤ d.X i := by unfold Data.X; have := a.row i hi; grind
  have := OrderedRing.mul_le_mul_of_nonneg_left (row_bound a bad h test hi)
    (OrderedRing.mul_nonneg (a.row i hi).1 nx)
  unfold error
  grind

theorem sum_square (a : Balanced d) (bad : d.b ≤ d.gain) (h : Pressures d w)
    (test : Bound d w F) :
    squareSum d w + 2*w.c*d.v ≤ w.c*d.B + w.c*d.v*pair d.M d.π F := by
  let f := fun i => E d.M d.π (F i)
  have aux (M : List I) (sub : ∀ i ∈ M, i ∈ d.M) :
      E M (fun _ => 1) (fun i => error d w i*error d w i) + 2*w.c*E M d.p d.X ≤
        w.c*w.c*mass M (fun _ => (1:K)) + w.c*E M d.p (fun i => d.X i*f i) := by
    induction M with
    | nil => simp [E,mass]; grind
    | cons i M ih =>
      have h₁ := ih (fun j hj => sub j (by simp [hj]))
      have h₂ := row_square a bad h test (sub i (by simp))
      simp only [mass,E,List.map_cons,List.sum_cons,f] at h₁ h₂ ⊢
      grind
  have cmp : squareSum d w + 2*w.c*d.v ≤ w.c*w.c*d.k +
      w.c*E d.M d.p (fun i => d.X i*f i) := aux d.M (fun _ hi => hi)
  have ch : d.v*pair d.M d.π F=E d.M d.p (fun i => d.X i*f i) :=
    change (reached a bad).1 f
  rw [← ch] at cmp
  have := congrArg (fun y => w.c*y) h.scale.2
  grind

/-- Count obstruction to any strict pair comparison. -/
theorem necessary (a : Balanced d) (bad : d.b ≤ d.gain) (h : Pressures d w)
    (test : Bound d w F) : 1 ≤ pair d.M d.π F := by
  have ps : 0 ≤ squareSum d w := nonneg (rs:=d.M) (p:=fun _ => 1)
    (f:=fun i => error d w i*error d w i) (by intros; grind) (fun _ _ => sq _)
  have := sum_square a bad h test
  obtain ⟨pv,ge,_⟩ := reached a bad
  have pc := h.scale.1
  have := OrderedRing.mul_le_mul_of_nonneg_left ge (show 0 ≤ w.c by grind)
  apply le_cancel (OrderedRing.mul_pos pc pv)
  grind

#print axioms row_bound
#print axioms row_square
#print axioms sum_square
#print axioms necessary
end UniformShift.Compressed

