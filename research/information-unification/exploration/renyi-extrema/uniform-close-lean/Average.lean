import Retained
open Lean.Grind
namespace UniformShift.Compressed
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

def sym (F : I → I → K) (i j : I) := F i j+F j i
def target (g P z : I → K) (i j : I) := 1+g i*(P j-1)-z i*z j

theorem lin (M : List I) (μ f g : I → K) (a b : K) :
    E M μ (fun i => a*f i+b*g i)=a*E M μ f+b*E M μ g := by
  induction M with
  | nil => simp [E]; grind
  | cons i M ih =>
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    grind

theorem exchange (M N : List I) (μ : I → K) (F : I → I → K) :
    E M μ (fun i => E N μ (F i))=E N μ (fun j => E M μ (fun i => F i j)) := by
  induction M with
  | nil =>
    simp only [E,List.map_nil,List.sum_nil]
    induction N with
    | nil => simp
    | cons j N ih => simp only [List.map_cons,List.sum_cons]; grind
  | cons i M ih =>
    have step := lin N μ (F i) (fun j => E M μ (fun t => F t j)) (μ i) 1
    simp only [Semiring.one_mul,E,List.map_cons,List.sum_cons] at step ih ⊢
    grind

theorem symmetric (M : List I) (μ : I → K) (F : I → I → K) :
    pair M μ (sym F)=2*pair M μ F := by
  have swap := exchange M M μ F
  have twice := lin M μ (fun i => E M μ (F i)) (fun i => E M μ (fun j => F j i)) 1 1
  simp only [Semiring.one_mul] at twice
  have inn : (fun i => E M μ (sym F i)) =
      (fun i => E M μ (F i)+E M μ (fun j => F j i)) := by
    funext i
    have := lin M μ (F i) (fun j => F j i) 1 1
    simp only [Semiring.one_mul] at this
    exact this
  unfold pair
  rw [inn,twice]
  grind

variable {M : List I} {μ g P : I → K}

theorem target_identity (norm : mass M μ=1) (g P z : I → K) :
    pair M μ (target g P z)=1+E M μ g*(E M μ P-1)-E M μ z*E M μ z := by
  have inn : (fun i => E M μ (target g P z i))=
      (fun i => 1+(E M μ P-1)*g i+(-E M μ z)*z i) := by
    funext i
    have eq : target g P z i=fun j => (1-g i)+g i*P j+(-z i)*z j := by
      funext j
      unfold target
      grind
    rw [eq,affine,norm]
    grind
  unfold pair
  rw [inn,affine,norm]
  grind

theorem target_bound (wt : ∀ i ∈ M, 0 ≤ μ i) (norm : mass M μ=1)
    (ng : ∀ i ∈ M, 0 ≤ g i) (cap : E M μ P ≤ 1) (z : I → K) :
    pair M μ (sym (target g P z)) ≤ 2 := by
  have := OrderedRing.mul_nonneg (nonneg wt ng) (show 0 ≤ 1-E M μ P by grind)
  have := sq (E M μ z)
  rw [symmetric,target_identity norm]
  grind

variable {F H : I → I → K} {z : I → K}

theorem stage_le (wt : ∀ i ∈ M, 0 ≤ μ i) (norm : mass M μ=1)
    (ng : ∀ i ∈ M, 0 ≤ g i) (cap : E M μ P ≤ 1)
    (test : ∀ i ∈ M, ∀ j ∈ M, sym F i j ≤ sym (target g P z) i j) :
    pair M μ F ≤ 1 := by
  have cmp : pair M μ (sym F) ≤ pair M μ (sym (target g P z)) :=
    mean_le (f:=fun i => E M μ (sym F i)) (g:=fun i => E M μ (sym (target g P z) i))
      wt (fun i hi => mean_le wt (test i hi))
  rw [symmetric] at cmp
  have := target_bound wt norm ng cap z
  grind

theorem stage_lt (wt : ∀ i ∈ M, 0 ≤ μ i) (norm : mass M μ=1)
    (ng : ∀ i ∈ M, 0 ≤ g i) (cap : E M μ P ≤ 1)
    (test : ∀ i ∈ M, ∀ j ∈ M, sym F i j < sym (target g P z) i j) :
    pair M μ F < 1 := by
  have cmp : pair M μ (sym F) < pair M μ (sym (target g P z)) :=
    mean_lt (f:=fun i => E M μ (sym F i)) (g:=fun i => E M μ (sym (target g P z) i))
      wt norm (fun i hi => mean_lt wt norm (test i hi))
  rw [symmetric] at cmp
  have := target_bound wt norm ng cap z
  grind

theorem blend_lt {l r : K} (nl : 0 ≤ l) (pr : 0 < r) (one : l+r=1)
    (lo : pair M μ F ≤ 1) (hi : pair M μ H < 1) :
    pair M μ (fun i j => l*F i j+r*H i j) < 1 := by
  have inn : (fun i => E M μ (fun j => l*F i j+r*H i j))=
      (fun i => l*E M μ (F i)+r*E M μ (H i)) := by
    funext i
    exact lin M μ (F i) (H i) l r
  have := OrderedRing.mul_le_mul_of_nonneg_left lo nl
  have := OrderedRing.mul_pos pr (show 0 < 1-pair M μ H by grind)
  unfold pair at *
  rw [inn,lin]
  grind

#print axioms symmetric
#print axioms target_identity
#print axioms target_bound
#print axioms stage_le
#print axioms stage_lt
#print axioms blend_lt
end UniformShift.Compressed

