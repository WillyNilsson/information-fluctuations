import Std
open Lean.Grind
namespace Saturation
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {J : Type}

def total (js : List J) (f : J → K) := (js.map f).sum

theorem lin (js : List J) (f g : J → K) (a b : K) :
    total js (fun j => a*f j + b*g j) = a*total js f + b*total js g := by
  induction js with
  | nil => simp [total]; grind
  | cons j js ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    grind

theorem scale (js : List J) (f : J → K) (a : K) :
    total js (fun j => a*f j) = a*total js f := by
  induction js with
  | nil => simp [total]; grind
  | cons j js ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    grind

theorem plus (js : List J) (f g : J → K) :
    total js (fun j => f j + g j) = total js f + total js g := by
  simpa only [Semiring.one_mul] using lin js f g 1 1

theorem minus (js : List J) (f g : J → K) :
    total js (fun j => f j - g j) = total js f - total js g := by
  induction js with
  | nil => simp [total]; grind
  | cons j js ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    grind

theorem nonneg {js : List J} {f : J → K} (p : ∀ j ∈ js, 0 ≤ f j) :
    0 ≤ total js f := by
  induction js with
  | nil => simp [total]
  | cons j js ih =>
    have h := ih (fun i hi => p i (by simp [hi]))
    have hj := p j (by simp)
    simp only [total,List.map_cons,List.sum_cons] at h ⊢
    grind

theorem mono {js : List J} {f g : J → K} (p : ∀ j ∈ js, f j ≤ g j) :
    total js f ≤ total js g := by
  have h := nonneg (js:=js) (f:=fun i => g i - f i) (by intro i hi; have := p i hi; grind)
  rw [minus] at h
  grind

theorem bound_member {js : List J} {f : J → K} (p : ∀ j ∈ js, 0 ≤ f j) {j : J}
    (hj : j ∈ js) : f j ≤ total js f := by
  induction js with
  | nil => simp at hj
  | cons i js ih =>
    have h := nonneg (js:=js) (f:=f) (fun k hk => p k (by simp [hk]))
    have hi := p i (by simp)
    have eq : total (i::js) f = f i+total js f := by simp [total]
    rcases List.mem_cons.mp hj with rfl | hj
    · grind
    · have h' := ih (fun k hk => p k (by simp [hk])) hj
      grind

theorem cancel_positive {x a b : K} (hx : 0 < x) (h : x*a ≤ x*b) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos hx (show 0 < a-b by grind)
  grind

end Saturation
