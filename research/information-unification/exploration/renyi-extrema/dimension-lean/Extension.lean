import Profiles
open Lean.Grind
namespace Dimension
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

structure Parameters (φ : K → K) (H a w b : K) : Prop where
  high : 1 < H
  rare : 0 < a ∧ a < 1
  prob : 0 < w ∧ w < 1
  root : b*b = 1-a
  unit : a*φ H = 1
  atom : w*H = 1
  phi0 : φ 0 = 1
  phi1 : φ 1 = 0

def newValue (h : K → K) (H a w V : K) :=
  (1-w)*(1-a)*V + a*(w*h H + (1-w)*h 0)

namespace Profile
variable {M : Profile K} {tight : Prop} {φ h : K → K} {H a w b : K}

theorem extend_valid (v : M.Valid φ tight) (z : Parameters φ H a w b) :
    (M.extend H a w b).Valid φ tight := by
  have hw : 0 < 1-w := by have := z.prob.2; grind
  have ha : 0 < 1-a := by have := z.rare.2; grind
  constructor
  · apply test_front
    · exact z.prob.1
    · exact fun i hi => OrderedRing.mul_pos hw (v.positive i hi)
  · apply test_front
    · exact z.rare.1
    · exact fun j hj => OrderedRing.mul_pos ha (v.scales j hj)
  · apply test_front
    · apply test_front
      · change 0 ≤ H
        have := z.high
        grind
      · intro j _
        change (0:K) ≤ 1
        grind
    · intro i hi
      apply test_front
      · exact Std.le_refl _
      · exact v.ratios i hi
  · rw [split]
    change w + total M.rows (fun i => (1-w)*M.p i) = 1
    rw [smul,v.mass]
    grind
  · apply test_front
    · rw [split]
      change w*H + total M.rows (fun i => ((1-w)*M.p i)*0) = 1
      simp only [Semiring.mul_zero,zeros,z.atom,Semiring.add_zero]
    · intro j hj
      rw [split]
      change w*1 + total M.rows (fun i => ((1-w)*M.p i)*M.r i j) = 1
      simp only [Semiring.mul_assoc]
      rw [smul,v.balance j hj]
      grind
  · intro l hl
    rw [split]
    change w*0 + total M.rows (fun i => ((1-w)*M.p i)*(b*M.u i l)) = 0
    have eq : (fun i => ((1-w)*M.p i)*(b*M.u i l)) =
        (fun i => ((1-w)*b)*(M.p i*M.u i l)) := by funext i; grind
    rw [eq,smul,v.centered l hl]
    grind
  · apply test_front
    · rw [cost_new _ _ _ _ _ z.phi1 z.unit]
      exact ⟨Std.le_refl _, fun _ => rfl⟩
    · intro i hi
      rw [cost_old _ _ _ _ _ z.phi0 z.root]
      obtain ⟨h₁,h₂⟩ := v.budget i hi
      constructor
      · have := OrderedRing.mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-a by grind)
        grind
      · intro ht
        rw [h₂ ht]
        grind

theorem extend_gain (b : K) (h1 : h 1 = 0) (v : M.Valid φ tight) :
    (M.extend H a w b).gain h = newValue h H a w (M.gain h) := by
  unfold gain
  rw [split,rare_new _ _ _ _ _ h1]
  simp only [rare_old]
  have eq : (fun i => ((1-w)*M.p i)*(a*h 0 + (1-a)*M.rare h i)) =
      (fun i => ((1-w)*a*h 0)*M.p i + ((1-w)*(1-a))*(M.p i*M.rare h i)) := by
    funext i
    grind
  change w * (a*h H) +
    total M.rows (fun i => ((1-w)*M.p i)*(a*h 0 + (1-a)*M.rare h i)) = _
  rw [eq,lin M.rows M.p (fun i => M.p i*M.rare h i) _ _,v.mass]
  unfold newValue
  grind

theorem extend_exact {d : Nat} (v : M.ExactAt φ d) (z : Parameters φ H a w b) :
    (M.extend H a w b).ExactAt φ (d+1) := by
  obtain ⟨h₁,h₂,h₃⟩ := v
  obtain ⟨s₁,s₂,s₃⟩ := M.sizes H a w b
  exact ⟨extend_valid h₁ z,by omega,by omega⟩

theorem extend_relaxed {k : Nat} (v : M.RelaxedAt φ k) (z : Parameters φ H a w b) :
    (M.extend H a w b).RelaxedAt φ (k+1) := by
  obtain ⟨h₁,h₂,h₃⟩ := v
  obtain ⟨_,s₂,s₃⟩ := M.sizes H a w b
  exact ⟨extend_valid h₁ z,by omega,by omega⟩

#print axioms extend_valid
#print axioms extend_exact
#print axioms extend_relaxed
#print axioms extend_gain
end Profile
end Dimension
