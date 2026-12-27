import Scalar
open Lean.Grind
namespace Dimension
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {φ h E : K → K} {H a w b t κ V W : K}

/-- Choose the new rare scale and atom probability as the two reciprocals.
This works for any finite target V, even if the old optimum is unattained. -/
theorem improving_parameters (s : Inputs φ h E t κ) (V : K) :
    ∃ H b, Parameters φ H (1/φ H) (1/H) b ∧
      V < newValue h H (1/φ H) (1/H) V := by
  have bound : ∃ U, 0 ≤ U ∧ V ≤ U := by
    rcases (Std.le_total : 0 ≤ V ∨ V ≤ 0) with l | r
    · exact ⟨V,l,Std.le_refl _⟩
    · exact ⟨0,Std.le_refl _,r⟩
  obtain ⟨U,hu,hv⟩ := bound
  obtain ⟨H,hH,low,big⟩ := large_point s (show 0 ≤ 2*(U+1) by grind)
  obtain ⟨ha,ha',ha''⟩ := reciprocal (show 1 < φ H by grind)
  obtain ⟨hw,hw',hw''⟩ := reciprocal hH
  obtain ⟨b,hb⟩ := s.roots (1-1/φ H) (by grind)
  have z : Parameters φ H (1/φ H) (1/H) b :=
    ⟨hH,⟨ha,ha'⟩,⟨hw,hw'⟩,hb,ha'',hw'',s.phi0,s.phi1⟩
  refine ⟨H,b,z,(improves_iff h V z).2 ?_⟩
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hv (show 0 ≤ φ H+H-1 by grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left low hu
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left s.h0 (show 0 ≤ H-1 by grind)
  unfold threshold
  grind

/-- Only approximation from below and a next-dimension upper bound are
needed to pass the construction through a supremum. -/
def Approaches (P : Profile K → Prop) (h : K → K) (V : K) :=
  ∀ v, v < V → ∃ M, P M ∧ v < M.gain h

def Upper (P : Profile K → Prop) (h : K → K) (W : K) :=
  ∀ M, P M → M.gain h ≤ W

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem attained {P : Profile K → Prop} {M : Profile K}
    (m : P M) (val : M.gain h = V) : Approaches P h V := by
  intro v hv
  exact ⟨M,m,by rw [val]; exact hv⟩

private theorem close_enough {v : K} (z : Parameters φ H a w b)
    (step : W < newValue h H a w V)
    (close : V-(newValue h H a w V-W) < v) :
    W < newValue h H a w v := by
  obtain ⟨hp,hq⟩ := z.prob
  obtain ⟨hr,hs⟩ := z.rare
  have hi := OrderedRing.mul_pos (show 0 < 1-w by grind) (show 0 < 1-a by grind)
  have lg := OrderedRing.mul_pos (show 0 < 1-w by grind) hr
  have small : 0 < 1-(1-w)*(1-a) := by grind
  have h₁ := OrderedRing.mul_pos small (show 0 < newValue h H a w V-W by grind)
  have h₂ := OrderedRing.mul_pos hi (show 0 < v-V+(newValue h H a w V-W) by grind)
  unfold newValue at *
  grind

theorem transfer {P Q : Profile K → Prop} (z : Parameters φ H a w b)
    (old : Approaches P h V) (next : Upper Q h W)
    (step : ∀ M, P M → Q (M.extend H a w b) ∧
      (M.extend H a w b).gain h = newValue h H a w (M.gain h)) :
    newValue h H a w V ≤ W := by
  apply Classical.byContradiction
  intro hn
  have small : W < newValue h H a w V := by grind
  obtain ⟨M,hM,near⟩ := old (V-(newValue h H a w V-W)) (by grind)
  obtain ⟨q,he⟩ := step M hM
  have hu := next _ q
  rw [he] at hu
  have := close_enough z small near
  grind

def Exact (φ : K → K) (d : Nat) (M : Profile K) := M.ExactAt φ d
def Relaxed (φ : K → K) (k : Nat) (M : Profile K) := M.RelaxedAt φ k

theorem exact_bound {d : Nat} (z : Parameters φ H a w b) (h1 : h 1 = 0)
    (old : Approaches (Exact φ d) h V) (next : Upper (Exact φ (d+1)) h W) :
    newValue h H a w V ≤ W :=
  transfer z old next (fun _ m =>
    ⟨Profile.extend_exact m z,Profile.extend_gain _ h1 (show Profile.ExactAt _ _ _ from m).1⟩)

theorem relaxed_bound {k : Nat} (z : Parameters φ H a w b) (h1 : h 1 = 0)
    (old : Approaches (Relaxed φ k) h V) (next : Upper (Relaxed φ (k+1)) h W) :
    newValue h H a w V ≤ W :=
  transfer z old next (fun _ m =>
    ⟨Profile.extend_relaxed m z,Profile.extend_gain _ h1 (show Profile.RelaxedAt _ _ _ from m).1⟩)

theorem exact_strict {d : Nat} (s : Inputs φ h E t κ)
    (old : Approaches (Exact φ d) h V) (next : Upper (Exact φ (d+1)) h W) :
    V < W := by
  obtain ⟨H,b,z,strict⟩ := improving_parameters s V
  have := exact_bound z s.h1 old next
  grind

theorem relaxed_strict {k : Nat} (s : Inputs φ h E t κ)
    (old : Approaches (Relaxed φ k) h V) (next : Upper (Relaxed φ (k+1)) h W) :
    V < W := by
  obtain ⟨H,b,z,strict⟩ := improving_parameters s V
  have := relaxed_bound z s.h1 old next
  grind

def slope (t κ v : K) := κ + (κ*t*v)/2

theorem slope_strict {d : Nat} (s : Inputs φ h E t κ)
    (old : Approaches (Exact φ d) h V) (next : Upper (Exact φ (d+1)) h W) :
    slope t κ V < slope t κ W := by
  have ht := s.positive
  have hk : 0 < κ := by rw [s.norm]; exact OrderedRing.mul_pos ht (by grind)
  have higher := exact_strict s old next
  have diff := OrderedRing.mul_pos (OrderedRing.mul_pos hk ht) (show 0 < W-V by grind)
  have left : κ*t*V/2*2 = κ*t*V := Field.div_mul_cancel (by grind)
  have right : κ*t*W/2*2 = κ*t*W := Field.div_mul_cancel (by grind)
  unfold slope
  grind

#print axioms improving_parameters
#print axioms attained
#print axioms transfer
#print axioms exact_bound
#print axioms relaxed_bound
#print axioms exact_strict
#print axioms relaxed_strict
#print axioms slope_strict
end Dimension
