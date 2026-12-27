import Endpoints
open Lean.Grind
namespace Saturation
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {J A I : Type}

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
private theorem refine_grid {f g : K → K → Prop} (local_step : ∀ l r, f l r → g l r)
    {l : K} {rs : List K} (h : grid f l rs) : grid g l rs := by
  induction rs generalizing l with
  | nil => exact h
  | cons r rs ih =>
    simp only [grid] at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.1,local_step _ _ h.2.2.2.1,ih h.2.2.2.2⟩

namespace Table
variable (s : Table J A K)

/-- Evidence at a high grid node includes the true branch coordinate,
a value identity and either two outward box bounds or the tail test. -/
def node (P : J → K) (j : J) (c : K) :=
  ∃ z, s.g j c = priced (P j) z c ∧ High (P j) z c (s.upper j c)

def checkCell (P : J → K) (j : J) (l r : K) :=
  s.node P j l ∧ s.node P j r ∧
  ∃ t, s.upper j l+s.mu t*(1-l)+s.others j t ≤ s.T ∧
       s.upper j r+s.mu t*(1-r)+s.others j t ≤ s.T

structure Checks (P : J → K) : Prop where
  zero : ∀ j ∈ s.cols, s.g j 0 = 0
  convex : ∀ j ∈ s.cols, Convex01 (s.g j)
  trivial : ∀ t, ∀ j ∈ s.cols, 0 ≤ s.D t j
  all_low : ∃ t, s.mu t+total s.cols (s.D t) ≤ s.T
  high : ∀ j ∈ s.cols, grid (s.checkCell P j) 0 s.cuts

variable {s : Table J A K} {P : J → K}
theorem validated (pass : s.Checks P) : s.Valid := by
  refine ⟨pass.zero,pass.convex,pass.trivial,pass.all_low,?_⟩
  intro j hj
  refine refine_grid ?_ (pass.high j hj)
  intro l r e
  obtain ⟨⟨zl,gl,hl⟩,⟨zr,gr,hr⟩,t,left,right⟩ := e
  exact ⟨by rw [gl]; exact hl.bound,by rw [gr]; exact hr.bound,t,left,right⟩

/-- The multiplier q is sqrt(scale), so q = 1/v in the note. -/
def z (q : J → K) (r : I → J → K) (i : I) (j : J) := q j * (r i j - 1)
def c (q : J → K) (r : I → J → K) (φ : K → K) (i : I) (j : J) := q j*q j*φ (r i j)

theorem centered {rows : List I} {p : I → K} {r : I → J → K} (q : J → K) {j : J}
    (mass : total rows p = 1) (balance : total rows (fun i => p i * r i j) = 1) :
    total rows (fun i => p i*z q r i j) = 0 := by
  have eq : (fun i => p i*z q r i j) =
      (fun i => q j*(p i*r i j)-q j*p i) := by
    funext i
    unfold z
    grind
  rw [eq,minus,scale,scale,balance,mass]
  grind

/-- The original ratio objective is bounded for every finite balanced
saturated law with valid high node and low tangent/cap certificates. -/
theorem profile_bound (pass : s.Checks P)
    (rows : List I) (p : I → K) (q : J → K) (r : I → J → K) (φ : K → K)
    (weights : ∀ i ∈ rows, 0 ≤ p i) (mass : total rows p = 1)
    (balance : ∀ j ∈ s.cols, total rows (fun i => p i * r i j) = 1)
    (costs : ∀ i ∈ rows, ∀ j ∈ s.cols, 0 ≤ c q r φ i j)
    (saturated : ∀ i ∈ rows, total s.cols (c q r φ i) = 1)
    (branch : ∀ i ∈ rows, ∀ j ∈ s.cols, 0 < z q r i j →
       priced (P j) (z q r i j) (c q r φ i j) = s.g j (c q r φ i j))
    (bounds : ∀ i ∈ rows, ∀ j ∈ s.cols, z q r i j ≤ 0 →
       ∀ t, Low (P j) (-(z q r i j)) (c q r φ i j) (s.mu t) (s.D t j)) :
    total rows (fun i => p i * total s.cols
      (fun j => q j*q j*((r i j-1)*(r i j-1)-2*φ (r i j)))) ≤ s.T := by
  have each : ∀ i ∈ rows, s.Row P (z q r i) (c q r φ i) := by
    intro i hi
    refine ⟨costs i hi,saturated i hi,branch i hi,?_⟩
    intro j hj neg t
    have h := (bounds i hi j hj neg t).bound
    rw [show -(-(z q r i j)) = z q r i j by grind] at h
    exact h
  have h := law_bound (validated pass) rows p P (z q r) (c q r φ) weights mass
    (fun j hj => centered q mass (balance j hj)) each
  have eq : (fun i j => raw (z q r i j) (c q r φ i j)) =
      (fun i j => q j*q j*((r i j-1)*(r i j-1)-2*φ (r i j))) := by
    funext i j
    unfold raw z c
    grind
  have eq' (i : I) := congrFun eq i
  simp only [eq'] at h
  exact h

#print axioms validated
#print axioms centered
#print axioms profile_bound
end Table
end Saturation
