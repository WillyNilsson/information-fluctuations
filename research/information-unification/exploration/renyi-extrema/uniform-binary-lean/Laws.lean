import Powers
open Lean.Grind
namespace BinaryUpper

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- A positive finite law, allowing repeated support values. -/
structure Atom (K : Type) where
  w : K
  x : K

def total (r : List (Atom K)) (g : K → K) : K := (r.map (fun i => i.w*g i.x)).sum

def Positive (r : List (Atom K)) : Prop := ∀ i ∈ r, 0 < i.w
def Supported (r : List (Atom K)) (a b : K) : Prop := ∀ i ∈ r, i.x = a ∨ i.x = b

/-- The factor 2 clears the equal target probabilities, and a+b=2. -/
structure Base (r : List (Atom K)) (a b L : K) : Prop where
  ha : 0 < a
  hab : a < b
  hb : b < L
  midpoint : a+b = 2
  positive : Positive r
  domain : ∀ i ∈ r, 0 ≤ i.x ∧ i.x ≤ L
  mass : total r (fun _ => 1) = 1
  mean : total r id = 1

variable {a b L : K} {φ ξ f : Jet K} {r : List (Atom K)}

theorem total_le {g j : K → K} (p : Positive r) (le : ∀ i ∈ r, g i.x ≤ j i.x) :
    total r g ≤ total r j ∧
    (total r g = total r j → ∀ i ∈ r, g i.x = j i.x) := by
  induction r with
  | nil => simp [total]
  | cons i r ih =>
    have hp := p i (by simp)
    have h := le i (by simp)
    obtain ⟨le',eq'⟩ := ih (fun z hz => p z (by simp [hz]))
      (fun z hz => le z (by simp [hz]))
    have mul := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ i.w by grind)
    have e : i.w*g i.x = i.w*j i.x → g i.x = j i.x := by
      intro hx
      have := cancel_pos hp (show i.w*(g i.x-j i.x) = 0 by grind)
      grind
    simp only [total,List.map_cons,List.sum_cons] at le' eq' ⊢
    constructor
    · grind
    intro ht u hu
    rcases List.mem_cons.mp hu with hu|hu
    · subst u; apply e; grind
    exact eq' (by grind) u hu

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem total_affine (r : List (Atom K)) (φ ξ : Jet K) (c z u v : K) :
    total r (affine φ ξ c z u v) =
      c*total r φ.f + z*total r ξ.f + u*total r id + v*total r (fun _ => 1) := by
  induction r with
  | nil => simp [total]; grind
  | cons i r ih =>
    simp only [total,List.map_cons,List.sum_cons,affine,id] at ih ⊢
    grind

theorem two_point (base : Base r a b L) (ht : Supported r a b) (g : K → K) :
    2*total r g = g a+g b := by
  have cross (s : List (Atom K)) (sub : ∀ i ∈ s, i ∈ r) :
      (b-a)*total s g = (b*total s (fun _ => 1)-total s id)*g a +
        (total s id-a*total s (fun _ => 1))*g b := by
    induction s with
    | nil => simp [total]; grind
    | cons i s ih =>
      have h := ih (fun j hj => sub j (by simp [hj]))
      have hi := ht i (sub i (by simp))
      simp only [total,List.map_cons,List.sum_cons,id] at h ⊢
      rcases hi with h'|h' <;> rw [h'] <;> grind
  have e := cross r (fun _ hi => hi)
  rw [base.mass,base.mean] at e
  have := base.midpoint
  have := congrArg (fun w => w*g a) base.midpoint
  have := congrArg (fun w => w*g b) base.midpoint
  have := cancel_pos (show 0 < b-a by have := base.hab; grind)
    (show (b-a)*(2*total r g-(g a+g b)) = 0 by grind)
  grind

/-- Integral-free comparison under the Shannon and critical tests. -/
theorem finite_comparison {h k : K → K} (d : Curves L φ ξ f h k)
    (base : Base r a b L)
    (shannon : 2*total r φ.f = φ.f a + φ.f b)
    (critical_bound : 2*total r ξ.f ≤ ξ.f a + ξ.f b) :
    2*total r f.f ≤ f.f a + f.f b ∧
    (2*total r f.f = f.f a + f.f b ↔ Supported r a b) := by
  obtain ⟨c,z,u,v,pz,ea,eb,strict⟩ := majorant d base.ha base.hab base.hb
  let G := affine φ ξ c z u v
  have le (i : Atom K) (hi : i ∈ r) : f.f i.x ≤ G i.x := by
    by_cases h : i.x = a
    · rw [h,ea]; exact Std.le_refl _
    by_cases j : i.x = b
    · rw [j,eb]; exact Std.le_refl _
    have hlt : f.f i.x < G i.x := strict _ (base.domain i hi).1 (base.domain i hi).2 h j
    grind
  obtain ⟨comp,contacts⟩ := total_le base.positive le
  have ub : 2*total r G ≤ f.f a + f.f b := by
    have := OrderedRing.mul_le_mul_of_nonneg_left critical_bound (show 0 ≤ z by grind)
    have := congrArg (fun w => c*w) shannon
    have := congrArg (fun w => u*w) base.midpoint
    unfold G
    rw [total_affine,base.mass,base.mean,ea,eb]
    unfold affine
    grind
  refine ⟨by grind,?_,fun h => two_point base h _⟩
  intro eq i hi
  have same := contacts (by grind) i hi
  by_cases ha : i.x = a
  · exact Or.inl ha
  right
  apply Classical.byContradiction
  intro hb
  have hlt : f.f i.x < G i.x := strict _ (base.domain i hi).1 (base.domain i hi).2 ha hb
  grind

/-- With critical jet ξ at 1+T=8/3, a single scalar test implies all
positive lower power orders except the affine identity at 1. -/
theorem powers_below {α T : K} (P : Powers K) (a0 : 0 < α) (a8 : 3*α < 8)
    (a1 : α ≠ 1) (t : 3*T = 5)
    (convex : Regular φ L) (pos : ∀ x, 0 < x → x < L → 0 < φ.dd x)
    (test : ∀ c, Regular (sub ξ φ c) L)
    (comb : ∀ c z, Regular (sub (sub f φ c) ξ z) L)
    (dd1 : ∀ x, 0 < x → x < L → ξ.dd x = φ.dd x*critical P T x)
    (dd2 : ∀ x, 0 < x → x < L → f.dd x = φ.dd x*transform P α x)
    (base : Base r a b L)
    (shannon : 2*total r φ.f = φ.f a + φ.f b)
    (critical_bound : 2*total r ξ.f ≤ ξ.f a + ξ.f b) :
    2*total r f.f ≤ f.f a + f.f b ∧
    (2*total r f.f = f.f a + f.f b ↔ Supported r a b) := by
  obtain ⟨pt,small⟩ := eight_thirds t a8
  obtain ⟨hr,kr,ch⟩ := power_chords P L a0 pt small a1
  exact finite_comparison ⟨convex,pos,test,comb,dd1,dd2,hr,kr,ch⟩ base shannon critical_bound

#print axioms total_le
#print axioms total_affine
#print axioms two_point
#print axioms finite_comparison
#print axioms powers_below
end BinaryUpper
