import Finite
open Lean.Grind
namespace UniformShift.Split
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

private theorem sqzero {x : K} (h : x*x ≤ 0) : x=0 := by
  by_cases hx : 0 < x
  · have := OrderedRing.mul_pos hx hx
    grind
  · by_cases hn : x < 0
    · have hp : 0 < -x := by grind
      have := OrderedRing.mul_pos hp hp
      grind
    · grind

private theorem product_zero {x y : K} (h : x*y=0) (hx : x≠0) : y=0 := by
  by_cases pos : 0 < x
  · exact cancel pos (by grind)
  · exact cancel (show 0 < -x by grind) (by grind)

variable {S ρ p q x y : K}

/-- The two remaining rows have opposing coordinates of equal magnitude,
and both have exactly half of the slack mass. -/
theorem two (ps : 0 < S) (pp : 0 < p) (pq : 0 < q)
    (norm : p+q=ρ) (bal : p*x+q*y=0) (cx : x*x ≤ S) (cy : y*y ≤ S)
    (energy : ρ*S ≤ p*(x*x)+q*(y*y)) :
    x*x=S ∧ y= -x ∧ p=q ∧ p+p=ρ ∧ x≠0 := by
  have total := congrArg (fun t => t*S) norm
  have wx := OrderedRing.mul_le_mul_of_nonneg_left cx (show 0 ≤ p by grind)
  have wy := OrderedRing.mul_le_mul_of_nonneg_left cy (show 0 ≤ q by grind)
  have ex : x*x=S := cancel pp (by grind)
  have ey : y*y=S := cancel pq (by grind)
  have nx : x≠0 := by intro h; rw [h] at ex; grind
  have neq : x-y≠0 := by
    intro eq
    have e : y=x := by grind
    rw [e] at bal
    have t : 0 < p+q := by grind
    have z : x=0 := cancel t (by grind)
    exact nx z
  have opp := product_zero (y:=x+y) (by grind) neq
  have eq := product_zero (y:=p-q) (by grind) nx
  grind

/-- Equal masses in opposite directions realize the required cost and
zero mean whenever the positive radius is supplied. -/
theorem realize (pr : 0 < ρ) (radius : x*x=S) :
    ∃ p : K, 0 < p ∧ p+p=ρ ∧ p*x+p*(-x)=0 ∧ p*(x*x)+p*((-x)*(-x))=ρ*S := by
  have pt : (0:K)<2 := by grind
  have h : ρ/2*2=ρ := Field.div_mul_cancel (by grind)
  have := congrArg (fun t => t*S) h
  have := congrArg (fun t => (ρ/2)*t) radius
  exact ⟨ρ/2, divpos pr pt,by grind,by grind,by grind⟩

/-- If at least k rows are needed for the high types and the total
support is at most k+2, equality in the quadratic objective exhausts
all available symbols. No specific list order is assumed. -/
theorem unique_split {H L : List I} {m w : I → K} {k : Nat}
    (ps : 0 < S) (pr : 0 < ρ) (norm : mass L m=ρ)
    (room : H.length+L.length ≤ k+2) (needed : k ≤ H.length)
    (high : ∀ i ∈ H, w i*w i ≤ 0)
    (low : ∀ i ∈ L, 0 < m i ∧ w i*w i ≤ S)
    (balance : E H m w + E L m w = 0)
    (energy : ρ*S ≤ E H m (fun i => w i*w i)+E L m (fun i => w i*w i)) :
    H.length=k ∧ (∀ i ∈ H, w i=0) ∧
    ∃ i j, L=[i,j] ∧ i≠j ∧ w i*w i=S ∧ w j= -w i ∧ m i=m j ∧ m i+m i=ρ := by
  have vanish : ∀ i ∈ H, w i=0 := fun _ hi => sqzero (high _ hi)
  have aux (M : List I) (sub : ∀ i ∈ M, i ∈ H) :
      E M m w=0 ∧ E M m (fun i => w i*w i)=0 := by
    induction M with
    | nil => simp [E]
    | cons i M ih =>
      have h := ih (fun j hj => sub j (by simp [hj]))
      have z := vanish i (sub i (by simp))
      simp only [E,List.map_cons,List.sum_cons,z] at h ⊢
      grind
  have ⟨z,e⟩ := aux H (fun _ hi => hi)
  have za (x : K) : 0+x=x := by grind
  rw [z,za] at balance
  rw [e,za] at energy
  cases L with
  | nil => simp [mass,E] at norm; grind
  | cons i L =>
    obtain ⟨pi,ci⟩ := low i (by simp)
    cases L with
    | nil =>
      simp only [E,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at balance energy
      have wi : w i=0 := cancel pi (by grind)
      have := OrderedRing.mul_pos pr ps
      rw [wi] at energy
      grind
    | cons j L =>
      obtain ⟨pj,cj⟩ := low j (by simp)
      simp only [List.length_cons] at room
      have len : H.length=k := by omega
      have rest : L=[] := List.eq_nil_of_length_eq_zero (by omega)
      subst L
      simp only [mass,E,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Semiring.mul_one,Semiring.add_zero] at norm balance energy
      obtain ⟨sq,opp,eq,half,nz⟩ := two ps pi pj norm balance ci cj energy
      refine ⟨len,vanish,i,j,rfl,?_,sq,opp,eq,half⟩
      intro same
      subst j
      grind

#print axioms two
#print axioms realize
#print axioms unique_split
end UniformShift.Split

