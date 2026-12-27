import Std
open Lean.Grind
namespace Potts
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I : Type}

def total (js : List I) (f : I → K) := (js.map f).sum
def E (js : List I) (p f : I → K) := total js (fun i => p i*f i)

private theorem constant (js : List I) (a : K) :
    total js (fun _ => a) = total js (fun _ => (1:K))*a := by
  induction js with
  | nil => simp [total]; grind
  | cons j js ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    grind

private theorem scale (js : List I) (f : I → K) (a : K) :
    total js (fun i => a*f i) = a*total js f := by
  induction js with
  | nil => simp [total]; grind
  | cons j js ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    grind

private theorem same (js : List I) (f : I → K) (a : K) (h : ∀ i ∈ js, f i = a) :
    total js f = total js (fun _ => (1:K))*a := by
  induction js with
  | nil => simp [total]; grind
  | cons j js ih =>
    have h₁ := h j (by simp)
    have h₂ := ih (fun i hi => h i (by simp [hi]))
    simp only [total,List.map_cons,List.sum_cons] at h₂ ⊢
    grind

private theorem cancel {x a b : K} (hx : 0 < x) (h : a*x = b*x) : a = b := by
  have hh := congrArg (fun y => y*x⁻¹) h
  have inv := Field.mul_inv_cancel (show x ≠ 0 by grind)
  simp only [Semiring.mul_assoc,inv,Semiring.mul_one] at hh
  exact hh

private theorem reciprocal {x : K} (hx : 0 < x) : 0 < 1/x ∧ 1/x*x = 1 := by
  have h : 1/x*x = 1 := Field.div_mul_cancel (by grind)
  refine ⟨?_,h⟩
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ -(1/x) by grind) (show 0 ≤ x by grind)
  grind

def phi (log : K → K) (x : K) := x*log x-x+1
def sq (x : K) := (x-1)*(x-1)
def gain (log : K → K) (x : K) := x*x-1-2*x*log x
def s (n : K) (log : K → K) := 1/((n-2)*log (n-1))
def B (n : K) (log : K → K) := n*(n-2)/((n-1)*log (n-1))

section Permutations
variable [DecidableEq I]
def spike (n : K) (i j : I) := if i=j then n-1 else 1/(n-1)

/-- Count the exceptional diagonal coordinate in every row. -/
theorem one_high (js : List I) (unique : js.Nodup) {i : I} (hi : i ∈ js)
    (n : K) (f : K → K) :
    total js (fun j => f (spike n i j)) =
      f (n-1)+(total js (fun _ => (1:K))-1)*f (1/(n-1)) := by
  induction js with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hi with rfl | inTail
    · have h := same js (fun j => f (spike n i j)) (f (1/(n-1))) (by
        intro j hj
        have ne : i ≠ j := by intro eq; rw [← eq] at hj; contradiction
        simp [spike,ne])
      simp only [total,List.map_cons,List.sum_cons] at h ⊢
      have hh : spike n i i = n-1 := by simp [spike]
      rw [hh]
      grind
    · have ne : i ≠ j := by intro eq; rw [eq] at inTail; contradiction
      have hh : spike n i j = 1/(n-1) := by simp [spike,ne]
      have h := ih nd inTail
      simp only [total,List.map_cons,List.sum_cons] at h ⊢
      rw [hh]
      grind

/-- All n equiprobable rows and n columns, with the count represented
by the field sum of n ones. Only two logarithm values are used. -/
theorem competitor (js : List I) (unique : js.Nodup) {n : K}
    (size : total js (fun _ => (1:K)) = n) (hn : 3 ≤ n) (log : K → K)
    (hl : 0 < log (n-1)) (inv : log (1/(n-1)) = -log (n-1)) :
    0 < s n log ∧ 0 < 1/n ∧ total js (fun _ => 1/n) = 1 ∧
    (∀ i j : I, 0 < spike n i j) ∧
    (∀ j ∈ js, total js (fun i => (1/n)*spike n i j) = 1) ∧
    (∀ i ∈ js, total js (fun j => phi log (spike n i j)) = (n-2)*log (n-1) ∧
       s n log*total js (fun j => phi log (spike n i j)) = 1 ∧
       total js (fun j => sq (spike n i j)) = n*(n-2)*(n-2)/(n-1)) ∧
    2 + s n log*E js (fun _ => 1/n) (fun i =>
      total js (fun j => gain log (spike n i j))) = B n log := by
  have hd : 0 < n-1 := by grind
  obtain ⟨hp,hp'⟩ := reciprocal (show 0 < n by grind)
  obtain ⟨hr,hr'⟩ := reciprocal hd
  have hs : 0 < (n-2)*log (n-1) := OrderedRing.mul_pos (by grind) hl
  obtain ⟨hs₁,hs₂⟩ := reciprocal hs
  have cost : phi log (n-1)+(n-1)*phi log (1/(n-1)) = (n-2)*log (n-1) := by
    have := congrArg (fun x => x*log (n-1)) hr'
    unfold phi
    rw [inv]
    grind
  have dev : sq (n-1)+(n-1)*sq (1/(n-1)) = n*(n-2)*(n-2)/(n-1) := by
    have h : n*(n-2)*(n-2)/(n-1)*(n-1) = n*(n-2)*(n-2) :=
      Field.div_mul_cancel (by grind)
    have h₂ := congrArg (fun x => x*x) hr'
    have h₃ := congrArg (fun x => x*(n-1)) hr'
    apply cancel hd
    unfold sq
    grind
  refine ⟨hs₁,hp,?_,?_,?_,?_,?_⟩
  · rw [constant,size]
    grind
  · intro i j
    unfold spike
    split <;> grind
  · intro j hj
    have swap : (fun i => spike n i j) = (fun i => spike n j i) := by
      funext i
      unfold spike
      split <;> split <;> grind
    rw [scale,swap,one_high js unique hj n (fun x => x),size]
    grind
  · intro i hi
    rw [one_high js unique hi n (phi log),one_high js unique hi n sq,size,cost,dev]
    exact ⟨rfl,hs₂,rfl⟩
  · let G := n*(n-2)*(n-2)/(n-1)-2*((n-2)*log (n-1))
    have ev := same js (fun i => total js (fun j => gain log (spike n i j))) G (by
      intro i hi
      rw [one_high js unique hi n (gain log),size]
      have e (x : K) : gain log x = sq x-2*phi log x := by unfold gain sq phi; grind
      unfold G
      rw [e,e,← dev,← cost]
      grind)
    unfold E
    rw [scale,ev,size]
    have hG := congrArg (fun x => x*G) hp'
    have hmean : 1/n*(n*G) = G := by grind
    rw [hmean]
    have den := OrderedRing.mul_pos hd hl
    have hB : B n log*((n-1)*log (n-1)) = n*(n-2) := Field.div_mul_cancel (by grind)
    have hq : n*(n-2)*(n-2)/(n-1)*(n-1) = n*(n-2)*(n-2) := Field.div_mul_cancel (by grind)
    apply cancel den
    have h₀ := congrArg (fun x => x*((n-1)*log (n-1))) hs₂
    have h₁ := congrArg (fun x => x*(s n log*log (n-1))) hq
    have h₂ := congrArg (fun x => x*(n*(n-2))) hs₂
    unfold G s at *
    grind

#print axioms one_high
#print axioms competitor
end Permutations

private theorem average_affine (rows : List I) (p f g t : I → K) (a : K)
    (weights : ∀ i ∈ rows, 0 ≤ p i)
    (bound : ∀ i ∈ rows, f i ≤ g i + a*t i - 1) :
    E rows p f ≤ E rows p g + a*E rows p t - total rows p := by
  induction rows with
  | nil => simp [E,total]; grind
  | cons i rows ih =>
    have step := OrderedRing.mul_le_mul_of_nonneg_left (bound i (by simp)) (weights i (by simp))
    have tail := ih (fun j hj => weights j (by simp [hj])) (fun j hj => bound j (by simp [hj]))
    simp only [E,total,List.map_cons,List.sum_cons] at tail ⊢
    grind

/-- Section 4. The Potts scalar inequality J ≤ b D is needed only at
positive row means. Zero rows may use arbitrary D and J placeholders. -/
theorem saturated (rows : List I) (p t D J : I → K) (log : K → K) {c b : K}
    (hc : 0 < c) (weights : ∀ i ∈ rows, 0 ≤ p i) (mass : total rows p = 1)
    (mean : E rows p t = 1) (nn : ∀ i ∈ rows, 0 ≤ t i)
    (cost : ∀ i ∈ rows, phi log (t i) + t i*D i = c)
    (potts : ∀ i ∈ rows, 0 < t i → J i ≤ b*D i) :
    (E rows p (fun i => t i*t i*(1+J i))-1)/c ≤
      b + E rows p (fun i => sq (t i)-b*t i*phi log (t i))/c := by
  let f := fun i => t i*t i*(1+J i)
  let g := fun i => sq (t i)-b*t i*phi log (t i)
  have local_bound (i : I) (hi : i ∈ rows) : f i ≤ g i + (b*c+2)*t i - 1 := by
    have ht := nn i hi
    have h := congrArg (fun x => b*t i*x) (cost i hi)
    unfold f g sq
    by_cases h0 : t i = 0
    · rw [h0]; grind
    · have hp := OrderedRing.mul_le_mul_of_nonneg_left
        (potts i hi (by grind)) (OrderedRing.mul_nonneg ht ht)
      grind
  have h := average_affine rows p f g t (b*c+2) weights local_bound
  rw [mass,mean] at h
  have left : (E rows p f-1)/c*c = E rows p f-1 := Field.div_mul_cancel (by grind)
  have right : E rows p g/c*c = E rows p g := Field.div_mul_cancel (by grind)
  change (E rows p f-1)/c ≤ b + E rows p g/c
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (show 0 < (E rows p f-1)/c - (b + E rows p g/c) by grind) hc
  grind

#print axioms saturated
end Potts
