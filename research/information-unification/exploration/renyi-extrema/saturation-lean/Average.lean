import Tilt
open Lean.Grind
namespace Saturation
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {J A I : Type}

def raw (z c : K) := z*z-2*c
def priced (P z c : K) := raw z c - P*z

namespace Table
/-- Scalar requirements at the actual row. The same price is used on
both signs and on every row. The low tilt can change between cells. -/
structure Row (s : Table J A K) (P z c : J → K) : Prop where
  costs : ∀ j ∈ s.cols, 0 ≤ c j
  unit : total s.cols c = 1
  high : ∀ j ∈ s.cols, 0 < z j → priced (P j) (z j) (c j) = s.g j (c j)
  low : ∀ j ∈ s.cols, z j ≤ 0 → ∀ t, priced (P j) (z j) (c j) ≤ s.mu t*c j+s.D t j

variable {s : Table J A K} {P z c : J → K}

theorem row_bound (ok : s.Valid) (row : s.Row P z c) :
    total s.cols (fun j => priced (P j) (z j) (c j)) ≤ s.T := by
  classical
  let x := fun j => if 0 < z j then c j else 0
  let y := fun j => c j - x j
  let b := fun j => priced (P j) (z j) (c j) - s.g j (x j)
  have split : s.Split x y b := by
    constructor
    · intro j hj
      have := row.costs j hj
      unfold x
      split <;> grind
    · intro j hj
      have := row.costs j hj
      unfold y x
      split <;> grind
    · unfold y
      rw [minus,row.unit]
      grind
    · intro j hj h
      by_cases pos : 0 < z j
      · have : x j = c j := ite_eq_left pos
        unfold y b
        rw [this,row.high j hj pos]
        grind
      · rw [show x j = 0 from ite_eq_right pos] at h
        grind
    · intro t j hj
      by_cases pos : 0 < z j
      · have : x j = c j := ite_eq_left pos
        have hn := ok.trivial t j hj
        unfold b y
        rw [this,row.high j hj pos]
        grind
      · have hn := row.low j hj (by grind) t
        unfold b y
        rw [show x j = 0 from ite_eq_right pos,ok.zero j hj]
        grind
  have bound := split_bound ok split
  have he : (fun j => s.g j (x j)+b j) = (fun j => priced (P j) (z j) (c j)) := by
    funext j
    unfold b
    grind
  rwa [he] at bound

theorem cancel_prices (rows : List I) (cols : List J) (p : I → K) (P : J → K) (z : I → J → K)
    (center : ∀ j ∈ cols, total rows (fun i => p i*z i j) = 0) :
    total rows (fun i => p i * total cols (fun j => P j*z i j)) = 0 := by
  induction cols with
  | nil =>
    have h := scale rows p 0
    simp only [Semiring.zero_mul] at h
    simpa only [total,List.map_nil,List.sum_nil,Semiring.mul_zero] using h
  | cons j js ih =>
    have h₁ := center j (by simp)
    have h₂ := ih (fun l hl => center l (by simp [hl]))
    have eq : (fun i => p i * total (j::js) (fun l => P l*z i l)) =
        (fun i => P j*(p i*z i j) + p i * total js (fun l => P l*z i l)) := by
      funext i
      simp only [total,List.map_cons,List.sum_cons]
      grind
    rw [eq,plus,scale,h₁,h₂]
    grind

/-- A direct table certificate and coordinate centering give a bound
on the unpriced expected gain for every saturated finite law. -/
theorem law_bound (ok : s.Valid) (rows : List I) (p : I → K) (P : J → K)
    (z c : I → J → K) (weights : ∀ i ∈ rows, 0 ≤ p i) (mass : total rows p = 1)
    (center : ∀ j ∈ s.cols, total rows (fun i => p i*z i j) = 0)
    (each : ∀ i ∈ rows, s.Row P (z i) (c i)) :
    total rows (fun i => p i * total s.cols (fun j => raw (z i j) (c i j))) ≤ s.T := by
  let A := fun i => total s.cols (fun j => raw (z i j) (c i j))
  let B := fun i => total s.cols (fun j => P j*z i j)
  have pass : total rows (fun i => p i*A i-p i*B i) ≤ total rows (fun i => s.T*p i) := by
    apply mono
    intro i hi
    have h := row_bound ok (each i hi)
    unfold priced at h
    rw [minus] at h
    have h' := OrderedRing.mul_le_mul_of_nonneg_left h (weights i hi)
    unfold A B
    grind
  have hc : total rows (fun i => p i*B i) = 0 := cancel_prices rows s.cols p P z center
  rw [minus,hc,scale,mass] at pass
  change total rows (fun i => p i*A i) ≤ s.T
  grind

#print axioms row_bound
#print axioms cancel_prices
#print axioms law_bound
end Table
end Saturation
