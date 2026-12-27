import Std
open Lean.Grind
namespace TernarySlope
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem priced_endpoint (a b x p : K) (l : a ≤ x) (h : x ≤ b) :
    x*x - p*x ≤ a*a-p*a ∨ x*x - p*x ≤ b*b-p*b := by
  rcases (Std.le_total : x+a ≤ p ∨ p ≤ x+a) with e | e
  · have h₁ : 0 ≤ x - a := by grind
    have h₂ : 0 ≤ p - (x + a) := by grind
    have z := OrderedRing.mul_nonneg h₁ h₂
    left
    grind
  · have h₁ : 0 ≤ b - x := by grind
    have h₂ : 0 ≤ x + b - p := by grind
    have z := OrderedRing.mul_nonneg h₁ h₂
    right
    grind

/-- The four endpoints required for one pair of complementary cost bins. -/
def corners (a b c d A B T : K) : Prop :=
  (a*a - A*a) + (c*c - B*c) ≤ T ∧
  (a*a - A*a) + (d*d - B*d) ≤ T ∧
  (b*b - A*b) + (c*c - B*c) ≤ T ∧
  (b*b - A*b) + (d*d - B*d) ≤ T

/-- This predicate makes the interval-certificate obligation explicit.
The same prices A,B must work for all rows, while the bins may change. -/
def boxed (A B T w z : K) : Prop :=
  ∃ a b c d, a ≤ w ∧ w ≤ b ∧ c ≤ z ∧ z ≤ d ∧ corners a b c d A B T

theorem priced_row {A B T w z : K} (h : boxed A B T w z) :
    w*w + z*z ≤ T + A*w + B*z := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,h₁,h₂,h₃,h₄⟩ := h
  rcases priced_endpoint a b w A ha hb with hw | hw <;>
    rcases priced_endpoint c d z B hc hd with hz | hz <;> grind

/-- One atom in a finite mixture. Its probability is an explicit field. -/
structure Row (K : Type) where
  p : K
  w : K
  z : K

def E (rows : List (Row K)) (f : K → K → K) : K :=
  (rows.map (fun r => r.p * f r.w r.z)).sum

def balanced (rows : List (Row K)) : Prop :=
  (∀ r ∈ rows, 0 ≤ r.p) ∧ E rows (fun _ _ => 1) = 1 ∧
  E rows (fun w _ => w) = 0 ∧ E rows (fun _ z => z) = 0

/-- General dual inequality for an arbitrary finite support. -/
theorem weighted_price (rows : List (Row K)) (A B T : K) (f : K → K → K)
    (hp : ∀ r ∈ rows, 0 ≤ r.p)
    (cost : ∀ r ∈ rows, f r.w r.z ≤ T + A*r.w + B*r.z) :
    E rows f ≤ T * E rows (fun _ _ => 1) +
        A * E rows (fun w _ => w) + B * E rows (fun _ z => z) := by
  induction rows with
  | nil => simp [E]; grind
  | cons r rs ih =>
    have h := OrderedRing.mul_le_mul_of_nonneg_left
      (cost r (by simp)) (hp r (by simp))
    have ih' := ih (fun x hx => hp x (by simp [hx]))
      (fun x hx => cost x (by simp [hx]))
    simp only [E, List.map_cons, List.sum_cons] at ih' ⊢
    grind

theorem mean_price {rows : List (Row K)} {A B T : K} {f : K → K → K}
    (h : balanced rows)
    (cost : ∀ r ∈ rows, f r.w r.z ≤ T + A*r.w + B*r.z) :
    E rows f ≤ T := by
  obtain ⟨hp,tot,zw,zz⟩ := h
  have bound := weighted_price rows A B T f hp cost
  rw [tot,zw,zz] at bound
  grind

/-- A common dual price removes both linear terms exactly by centering. -/
theorem compact_bound {rows : List (Row K)} {A B T : K}
    (h : balanced rows) (cover : ∀ r ∈ rows, boxed A B T r.w r.z) :
    E rows (fun w z => w*w + z*z) ≤ T :=
  mean_price (A:=A) (B:=B) h (fun r hr => priced_row (cover r hr))

#print axioms priced_endpoint
#print axioms priced_row
#print axioms weighted_price
#print axioms compact_bound

end TernarySlope
