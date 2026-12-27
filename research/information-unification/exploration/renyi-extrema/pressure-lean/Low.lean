import Std
open Lean.Grind

namespace Pressure
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- For the real application take τ(t) = coth(t/2) − 2/t. -/
structure Shape (τ : K → K) : Prop where
  pos : ∀ t, 0 < t → 0 < τ t
  mono : ∀ a b, 0 < a → a ≤ b → τ a ≤ τ b

/-- The low ratio is 1−z, its negative logarithm is v, and s=m+2.
The last equality just evaluates the shape function at v. -/
structure Low (τ : K → K) (l s z v : K) : Prop where
  price : 0 < l
  deficit : 0 < z
  size : 0 < v
  root : s*v = l+2*z
  shape : z*(2+v+v*τ v) = 2*v

def W (l s z : K) := l-(s-2)*z-z*z

variable {τ : K → K} {l s z v r y w a b : K}

theorem cancel {c : K} (hc : 0 < c) (h : a*c ≤ b*c) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (show 0 < a-b by grind) hc
  grind

theorem product_lt (t : Shape τ) (ha : 0 < a) (lt : a < b) :
    a * τ a < b * τ b := by
  have h₁ := OrderedRing.mul_pos (show 0 < b-a by grind) (t.pos a ha)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (t.mono a b ha (by grind)) (show 0 ≤ b by grind)
  grind

/-- A factorization of the low price quotient with no division. -/
theorem low_factor (x : Low τ l s z v) :
    2*W l s z = z*(l+(l+2*z)*τ v) := by
  have e := congrArg (fun t => s*t) x.shape
  have e₁ := x.root
  have e₂ := congrArg (fun t => t*z) e₁
  have e₃ := congrArg (fun t => t*z*τ v) e₁
  unfold W
  grind

/-- Comparison of low roots at the same price. In particular no monotonicity
of a root-finding procedure is assumed. -/
theorem low_order (t : Shape τ) (x : Low τ l s z v) (q : Low τ l r y w)
    (ord : s ≤ r) : w ≤ v := by
  apply Classical.byContradiction
  intro hn
  have h : v < w := by grind
  have hv := x.size
  have hw := q.size
  have hg := product_lt t hv h
  have h₁ := OrderedRing.mul_pos (OrderedRing.mul_pos x.deficit q.deficit)
    (show 0 < (2+w+w*τ w)-(2+v+v*τ v) by grind)
  have e₁ := congrArg (fun u => u*y) x.shape
  have e₂ := congrArg (fun u => u*z) q.shape
  have d : 0 < z*w-y*v := by grind
  have h₂ := OrderedRing.mul_pos x.price (show 0 < w-v by grind)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left ord
    (show 0 ≤ v*w by have := OrderedRing.mul_pos hv hw; grind)
  have e₃ := congrArg (fun u => u*w) x.root
  have e₄ := congrArg (fun u => u*v) q.root
  grind

/-- The product z τ(v) increases with v on the low branch. -/
private theorem deficit_product (t : Shape τ) (x : Low τ l s z v) (q : Low τ l r y w)
    (hwv : w ≤ v) : y*τ w ≤ z*τ v := by
  have hv := x.size
  have hw := q.size
  have hm := t.mono _ _ hw hwv
  have hp : 0 < 2+v+v*τ v := by have := OrderedRing.mul_pos hv (t.pos _ hv); grind
  have hp' : 0 < 2+w+w*τ w := by have := OrderedRing.mul_pos hw (t.pos _ hw); grind
  apply cancel (OrderedRing.mul_pos hp hp')
  have e₁ := congrArg (fun u => u*τ v*(2+w+w*τ w)) x.shape
  have e₂ := congrArg (fun u => u*τ w*(2+v+v*τ v)) q.shape
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hwv
    (show 0 ≤ τ v by have := t.pos _ hv; grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hm (show 0 ≤ w by grind)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hm
    (show 0 ≤ v*w by have := OrderedRing.mul_pos hv hw; grind)
  grind

/-- W/(1−U) is nonincreasing with the shifted multiplier. -/
theorem low_price (t : Shape τ) (x : Low τ l s z v) (q : Low τ l r y w)
    (ord : s ≤ r) : W l r y*z ≤ W l s z*y := by
  have ho := low_order t x q ord
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (t.mono _ _ q.size ho)
    (show 0 ≤ l by have := x.price; grind)
  have h₂ := deficit_product t x q ho
  have cmp : l+(l+2*y)*τ w ≤ l+(l+2*z)*τ v := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left cmp
    (show 0 ≤ z*y by have := OrderedRing.mul_pos x.deficit q.deficit; grind)
  have e₁ := congrArg (fun a => a*y) (low_factor x)
  have e₂ := congrArg (fun a => a*z) (low_factor q)
  grind

#print axioms low_factor
#print axioms low_order
#print axioms low_price
end Pressure
