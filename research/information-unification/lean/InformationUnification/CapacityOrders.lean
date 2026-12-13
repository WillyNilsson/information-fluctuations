import InformationUnification.CapacitySupport
import Mathlib.Analysis.Convex.Deriv

/-!
# Real-variable ingredients for fractional capacity moments

The ordered-triple argument below proves a covariance inequality used in
the supporting-line inequality for ratios of Stieltjes transforms. It
replaces the complex Pick-function route at this stage. No assertion that
the logarithmic power quotient has been identified with that transform is
implicit in these statements.
-/

namespace InformationUnification.CapacityOrders
open Finset Real
noncomputable section

/-- One term of the symmetric third-order covariance difference. -/
def tripleG {I : Type*} (a b c : I → ℝ) (i j k : I) : ℝ :=
  a i*b i*c i - a i*b j*c j - a i*b i*c j + a i*b j*c k

/-- The sum over all six permutations of a triple. -/
def tripleS {I : Type*} (a b c : I → ℝ) (i j k : I) : ℝ :=
  tripleG a b c i j k + tripleG a b c i k j + tripleG a b c j i k +
    tripleG a b c j k i + tripleG a b c k i j + tripleG a b c k j i

private lemma ordered_triple_nonpos (a₁ a₂ a₃ x y z u v w : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (ha₁ : a₂ ≤ a₁) (ha₂ : a₃ ≤ a₂) (huv : u ≤ v) (hvw : v ≤ w) :
    a₁*(x*(2*u-v-w)+(y-z)*(w-v)) +
      a₂*(y*(2*v-u-w)+(x-z)*(w-u)) +
      a₃*(z*(2*w-u-v)+(x-y)*(v-u)) ≤ 0 := by
  have hlo : x*(2*u-v-w)+(y-z)*(w-v) ≤ 0 := by
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hx (show 2*u-v-w ≤ 0 by linarith)
    have h₂ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hyz) (sub_nonneg.mpr hvw)
    linarith
  have hup : 0 ≤ z*(2*w-u-v)+(x-y)*(v-u) := by
    have hz : 0 ≤ z := hx.trans (hxy.trans hyz)
    have h₁ := mul_nonneg hz (sub_nonneg.mpr hvw)
    have h₂ := mul_nonneg (show 0 ≤ z+x-y by linarith) (sub_nonneg.mpr huv)
    nlinarith
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha₁) hlo
  have h₂ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha₂) hup
  nlinarith

/-- A pointwise real inequality behind the Stieltjes quotient comparison.
The first function decreases with the nonnegative second function, while
the third increases with it. -/
theorem triple_nonpos {I : Type*} (a b c : I → ℝ)
    (hb : ∀ i, 0 ≤ b i)
    (ha : ∀ i j, b i ≤ b j → a j ≤ a i)
    (hc : ∀ i j, b i ≤ b j → c i ≤ c j) (i j k : I) :
    tripleS a b c i j k ≤ 0 := by
  have hs (i j k : I) (hij : b i ≤ b j) (hjk : b j ≤ b k) :
      tripleS a b c i j k ≤ 0 := by
    have hh := ordered_triple_nonpos (a i) (a j) (a k)
      (b i) (b j) (b k) (c i) (c j) (c k)
      (hb i) hij hjk (ha i j hij) (ha j k hjk) (hc i j hij) (hc j k hjk)
    unfold tripleS tripleG
    nlinarith only [hh]
  rcases le_total (b i) (b j) with hij | hji
  · rcases le_total (b j) (b k) with hjk | hkj
    · exact hs i j k hij hjk
    · rcases le_total (b i) (b k) with hik | hki
      · have hh := hs i k j hik hkj
        unfold tripleS at hh ⊢
        linarith
      · have hh := hs k i j hki hij
        unfold tripleS at hh ⊢
        linarith
  · rcases le_total (b i) (b k) with hik | hki
    · have hh := hs j i k hji hik
      unfold tripleS at hh ⊢
      linarith
    · rcases le_total (b j) (b k) with hjk | hkj
      · have hh := hs j k i hjk hki
        unfold tripleS at hh ⊢
        linarith
      · have hh := hs k j i hkj hji
        unfold tripleS at hh ⊢
        linarith

variable {I : Type*} [Fintype I]

private def weightedTriple (p : I → ℝ) (f : I → I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, p i*p j*p k*f i j k

private lemma weightedTriple_swap12 (p : I → ℝ) (f : I → I → I → ℝ) :
    weightedTriple p (fun i j k => f j i k) = weightedTriple p f := by
  unfold weightedTriple
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

private lemma weightedTriple_swap23 (p : I → ℝ) (f : I → I → I → ℝ) :
    weightedTriple p (fun i j k => f i k j) = weightedTriple p f := by
  unfold weightedTriple
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

private lemma weightedTriple_cycle (p : I → ℝ) (f : I → I → I → ℝ) :
    weightedTriple p (fun i j k => f j k i) = weightedTriple p f := by
  calc
    _ = weightedTriple p (fun i j k => f i k j) := weightedTriple_swap12 p _
    _ = weightedTriple p f := weightedTriple_swap23 p _

private lemma weightedTriple_cycle' (p : I → ℝ) (f : I → I → I → ℝ) :
    weightedTriple p (fun i j k => f k i j) = weightedTriple p f := by
  calc
    _ = weightedTriple p (fun i j k => f j i k) := weightedTriple_swap23 p _
    _ = weightedTriple p f := weightedTriple_swap12 p _

private lemma weightedTriple_swap13 (p : I → ℝ) (f : I → I → I → ℝ) :
    weightedTriple p (fun i j k => f k j i) = weightedTriple p f := by
  calc
    _ = weightedTriple p (fun i j k => f k i j) := weightedTriple_swap12 p _
    _ = weightedTriple p f := weightedTriple_cycle' p _

private lemma weightedTriple_symmetry (p a b c : I → ℝ) :
    weightedTriple p (tripleS a b c) = 6 * weightedTriple p (tripleG a b c) := by
  have he : weightedTriple p (tripleS a b c) =
      weightedTriple p (tripleG a b c) +
      weightedTriple p (fun i j k => tripleG a b c i k j) +
      weightedTriple p (fun i j k => tripleG a b c j i k) +
      weightedTriple p (fun i j k => tripleG a b c j k i) +
      weightedTriple p (fun i j k => tripleG a b c k i j) +
      weightedTriple p (fun i j k => tripleG a b c k j i) := by
    simp only [weightedTriple, tripleS, mul_add, sum_add_distrib]
  rw [he, weightedTriple_swap23 p (tripleG a b c),
    weightedTriple_swap12 p (tripleG a b c),
    weightedTriple_cycle p (tripleG a b c),
    weightedTriple_cycle' p (tripleG a b c),
    weightedTriple_swap13 p (tripleG a b c)]
  ring

private lemma triple_sum_product (f g h : I → ℝ) :
    (∑ i, ∑ j, ∑ k, f i * g j * h k) = (∑ i, f i)*(∑ j, g j)*(∑ k, h k) := by
  simp_rw [← mul_sum, ← sum_mul]
  congr 1
  simp_rw [← mul_sum]
  rw [← sum_mul]

private lemma weightedTriple_moments (p a b c : I → ℝ) (hp : ∑ i, p i = 1) :
    weightedTriple p (tripleG a b c) =
      (∑ i, p i*a i*b i*c i) - (∑ i, p i*a i)*(∑ i, p i*b i*c i) -
        (∑ i, p i*a i*b i)*(∑ i, p i*c i) +
        (∑ i, p i*a i)*(∑ i, p i*b i)*(∑ i, p i*c i) := by
  calc
    _ = ∑ i, ∑ j, ∑ k,
        ((p i*a i*b i*c i)*p j*p k - (p i*a i)*(p j*b j*c j)*p k -
          (p i*a i*b i)*(p j*c j)*p k + (p i*a i)*(p j*b j)*(p k*c k)) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      unfold tripleG
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib]
      rw [triple_sum_product, triple_sum_product, triple_sum_product, triple_sum_product]
      simp only [hp, mul_one]

/-- A third-order covariance comparison, proved by ordered triples.
In expectation notation it is `Cov(a,b*c) ≤ E[c] * Cov(a,b)`.
Only probability weights, nonnegativity of `b`, and the displayed order
relations are assumed. -/
theorem covariance_product_le (p a b c : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hunit : ∑ i, p i = 1)
    (hb : ∀ i, 0 ≤ b i)
    (ha : ∀ i j, b i ≤ b j → a j ≤ a i)
    (hc : ∀ i j, b i ≤ b j → c i ≤ c j) :
    (∑ i, p i*a i*b i*c i) - (∑ i, p i*a i)*(∑ i, p i*b i*c i) ≤
      (∑ i, p i*c i) * ((∑ i, p i*a i*b i) - (∑ i, p i*a i)*(∑ i, p i*b i)) := by
  have hs : weightedTriple p (tripleS a b c) ≤ 0 := by
    apply sum_nonpos
    intro i _
    apply sum_nonpos
    intro j _
    apply sum_nonpos
    intro k _
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (hp i) (hp j)) (hp k)) (triple_nonpos a b c hb ha hc i j k)
  rw [weightedTriple_symmetry, weightedTriple_moments p a b c hunit] at hs
  nlinarith

end
end InformationUnification.CapacityOrders
