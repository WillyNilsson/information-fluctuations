import InformationUnification.Canonical
import Mathlib.Tactic.Module

/-!
# Algebraic core of the exceptional-block stationary reduction

These are exact noncommutative algebra and scalar root lemmas used by the
written dimension-three reduction. They do not assert the missing
derivative, endpoint-normal-cone, compactness or orbit-dimension interfaces.
-/

namespace InformationUnification.Frontier
open Matrix
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

def comm (A B : Matrix n n ℂ) : Matrix n n ℂ := A*B-B*A

omit [DecidableEq n] in
theorem comm_smul_right (A B : Matrix n n ℂ) (r : ℝ) :
    comm A (r • B) = r • comm A B := by
  simp only [comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- Exact polynomial commutator identity behind both the interior and
boundary first-order calculations. -/
theorem stationary_polynomial_identity (P L Z : Matrix n n ℂ) (m k B r : ℝ)
    (hP : P*P=P) (hLZ : L*Z=Z*L) :
    comm (B • P-L)
      (r • (m • (1 : Matrix n n ℂ)+k • P)-
        ((m • (1 : Matrix n n ℂ)+k • P)*L+L*(m • (1 : Matrix n n ℂ)+k • P))+Z) =
      -comm P (k • L^2+(B*(2*m+k)-k*r) • L-B • Z) := by
  have hPPL : P*(P*L)=P*L := by rw [← mul_assoc,hP]
  simp only [comm,add_mul,mul_add,sub_mul,mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_smul,mul_one,one_mul,pow_two,mul_assoc,hP,hPPL,hLZ]
  module

/-- If the supplied first-order equation and exponential commutation
relation hold, the stated polynomial commutes with the background
projection. The first-order equation is an explicit hypothesis, not a
formal claim that all optimizer interfaces have already been proved. -/
theorem stationary_polynomial_commutes (P L Z τ : Matrix n n ℂ) (m k B r : ℝ)
    (hP : P*P=P) (hLZ : L*Z=Z*L)
    (hstationary : r • τ = r • (m • (1 : Matrix n n ℂ)+k • P)-
      ((m • (1 : Matrix n n ℂ)+k • P)*L+L*(m • (1 : Matrix n n ℂ)+k • P))+Z)
    (hcommute : comm (B • P-L) τ = 0) :
    comm P (k • L^2+(B*(2*m+k)-k*r) • L-B • Z) = 0 := by
  have hh := stationary_polynomial_identity P L Z m k B r hP hLZ
  rw [← hstationary,comm_smul_right,hcommute,smul_zero] at hh
  exact neg_eq_zero.mp hh.symm

/-- Two distinct roots of the same monic quadratic determine its linear
coefficient. -/
theorem equal_quadratic_roots (x y α z : ℝ) (hxy : x ≠ y)
    (hx : x^2+α*x=z) (hy : y^2+α*y=z) : x+y = -α := by
  have he : (x-y)*(x+y+α)=0 := by nlinarith
  have hz : x+y+α=0 := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hxy)
  linarith

/-- An endpoint below two interior roots has strictly larger quadratic
value. Positive lower-endpoint multipliers cannot bring it into their
central fiber. -/
theorem lower_endpoint_excluded (l x y α z β w : ℝ)
    (hlx : l < x) (hxy : x < y) (hx : x^2+α*x=z) (hy : y^2+α*y=z)
    (hβ : 0 ≤ β) (hw : 0 ≤ w) : z < l^2+α*l+β*w := by
  have hs := equal_quadratic_roots x y α z hxy.ne hx hy
  have hp : 0 < (l-x)*(l-y) := mul_pos_of_neg_of_neg (sub_neg.mpr hlx)
    (sub_neg.mpr (hlx.trans hxy))
  nlinarith [mul_nonneg hβ hw]

/-- Arithmetic end of the real orbit-dimension argument for spectral
cardinalities at most (3,3,2). The matrix-to-dimension bridge remains a
separate written proof. -/
theorem three_level_dimension_bound (d : ℕ) (s₁ s₂ s₃ : ℝ)
    (h₁ : (d:ℝ)^2 ≤ 3*s₁) (h₂ : (d:ℝ)^2 ≤ 3*s₂)
    (h₃ : (d:ℝ)^2 ≤ 2*s₃) (hupper : s₁+s₂+s₃ ≤ (d:ℝ)^2+2) : d ≤ 3 := by
  have hd : (d:ℝ)^2 ≤ 12 := by nlinarith
  by_contra hn
  have hd4 : 4 ≤ d := by omega
  have hd4' : (4:ℝ) ≤ d := by exact_mod_cast hd4
  nlinarith

/-- Exact moment algebra for the cubic trace-exponential Hessian. The
analytic identification of these entries and the log-concave variance
bound are separate written steps, not assumptions hidden in a theorem
about actual matrix exponentials. -/
theorem cubic_hessian_determinant (A μ μ₂ : ℝ) :
    (A*(μ₂+10*μ+20))*A-(-A*(μ+5))^2 = A^2*(μ₂-μ^2-5) := by
  ring

/-- Once a real random variable's first two moments have variance at most
five, the corresponding cubic coefficient-Hessian determinant is
nonpositive. This is only the scalar algebraic transfer. -/
theorem cubic_hessian_determinant_nonpositive (A μ μ₂ : ℝ)
    (hvar : μ₂-μ^2 ≤ 5) :
    (A*(μ₂+10*μ+20))*A-(-A*(μ+5))^2 ≤ 0 := by
  rw [cubic_hessian_determinant]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg A) (by linarith)

end
end InformationUnification.Frontier
