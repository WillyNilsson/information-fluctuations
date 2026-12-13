import InformationUnification.Quantum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing

/-!
# Binary quantum tests and tensor powers

The statements in this file concern actual complex matrices and binary POVM
effects. No trace norm or Helstrom inequality is supplied as a hypothesis.
-/

namespace InformationUnification.TensorTesting
universe u v
set_option backward.isDefEq.respectTransparency false
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- A binary POVM is specified by its first effect. -/
def IsEffect (E : Matrix ι ι ℂ) : Prop := E.PosSemidef ∧ (1-E).PosSemidef

/-- Equal-prior Bayes error, accepting the first hypothesis on effect `E`. -/
def testError (E ρ σ : Matrix ι ι ℂ) : ℝ :=
  ((ρ * (1-E)).trace.re + (σ * E).trace.re) / 2

/-- The operational optimum over all complex binary POVMs. -/
def optimalError (ρ σ : Matrix ι ι ℂ) : ℝ :=
  sInf ((fun E => testError E ρ σ) '' {E | IsEffect E})

theorem trace_mul_nonnegative {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A*B).trace.re := by
  have he := Quantum.trace_cfc_product hA.isHermitian hB.isHermitian
    (fun x => x) (fun x => x)
  have hiA : cfc (fun x : ℝ => x) A = A := cfc_id ℝ A hA.isHermitian.isSelfAdjoint
  have hiB : cfc (fun x : ℝ => x) B = B := cfc_id ℝ B hB.isHermitian.isSelfAdjoint
  rw [hiA, hiB] at he
  rw [he]
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j))
    (Quantum.overlap_nonneg _ _ _ _)

theorem effect_expectation_bounds {E A : Matrix ι ι ℂ}
    (hE : IsEffect E) (hA : A.PosSemidef) :
    0 ≤ (A*E).trace.re ∧ (A*E).trace.re ≤ A.trace.re := by
  have hp := trace_mul_nonnegative hA hE.2
  simp only [mul_sub, mul_one, trace_sub, Complex.sub_re] at hp
  exact ⟨trace_mul_nonnegative hA hE.1, by linarith⟩

theorem testError_nonnegative {E ρ σ : Matrix ι ι ℂ}
    (hE : IsEffect E) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    0 ≤ testError E ρ σ := by
  unfold testError
  exact div_nonneg (add_nonneg (trace_mul_nonnegative hρ hE.2)
    (trace_mul_nonnegative hσ hE.1)) (by norm_num)

theorem testError_bias {E ρ σ : Matrix ι ι ℂ} (hρ : ρ.trace.re = 1) :
    testError E ρ σ = (1 - (E*(ρ-σ)).trace.re) / 2 := by
  simp only [testError, mul_sub, mul_one, trace_sub, Complex.sub_re, hρ]
  rw [trace_mul_comm E ρ, trace_mul_comm E σ]
  ring

theorem optimalError_nonnegative {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) : 0 ≤ optimalError ρ σ := by
  apply le_csInf
  · exact ⟨testError 0 ρ σ, 0, ⟨.zero, by simpa using (Matrix.PosSemidef.one :
      (1 : Matrix ι ι ℂ).PosSemidef)⟩, rfl⟩
  · rintro x ⟨E,hE,rfl⟩
    exact testError_nonnegative hE hρ hσ

theorem optimalError_le_testError {E ρ σ : Matrix ι ι ℂ}
    (hE : IsEffect E) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    optimalError ρ σ ≤ testError E ρ σ := by
  apply csInf_le
  · exact ⟨0, by rintro x ⟨F,hF,rfl⟩; exact testError_nonnegative hF hρ hσ⟩
  · exact ⟨E,hE,rfl⟩

theorem le_optimalError {ρ σ : Matrix ι ι ℂ} {a : ℝ}
    (h : ∀ E, IsEffect E → a ≤ testError E ρ σ) : a ≤ optimalError ρ σ := by
  apply le_csInf
  · exact ⟨testError 0 ρ σ, 0, ⟨.zero, by simpa using (Matrix.PosSemidef.one :
      (1 : Matrix ι ι ℂ).PosSemidef)⟩, rfl⟩
  · rintro x ⟨E,hE,rfl⟩
    exact h E hE

omit [DecidableEq ι] in
theorem projection_positive {P : Matrix ι ι ℂ} (hP : P.IsHermitian)
    (hP2 : P*P=P) : P.PosSemidef := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self P
  simpa only [hP.eq, hP2] using hp

theorem projection_effect {P : Matrix ι ι ℂ} (hP : P.IsHermitian)
    (hP2 : P*P=P) : IsEffect P := by
  refine ⟨projection_positive hP hP2, projection_positive (isHermitian_one.sub hP) ?_⟩
  noncomm_ring [hP2]

/-- A Hermitian matrix with eigenvalues among `{-u,0,u}` and the trace
normalizations of a difference of pure states has an explicit optimal effect.
The proof constructs two orthogonal spectral projections algebraically. -/
theorem cubic_testing_effect (H : Matrix ι ι ℂ) (u : ℝ) (hu : 0 < u)
    (hH : H.IsHermitian) (hH3 : H*H*H = u^2 • H)
    (htr : H.trace.re = 0) (htr2 : (H*H).trace.re = 2*u^2) :
    ∃ E : Matrix ι ι ℂ, IsEffect E ∧ (E*H).trace.re = u ∧
      ∀ F, IsEffect F → (F*H).trace.re ≤ u := by
  let A : Matrix ι ι ℂ := u⁻¹ • H
  have hA : A.IsHermitian := hH.smul (IsSelfAdjoint.all _)
  have hA3 : A*(A*A)=A := by
    have he : u⁻¹*u⁻¹*u⁻¹*u^2 = u⁻¹ := by field_simp
    calc
      A*(A*A) = (u⁻¹*u⁻¹*u⁻¹) • (H*H*H) := by
        simp only [A, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      _ = A := by rw [hH3, smul_smul, he]
  have hA2 : (A*A).IsHermitian := by simpa only [pow_two] using hA.pow 2
  have htrA : A.trace.re = 0 := by
    simp only [A, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, htr, mul_zero]
  have htrA2 : (A*A).trace.re = 2 := by
    simp only [A, smul_mul_assoc, mul_smul_comm, smul_smul, trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul, htr2]
    field_simp
  let E : Matrix ι ι ℂ := (1/2 : ℝ) • (A*A+A)
  let N : Matrix ι ι ℂ := (1/2 : ℝ) • (A*A-A)
  have hEherm : E.IsHermitian := (hA2.add hA).smul (IsSelfAdjoint.all _)
  have hNherm : N.IsHermitian := (hA2.sub hA).smul (IsSelfAdjoint.all _)
  have hE2 : E*E=E := by
    have he : (A*A+A)*(A*A+A) = (2:ℝ) • (A*A+A) := by
      noncomm_ring [hA3, two_smul]
    simp only [E, smul_mul_assoc, mul_smul_comm, smul_smul, he]
    norm_num
  have hN2 : N*N=N := by
    have he : (A*A-A)*(A*A-A) = (2:ℝ) • (A*A-A) := by
      noncomm_ring [hA3, two_smul]
    simp only [N, smul_mul_assoc, mul_smul_comm, smul_smul, he]
    norm_num
  have hE := projection_effect hEherm hE2
  have hN := projection_positive hNherm hN2
  have hEtr : E.trace.re=1 := by
    simp only [E, trace_smul, trace_add, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.add_re, htrA2, htrA]
    norm_num
  have hHsplit : H = u • (E-N) := by
    have he : E-N=A := by
      dsimp [E,N]
      rw [← smul_sub]
      have hh : A*A+A-(A*A-A) = (2:ℝ) • A := by module
      rw [hh, smul_smul]
      norm_num
    rw [he]
    simp [A, smul_smul, hu.ne']
  have hHA : H = u • A := by simp [A, smul_smul, hu.ne']
  have hEA : E*A=E := by
    dsimp [E]
    rw [smul_mul_assoc]
    congr 1
    noncomm_ring [hA3]
  refine ⟨E,hE,?_,?_⟩
  · rw [hHA, mul_smul_comm, hEA, trace_smul]
    simp only [Complex.real_smul, Complex.re_ofReal_mul, hEtr, mul_one]
  · intro F hF
    have hp := (effect_expectation_bounds hF hE.1).2
    have hn := trace_mul_nonnegative hN hF.1
    rw [hEtr] at hp
    rw [trace_mul_comm E F] at hp
    rw [trace_mul_comm N F] at hn
    rw [hHsplit, mul_smul_comm, mul_sub, trace_smul, trace_sub]
    simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.sub_re]
    nlinarith

theorem optimalError_of_cubic (ρ σ : Matrix ι ι ℂ) (u : ℝ) (hu : 0 < u)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (htrace : ρ.trace.re=1)
    (htr : (ρ-σ).trace.re=0)
    (htr2 : ((ρ-σ)*(ρ-σ)).trace.re=2*u^2)
    (hcubic : (ρ-σ)*(ρ-σ)*(ρ-σ)=u^2 • (ρ-σ)) :
    optimalError ρ σ = (1-u)/2 := by
  obtain ⟨E,hE,hatt,hbound⟩ := cubic_testing_effect (ρ-σ) u hu
    (hρ.isHermitian.sub hσ.isHermitian) hcubic htr htr2
  apply le_antisymm
  · have he := optimalError_le_testError hE hρ hσ
    rwa [testError_bias htrace, hatt] at he
  · apply le_optimalError
    intro F hF
    rw [testError_bias htrace]
    have hb := hbound F hF
    linarith

/-- Algebraic certificates for two rank-one orthogonal projections with
squared overlap `z`. The trace and projection hypotheses are actual matrices. -/
structure PurePair (P Q : Matrix ι ι ℂ) (z : ℝ) : Prop where
  left_hermitian : P.IsHermitian
  right_hermitian : Q.IsHermitian
  left_square : P*P=P
  right_square : Q*Q=Q
  left_trace : P.trace.re=1
  right_trace : Q.trace.re=1
  left_sandwich : P*Q*P=z • P
  right_sandwich : Q*P*Q=z • Q

omit [DecidableEq ι] in
theorem PurePair.left_positive {P Q : Matrix ι ι ℂ} {z : ℝ} (h : PurePair P Q z) :
    P.PosSemidef := projection_positive h.left_hermitian h.left_square

omit [DecidableEq ι] in
theorem PurePair.right_positive {P Q : Matrix ι ι ℂ} {z : ℝ} (h : PurePair P Q z) :
    Q.PosSemidef := projection_positive h.right_hermitian h.right_square

omit [DecidableEq ι] in
theorem PurePair.trace_overlap {P Q : Matrix ι ι ℂ} {z : ℝ} (h : PurePair P Q z) :
    (P*Q).trace.re=z := by
  have ht := congrArg (fun A : Matrix ι ι ℂ => A.trace.re) h.left_sandwich
  rw [trace_smul] at ht
  simp only [Complex.real_smul, Complex.re_ofReal_mul, h.left_trace, mul_one] at ht
  rw [trace_mul_cycle, h.left_square] at ht
  exact ht

theorem PurePair.difference_cubic {P Q : Matrix ι ι ℂ} {z : ℝ}
    (h : PurePair P Q z) : (P-Q)*(P-Q)*(P-Q)=(1-z) • (P-Q) := by
  have hpq : P*(Q*P)=z • P := by simpa only [mul_assoc] using h.left_sandwich
  have hqp : Q*(P*Q)=z • Q := by simpa only [mul_assoc] using h.right_sandwich
  calc
    _ = P-Q-z • P+z • Q := by
      noncomm_ring [h.left_square, h.right_square, hpq, hqp]
    _ = _ := by module

omit [DecidableEq ι] in
theorem PurePair.difference_second_trace {P Q : Matrix ι ι ℂ} {z : ℝ}
    (h : PurePair P Q z) : ((P-Q)*(P-Q)).trace.re=2*(1-z) := by
  simp only [sub_mul, mul_sub, h.left_square, h.right_square,
    trace_sub, Complex.sub_re, h.left_trace, h.right_trace]
  rw [trace_mul_comm Q P, h.trace_overlap]
  ring

/-- The exact pure-state discrimination formula, derived by construction
of an optimal complex POVM effect. -/
theorem PurePair.optimalError {P Q : Matrix ι ι ℂ} {z : ℝ}
    (h : PurePair P Q z) (hz : z < 1) :
    optimalError P Q = (1-Real.sqrt (1-z))/2 := by
  have ht : 0 < 1-z := sub_pos.mpr hz
  apply optimalError_of_cubic P Q (Real.sqrt (1-z)) (Real.sqrt_pos.mpr ht)
    h.left_positive h.right_positive h.left_trace
  · simp only [trace_sub, Complex.sub_re, h.left_trace, h.right_trace, sub_self]
  · rw [Real.sq_sqrt ht.le]
    exact h.difference_second_trace
  · rw [Real.sq_sqrt ht.le]
    exact h.difference_cubic

theorem PurePair.testError_lower {P Q : Matrix ι ι ℂ} {z : ℝ}
    (h : PurePair P Q z) (hz : z < 1) {E : Matrix ι ι ℂ} (hE : IsEffect E) :
    (1-Real.sqrt (1-z))/2 ≤ testError E P Q := by
  rw [← h.optimalError hz]
  exact optimalError_le_testError hE h.left_positive h.right_positive

variable {κ : Type v} [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem hermitian_trace_im {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : A.trace.im=0 := by
  have hh := congrArg (fun M : Matrix ι ι ℂ => M.trace.im) hA.eq
  rw [trace_conjTranspose] at hh
  change -A.trace.im=A.trace.im at hh
  linarith

omit [DecidableEq ι] [DecidableEq κ] in
theorem PurePair.kronecker {P Q : Matrix ι ι ℂ} {R S : Matrix κ κ ℂ}
    {z w : ℝ} (h : PurePair P Q z) (k : PurePair R S w) :
    PurePair (P ⊗ₖ R) (Q ⊗ₖ S) (z*w) := by
  constructor
  · change (P ⊗ₖ R)ᴴ=P ⊗ₖ R
    rw [conjTranspose_kronecker, h.left_hermitian.eq, k.left_hermitian.eq]
  · change (Q ⊗ₖ S)ᴴ=Q ⊗ₖ S
    rw [conjTranspose_kronecker, h.right_hermitian.eq, k.right_hermitian.eq]
  · rw [← mul_kronecker_mul, h.left_square, k.left_square]
  · rw [← mul_kronecker_mul, h.right_square, k.right_square]
  · rw [trace_kronecker, Complex.mul_re]
    have hp : P.trace.im=0 := hermitian_trace_im h.left_hermitian
    have hr : R.trace.im=0 := hermitian_trace_im k.left_hermitian
    rw [h.left_trace, k.left_trace, hp,hr]
    norm_num
  · rw [trace_kronecker, Complex.mul_re]
    have hq : Q.trace.im=0 := hermitian_trace_im h.right_hermitian
    have hs : S.trace.im=0 := hermitian_trace_im k.right_hermitian
    rw [h.right_trace, k.right_trace, hq,hs]
    norm_num
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, h.left_sandwich, k.left_sandwich,
      smul_kronecker, kronecker_smul, smul_smul]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, h.right_sandwich, k.right_sandwich,
      smul_kronecker, kronecker_smul, smul_smul]

/-- A recursively indexed tensor register; it has the usual tensor-product
basis and does not replace matrices by a scalar surrogate. -/
@[reducible] def Register (ι : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => ι × Register ι n

instance registerFintype : (n : ℕ) → Fintype (Register ι n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 => @instFintypeProd ι (Register ι n) _ (registerFintype n)

instance registerDecidableEq : (n : ℕ) → DecidableEq (Register ι n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n+1 => @instDecidableEqProd ι (Register ι n) _ (registerDecidableEq n)

/-- Ordinary Kronecker tensor powers of an actual matrix. -/
def tensorPower (A : Matrix ι ι ℂ) : (n : ℕ) → Matrix (Register ι n) (Register ι n) ℂ
  | 0 => 1
  | n+1 => A ⊗ₖ tensorPower A n

omit [DecidableEq ι] in
theorem tensorPower_positive {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (n : ℕ) :
    (tensorPower A n).PosSemidef := by
  induction n with
  | zero => exact .one
  | succ n ih => exact hA.kronecker ih

omit [DecidableEq ι] in
theorem tensorPower_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) (n : ℕ) :
    (tensorPower A n).PosDef := by
  induction n with
  | zero => exact .one
  | succ n ih => exact hA.kronecker ih

omit [DecidableEq ι] in
theorem tensorPower_trace (A : Matrix ι ι ℂ) (n : ℕ) :
    (tensorPower A n).trace=A.trace^n := by
  induction n with
  | zero => simp [tensorPower, Register, trace, Matrix.diag]
  | succ n ih => rw [tensorPower, trace_kronecker, ih, pow_succ']

omit [Fintype ι] [DecidableEq ι] in
theorem tensorPower_smul (A : Matrix ι ι ℂ) (t : ℝ) (n : ℕ) :
    tensorPower (t • A) n=t^n • tensorPower A n := by
  induction n with
  | zero => simp [tensorPower]
  | succ n ih => rw [tensorPower, ih, smul_kronecker, kronecker_smul,
      smul_smul, ← pow_succ']; rfl

omit [DecidableEq ι] in
theorem PurePair.tensorPower {P Q : Matrix ι ι ℂ} {z : ℝ}
    (h : PurePair P Q z) (n : ℕ) :
    PurePair (tensorPower P n) (tensorPower Q n) (z^n) := by
  induction n with
  | zero =>
    constructor <;> simp [TensorTesting.tensorPower, Register, trace, Matrix.diag, IsHermitian]
  | succ n ih => simpa only [TensorTesting.tensorPower, pow_succ'] using h.kronecker ih

/-- A joint convex decomposition into pairs of rank-one states of the same
squared overlap. The decomposition is a mathematical certificate, not a
testing inequality assumed at the input. -/
inductive PureMixture (z : ℝ) : Matrix ι ι ℂ → Matrix ι ι ℂ → Prop
  | atom {P Q} (h : PurePair P Q z) : PureMixture z P Q
  | convex {P Q R S} (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
      (h : PureMixture z P Q) (k : PureMixture z R S) :
      PureMixture z ((1-t) • P+t • R) ((1-t) • Q+t • S)

theorem testError_convex (E P Q R S : Matrix ι ι ℂ) (t : ℝ) :
    testError E ((1-t) • P+t • R) ((1-t) • Q+t • S) =
      (1-t)*testError E P Q+t*testError E R S := by
  simp only [testError, add_mul, smul_mul_assoc, trace_add, trace_smul,
    Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
  ring

theorem PureMixture.testError_lower {P Q : Matrix ι ι ℂ} {z : ℝ}
    (h : PureMixture z P Q) (hz : z < 1) {E : Matrix ι ι ℂ} (hE : IsEffect E) :
    (1-Real.sqrt (1-z))/2 ≤ testError E P Q := by
  induction h with
  | atom h => exact h.testError_lower hz hE
  | convex t ht ht1 h k ih ik =>
    rw [testError_convex]
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ht1)
    have h2 := mul_le_mul_of_nonneg_left ik ht
    nlinarith

theorem PureMixture.optimalError_lower {P Q : Matrix ι ι ℂ} {z : ℝ}
    (h : PureMixture z P Q) (hz : z < 1) :
    (1-Real.sqrt (1-z))/2 ≤ optimalError P Q :=
  le_optimalError (fun _ hE => h.testError_lower hz hE)

omit [DecidableEq ι] [DecidableEq κ] in
theorem PureMixture.kronecker {P Q : Matrix ι ι ℂ} {R S : Matrix κ κ ℂ}
    {z w : ℝ} (h : PureMixture z P Q) (k : PureMixture w R S) :
    PureMixture (z*w) (P ⊗ₖ R) (Q ⊗ₖ S) := by
  induction h with
  | atom h =>
    induction k with
    | atom k => exact .atom (h.kronecker k)
    | convex t ht ht1 k l ih il =>
      simpa only [kronecker_add, kronecker_smul] using PureMixture.convex t ht ht1 ih il
  | convex t ht ht1 h l ih il =>
    simpa only [add_kronecker, smul_kronecker] using PureMixture.convex t ht ht1 ih il

omit [DecidableEq ι] in
theorem PureMixture.tensorPower {P Q : Matrix ι ι ℂ} {z : ℝ}
    (h : PureMixture z P Q) (n : ℕ) :
    PureMixture (z^n) (tensorPower P n) (tensorPower Q n) := by
  induction n with
  | zero =>
    apply PureMixture.atom
    constructor <;> simp [TensorTesting.tensorPower, Register, trace, Matrix.diag, IsHermitian]
  | succ n ih => simpa only [TensorTesting.tensorPower, pow_succ'] using h.kronecker ih

omit [DecidableEq ι] in
theorem tensorPower_dominance {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hBA : (B-A).PosSemidef) (n : ℕ) :
    (tensorPower B n-tensorPower A n).PosSemidef := by
  induction n with
  | zero => simpa only [tensorPower, sub_self] using
      (Matrix.PosSemidef.zero : (0 : Matrix (Register ι 0) (Register ι 0) ℂ).PosSemidef)
  | succ n ih =>
    have hp := (hBA.kronecker (tensorPower_positive hB n)).add (hA.kronecker ih)
    change (B ⊗ₖ tensorPower B n-A ⊗ₖ tensorPower A n).PosSemidef
    have he : B ⊗ₖ tensorPower B n-A ⊗ₖ tensorPower A n =
        (B-A) ⊗ₖ tensorPower B n+A ⊗ₖ (tensorPower B n-tensorPower A n) := by
      apply Matrix.ext
      intro ⟨i,k⟩ ⟨j,l⟩
      change B i j*tensorPower B n k l-A i j*tensorPower A n k l =
        (B i j-A i j)*tensorPower B n k l+
          A i j*(tensorPower B n k l-tensorPower A n k l)
      ring
    rw [he]
    exact hp

theorem testError_dominance_upper {E ρ σ P Q : Matrix ι ι ℂ} {w : ℝ}
    (hE : IsEffect E) (hw : w ≤ 1) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hρt : ρ.trace.re=1) (hσt : σ.trace.re=1)
    (hPt : P.trace.re=1) (hQt : Q.trace.re=1)
    (hρ : (ρ-w • P).PosSemidef) (hσ : (σ-w • Q).PosSemidef) :
    testError E ρ σ ≤ testError E P Q+(1-w) := by
  have hEc : IsEffect (1-E) := ⟨hE.2, by simpa using hE.1⟩
  have hl := (effect_expectation_bounds hEc hρ).2
  have hr := (effect_expectation_bounds hE hσ).2
  simp only [trace_sub, trace_smul, Complex.sub_re, Complex.real_smul,
    Complex.re_ofReal_mul, hρt, hσt, hPt, hQt, mul_one] at hl hr
  have he : testError E ρ σ = w*testError E P Q+
      testError E (ρ-w • P) (σ-w • Q) := by
    simp only [testError, sub_mul, smul_mul_assoc, trace_sub, trace_smul,
      Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul]
    ring
  have hb : testError E (ρ-w • P) (σ-w • Q) ≤ 1-w := by
    unfold testError
    linarith
  have hn := testError_nonnegative hE hP hQ
  have hm := mul_nonneg (sub_nonneg.mpr hw) hn
  rw [he]
  nlinarith

/-- Positive residual mass bounds the loss of optimal discrimination. This
uses actual effects and matrix order, not an assumed trace-distance bound. -/
theorem optimalError_dominance_upper {ρ σ P Q : Matrix ι ι ℂ} {w : ℝ}
    (hw : w ≤ 1) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hρp : ρ.PosSemidef) (hσp : σ.PosSemidef)
    (hρt : ρ.trace.re=1) (hσt : σ.trace.re=1)
    (hPt : P.trace.re=1) (hQt : Q.trace.re=1)
    (hρ : (ρ-w • P).PosSemidef) (hσ : (σ-w • Q).PosSemidef) :
    optimalError ρ σ ≤ optimalError P Q+(1-w) := by
  have hb : optimalError ρ σ-(1-w) ≤ optimalError P Q := by
    apply le_optimalError
    intro E hE
    have hlo := optimalError_le_testError hE hρp hσp
    have hhi := testError_dominance_upper hE hw hP hQ hρt hσt hPt hQt hρ hσ
    linarith
  linarith

end
end InformationUnification.TensorTesting
