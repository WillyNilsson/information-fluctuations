import InformationUnification.QuantumBudgetPSD
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.IntermediateValue

/-!
# Actual Fourier pure-state ensembles in every finite dimension

The definitions use complex density matrices and the standard additive
character of `ZMod N`. Capacity and Petz moments are the original matrix
definitions from `Channel`; the required spectral identities are proved.
-/

namespace InformationUnification.QuantumFourier
set_option backward.isDefEq.respectTransparency false
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

section Diagonal
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Diagonal matrices as a star algebra homomorphism. -/
def diagonalHom : (n → ℂ) →⋆ₐ[ℂ] Matrix n n ℂ where
  toAlgHom := Matrix.diagonalAlgHom ℂ
  map_star' q := by
    change diagonal (star q) = (diagonal q).conjTranspose
    rw [diagonal_conjTranspose]

private theorem scalar_real_spectrum (r : ℝ) : spectrum ℝ (r:ℂ) = {r} := by
  ext x
  simp only [spectrum.mem_iff, isUnit_iff_ne_zero, not_not, Set.mem_singleton_iff]
  change ((x:ℂ)-(r:ℂ)=0 ↔ x=r)
  rw [sub_eq_zero, Complex.ofReal_inj]

theorem cfc_diagonal_real (q : n → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun j => (q j : ℂ))) =
      diagonal (fun j => (f (q j) : ℂ)) := by
  have hs : (⋃ j, spectrum ℝ (q j:ℂ)) = Set.range q := by
    ext r
    simp [scalar_real_spectrum, Set.mem_range, eq_comm]
  have hspec : ContinuousOn f (spectrum ℝ (fun j => (q j:ℂ))) := by
    rw [Pi.spectrum_eq, hs]
    exact (Set.finite_range q).continuousOn f
  have hsa : IsSelfAdjoint (fun j => (q j:ℂ)) := by
    change star (fun j => (q j:ℂ)) = fun j => (q j:ℂ)
    ext j
    simp
  have hdiag : IsSelfAdjoint (diagonalHom (fun j => (q j:ℂ))) := by
    change (diagonal (fun j => (q j : ℂ))).conjTranspose = diagonal (fun j => (q j : ℂ))
    simp [diagonal_conjTranspose]
  have hc : Continuous (diagonalHom (n := n)) := by
    change Continuous (diagonal : (n → ℂ) → Matrix n n ℂ)
    fun_prop
  have hh := (diagonalHom (n := n)).map_cfc f (fun j => (q j:ℂ)) hspec hc hsa hdiag
  rw [cfc_map_pi (S := ℂ) f (fun j => (q j:ℂ))
    (hs ▸ (Set.finite_range q).continuousOn f) hsa
    (fun j => by simp [IsSelfAdjoint])] at hh
  have he (r : ℝ) : cfc f (r:ℂ) = (f r:ℂ) := by
    change cfc f (algebraMap ℝ ℂ r) = algebraMap ℝ ℂ (f r)
    exact cfc_algebraMap r f
  simpa [diagonalHom, he] using hh.symm

theorem cfc_projection {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (hid : P*P=P) (f : ℝ → ℝ) :
    cfc f P = algebraMap ℝ (Matrix n n ℂ) (f 0) + (f 1-f 0) • P := by
  have hp : IsIdempotentElem P := hid
  calc
    cfc f P = cfc (fun x : ℝ => f 0+(f 1-f 0)*x) P := by
      apply cfc_congr
      intro x hx
      have hh := hp.spectrum_subset ℝ hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
      rcases hh with rfl | rfl <;> ring
    _ = _ := by
      rw [cfc_const_add _ _ P (by fun_prop) hP.isSelfAdjoint,
        cfc_const_mul_id _ P hP.isSelfAdjoint]

end Diagonal

variable {N : ℕ} [NeZero N]

/-- Uniform prior on the Fourier labels. -/
def prior : ZMod N → ℝ := fun _ => 1/N

/-- A state vector with a prescribed diagonal distribution and Fourier phases. -/
def vector (q : ZMod N → ℝ) (x j : ZMod N) : ℂ :=
  (sqrt (q j):ℂ) * ZMod.stdAddChar (x*j)

/-- The actual rank-one complex output matrices. -/
def state (q : ZMod N → ℝ) (x : ZMod N) : Matrix (ZMod N) (ZMod N) ℂ :=
  vecMulVec (vector q x) (star (vector q x))

/-- Intended output average, proved equal to the actual mixture below. -/
def average (q : ZMod N → ℝ) : Matrix (ZMod N) (ZMod N) ℂ :=
  diagonal (fun j => (q j:ℂ))

/-- Shannon entropy in natural units. -/
def entropy (q : ZMod N → ℝ) : ℝ := -∑ j, q j*log (q j)

omit [NeZero N] in
theorem prior_nonneg : ∀ x : ZMod N, 0 ≤ prior x := by
  intro x
  unfold prior
  positivity

theorem prior_sum : ∑ x : ZMod N, prior x = 1 := by
  simp [prior, ZMod.card, NeZero.ne N]

theorem character_star (z : ZMod N) :
    star (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

theorem character_orthogonality (t : ZMod N) :
    (∑ x : ZMod N, ZMod.stdAddChar (t*x)) = if t=0 then (N:ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

theorem state_apply (q : ZMod N → ℝ) (x i j : ZMod N) :
    state q x i j = (sqrt (q i):ℂ)*(sqrt (q j):ℂ)*ZMod.stdAddChar (x*(i-j)) := by
  change ((sqrt (q i):ℂ)*ZMod.stdAddChar (x*i)) *
    star ((sqrt (q j):ℂ)*ZMod.stdAddChar (x*j)) = _
  rw [star_mul, character_star]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [show x*(i-j)=x*i+ -(x*j) by ring, AddChar.map_add_eq_mul]
  ring

theorem state_diagonal (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j) (x j : ZMod N) :
    state q x j j = (q j:ℂ) := by
  rw [state_apply]
  simp only [sub_self, mul_zero, AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_mul]
  rw [mul_self_sqrt (hq j)]

theorem state_posSemidef (q : ZMod N → ℝ) (x : ZMod N) :
    (state q x).PosSemidef := posSemidef_vecMulVec_self_star _

theorem state_trace (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j) (hunit : ∑ j, q j = 1)
    (x : ZMod N) : (state q x).trace = 1 := by
  unfold Matrix.trace Matrix.diag
  simp_rw [state_diagonal q hq]
  rw [← Complex.ofReal_sum, hunit]
  simp

theorem state_idempotent (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hunit : ∑ j, q j = 1) (x : ZMod N) : state q x * state q x = state q x := by
  have hh : star (vector q x) ⬝ᵥ vector q x = 1 := by
    rw [dotProduct_comm, ← trace_vecMulVec]
    exact state_trace q hq hunit x
  unfold state
  rw [vecMulVec_mul_vecMulVec, hh, one_smul]

theorem sum_state_apply (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j) (i j : ZMod N) :
    (∑ x : ZMod N, state q x i j) = if i=j then (N:ℂ)*(q i:ℂ) else 0 := by
  simp_rw [state_apply]
  rw [← mul_sum]
  have ho : (∑ x : ZMod N, ZMod.stdAddChar (x*(i-j))) =
      if i-j=0 then (N:ℂ) else 0 := by
    simpa only [mul_comm] using character_orthogonality (i-j)
  rw [ho]
  by_cases hij : i=j
  · subst j
    simp [← Complex.ofReal_mul, mul_self_sqrt (hq i), mul_comm]
  · simp [hij, sub_ne_zero.mpr hij]

theorem actual_average (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j) :
    Channel.averageState prior (state q) = average q := by
  ext i j
  simp only [Channel.averageState, Matrix.sum_apply, Matrix.smul_apply, prior, average]
  rw [← smul_sum, sum_state_apply q hq]
  by_cases hij : i=j
  · subst j
    simp [Complex.real_smul, NeZero.ne (N:ℂ)]
  · simp [hij]

omit [NeZero N] in
theorem average_posDef (q : ZMod N → ℝ) (hq : ∀ j, 0 < q j) : (average q).PosDef := by
  apply PosDef.diagonal
  intro j
  exact Complex.zero_lt_real.mpr (hq j)

theorem state_log_zero (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hunit : ∑ j, q j = 1) (x : ZMod N) : CFC.log (state q x) = 0 := by
  unfold CFC.log
  rw [cfc_projection (state_posSemidef q x).isHermitian (state_idempotent q hq hunit x)]
  simp

theorem state_rpow (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hunit : ∑ j, q j = 1) (x : ZMod N) (t : ℝ) (ht : 0 ≤ t) :
    (state q x)^(1+t) = state q x := by
  rw [CFC.rpow_eq_cfc_real (state_posSemidef q x).nonneg,
    cfc_projection (state_posSemidef q x).isHermitian (state_idempotent q hq hunit x)]
  simp [Real.zero_rpow (show 1+t≠0 by linarith)]

theorem average_log (q : ZMod N → ℝ) :
    CFC.log (average q) = diagonal (fun j => (log (q j):ℂ)) := cfc_diagonal_real q Real.log

theorem average_rpow (q : ZMod N → ℝ) (hq : ∀ j, 0 < q j) (t : ℝ) :
    (average q)^t = diagonal (fun j => (((q j)^t:ℝ):ℂ)) := by
  rw [CFC.rpow_eq_cfc_real (average_posDef q hq).posSemidef.nonneg]
  exact cfc_diagonal_real q (fun r => r^t)

theorem row_trace_diagonal (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j)
    (x : ZMod N) (f : ZMod N → ℝ) :
    (state q x * diagonal (fun j => (f j:ℂ))).trace.re = ∑ j, q j*f j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, state_diagonal q hq,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]

theorem row_relativeEntropy (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hunit : ∑ j, q j = 1) (x : ZMod N) :
    Quantum.relativeEntropy (state q x) (average q) = entropy q := by
  unfold Quantum.relativeEntropy
  rw [state_log_zero q hq hunit, average_log, zero_sub, mul_neg, trace_neg, Complex.neg_re,
    row_trace_diagonal q hq]
  rfl

/-- This actual matrix ensemble globally attains capacity `H(q)`. -/
theorem capacity_attained (q : ZMod N → ℝ) (hq : ∀ j, 0 < q j)
    (hunit : ∑ j, q j = 1) :
    Channel.information prior (state q) = entropy q ∧
      ∀ p : ZMod N → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x = 1) →
        Channel.information p (state q) ≤ Channel.information prior (state q) := by
  apply QuantumBudgetPSD.balanced_maximizes_information prior (state q) (entropy q)
    prior_nonneg prior_sum (state_posSemidef q) (state_trace q (fun j => (hq j).le) hunit)
  · rw [actual_average q (fun j => (hq j).le)]
    exact average_posDef q hq
  · intro x
    rw [actual_average q (fun j => (hq j).le)]
    exact row_relativeEntropy q (fun j => (hq j).le) hunit x

theorem row_petzMoment (q : ZMod N → ℝ) (hq : ∀ j, 0 < q j)
    (hunit : ∑ j, q j = 1) (x : ZMod N) (t : ℝ) (ht : 0 ≤ t) :
    ((state q x)^(1+t) * (average q)^(-t)).trace.re = ∑ j, (q j)^(1-t) := by
  rw [state_rpow q (fun j => (hq j).le) hunit x t ht, average_rpow q hq,
    row_trace_diagonal q (fun j => (hq j).le)]
  apply sum_congr rfl
  intro j _
  rw [Real.rpow_sub (hq j), Real.rpow_one, Real.rpow_neg (hq j).le, div_eq_mul_inv]

/-- The complete nonnegative-order profile of the actual Fourier ensemble. -/
theorem petzMoment_formula (q : ZMod N → ℝ) (hq : ∀ j, 0 < q j)
    (hunit : ∑ j, q j = 1) (t : ℝ) (ht : 0 ≤ t) :
    Channel.petzMoment prior (state q) t = ∑ j, (q j)^(1-t) := by
  unfold Channel.petzMoment
  rw [actual_average q (fun j => (hq j).le)]
  simp_rw [row_petzMoment q hq hunit _ t ht]
  rw [← sum_mul, prior_sum, one_mul]

/-- In particular, the order-two moment attains the full dimension. -/
theorem orderTwo_moment (q : ZMod N → ℝ) (hq : ∀ j, 0 < q j)
    (hunit : ∑ j, q j = 1) : Channel.petzMoment prior (state q) 1 = N := by
  rw [petzMoment_formula q hq hunit 1 (by norm_num)]
  simp [ZMod.card]

/-- A continuous path from a point mass to the uniform distribution. -/
def spectrumPath (ε : ℝ) (j : ZMod N) : ℝ :=
  (1-ε)*(if j=0 then 1 else 0)+ε/N

theorem spectrumPath_sum (ε : ℝ) : ∑ j : ZMod N, spectrumPath ε j = 1 := by
  simp [spectrumPath, mul_ite, sum_add_distrib, ZMod.card]
  field_simp [NeZero.ne (N:ℝ)]
  ring

theorem spectrumPath_pos {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ j : ZMod N, 0 < spectrumPath ε j := by
  have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  have hd : 0 < ε/N := div_pos hε hN
  intro j
  unfold spectrumPath
  split_ifs <;> simp only [mul_one, mul_zero, zero_add] <;> linarith

theorem entropy_spectrumPath_continuous :
    Continuous (fun ε : ℝ => entropy (spectrumPath (N := N) ε)) := by
  have he : (fun ε : ℝ => entropy (spectrumPath (N := N) ε)) =
      (fun ε : ℝ => ∑ j : ZMod N, negMulLog (spectrumPath ε j)) := by
    funext ε
    simp [entropy, negMulLog, sum_neg_distrib]
  rw [he]
  apply continuous_finsetSum
  intro j _
  apply continuous_negMulLog.comp
  unfold spectrumPath
  fun_prop

theorem entropy_spectrumPath_zero : entropy (spectrumPath (N := N) 0) = 0 := by
  simp [entropy, spectrumPath]

theorem entropy_spectrumPath_one : entropy (spectrumPath (N := N) 1) = log N := by
  simp [entropy, spectrumPath, ZMod.card, log_inv]
  field_simp [NeZero.ne (N:ℝ)]

/-- Every strictly positive entropy up to the dimension limit is realized
by a strictly positive distribution; endpoint continuity is established. -/
theorem exists_positive_entropy (C : ℝ) (hc : 0 < C) (hupper : C ≤ log N) :
    ∃ q : ZMod N → ℝ, (∀ j, 0 < q j) ∧ (∑ j, q j = 1) ∧ entropy q = C := by
  have hmem : C ∈ Set.Icc (entropy (spectrumPath (N := N) 0))
      (entropy (spectrumPath (N := N) 1)) := by
    rw [entropy_spectrumPath_zero, entropy_spectrumPath_one]
    exact ⟨hc.le, hupper⟩
  obtain ⟨ε, hε, he⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    entropy_spectrumPath_continuous.continuousOn hmem
  have hpos : 0 < ε := by
    by_contra hn
    have hz : ε=0 := le_antisymm (not_lt.mp hn) hε.1
    subst ε
    change entropy (spectrumPath (N := N) 0) = C at he
    rw [entropy_spectrumPath_zero] at he
    linarith
  exact ⟨spectrumPath ε, spectrumPath_pos hpos hε.2, spectrumPath_sum ε, he⟩

/-- At every prescribed positive capacity up to `log N`, actual pure
Fourier outputs attain that capacity globally and have order-two moment `N`.
Their complete nonnegative-order profile is `petzMoment_formula`. -/
theorem exists_capacity_attaining_ensemble (C : ℝ) (hc : 0 < C) (hupper : C ≤ log N) :
    ∃ q : ZMod N → ℝ, (∀ j, 0 < q j) ∧ (∑ j, q j = 1) ∧
      Channel.information prior (state q) = C ∧
      (∀ p : ZMod N → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x = 1) →
        Channel.information p (state q) ≤ C) ∧
      Channel.petzMoment prior (state q) 1 = N := by
  obtain ⟨q,hq,hu,hC⟩ := exists_positive_entropy C hc hupper
  have hcap := capacity_attained q hq hu
  rw [hC] at hcap
  refine ⟨q,hq,hu,hcap.1,?_,orderTwo_moment q hq hu⟩
  intro p hp hp1
  rw [← hcap.1]
  exact hcap.2 p hp hp1

end
end InformationUnification.QuantumFourier
