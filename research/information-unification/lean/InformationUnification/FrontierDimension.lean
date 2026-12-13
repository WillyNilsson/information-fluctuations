import InformationUnification.Frontier
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Matrix commutators and the dimension of an irreducible spectral triple

The dimension argument uses complex matrix spaces and the nondegenerate
trace pairing. No differentiability or manifold assumption is needed.
This is standard additive Deligne--Simpson/Scott-type dimension machinery,
formalized here as a bridge in the frontier proof, not a novelty claim.
For context see W. Crawley-Boevey, "On matrices in prescribed conjugacy
classes with no common invariant subspace and sum zero", Duke Math. J.
118 (2003), https://arxiv.org/abs/math/0103101.
-/

namespace InformationUnification.FrontierDimension

open Matrix Finset Module
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Commutation with a fixed matrix, as an actual complex linear map. -/
def commMap (A : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := X * A - A * X
  map_add' X Y := by simp [add_mul, mul_add]; abel
  map_smul' c X := by simp [smul_sub]

@[simp] theorem commMap_apply (A X : Matrix n n ℂ) :
    commMap A X = X * A - A * X := rfl

/-- The complex bilinear trace pairing, without a positivity assumption. -/
def tracePairing : LinearMap.BilinForm ℂ (Matrix n n ℂ) where
  toFun X :=
    { toFun := fun Y => (X * Y).trace
      map_add' := fun Y Z => by simp [Matrix.mul_add]
      map_smul' := fun c Y => by simp }
  map_add' X Y := by ext Z; simp [Matrix.add_mul]
  map_smul' c X := by ext Y; simp

@[simp] theorem tracePairing_apply (X Y : Matrix n n ℂ) :
    tracePairing X Y = (X * Y).trace := rfl

theorem tracePairing_nondegenerate :
    (tracePairing (n := n)).Nondegenerate := by
  constructor
  · intro X hX
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro Y
    simpa using hX Y
  · intro X hX
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro Y
    simpa using hX Y

theorem tracePairing_commMap (A X Y : Matrix n n ℂ) :
    tracePairing (commMap A X) Y = -tracePairing X (commMap A Y) := by
  simp only [tracePairing_apply, commMap_apply, sub_mul, mul_sub, trace_sub,
    ← Matrix.mul_assoc]
  rw [← Matrix.trace_mul_cycle X Y A]
  ring

variable {ι : Type*} [Fintype ι]

/-- All matrices commuting with a finite family. -/
def commonCentralizer (A : ι → Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) :=
  ⨅ i, (commMap (A i)).ker

omit [Fintype ι] in
@[simp] theorem mem_commonCentralizer (A : ι → Matrix n n ℂ) (X : Matrix n n ℂ) :
    X ∈ commonCentralizer A ↔ ∀ i, X * A i = A i * X := by
  simp [commonCentralizer, LinearMap.mem_ker, sub_eq_zero]

/-- The product of the actual commutator images. -/
abbrev OrbitProduct (A : ι → Matrix n n ℂ) :=
  ∀ i, LinearMap.range (commMap (A i))

def orbitFamily (A : ι → Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] OrbitProduct A :=
  LinearMap.pi fun i => (commMap (A i)).rangeRestrict

def orbitSum (A : ι → Matrix n n ℂ) : OrbitProduct A →ₗ[ℂ] Matrix n n ℂ where
  toFun X := ∑ i, (X i : Matrix n n ℂ)
  map_add' X Y := by simp [Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.smul_sum]

omit [Fintype ι] in
@[simp] theorem orbitFamily_apply (A : ι → Matrix n n ℂ) (X : Matrix n n ℂ) (i : ι) :
    ((orbitFamily A X) i : Matrix n n ℂ) = commMap (A i) X := rfl

@[simp] theorem orbitSum_apply (A : ι → Matrix n n ℂ) (X : OrbitProduct A) :
    orbitSum A X = ∑ i, (X i : Matrix n n ℂ) := rfl

omit [Fintype ι] in
theorem ker_orbitFamily (A : ι → Matrix n n ℂ) :
    (orbitFamily A).ker = commonCentralizer A := by
  ext X
  simp [orbitFamily, commonCentralizer, LinearMap.mem_ker, funext_iff,
    Subtype.ext_iff]

theorem orbitFamily_range_le_ker_orbitSum (A : ι → Matrix n n ℂ)
    (hsum : ∑ i, A i = 0) :
    (orbitFamily A).range ≤ (orbitSum A).ker := by
  rintro Y ⟨X, rfl⟩
  change (∑ i, commMap (A i) X) = 0
  simp only [commMap_apply, Finset.sum_sub_distrib, ← Matrix.mul_sum,
    ← Matrix.sum_mul, hsum, mul_zero, zero_mul, sub_self]

/-- The trace annihilator of the sum of commutator images is exactly the
common commutant. This identifies the rank of the actual matrix sum map. -/
theorem orthogonal_range_orbitSum (A : ι → Matrix n n ℂ) :
    tracePairing.orthogonal (orbitSum A).range = commonCentralizer A := by
  classical
  ext X
  constructor
  · intro hX
    simp only [commonCentralizer, Submodule.mem_iInf, LinearMap.mem_ker]
    intro i
    apply tracePairing_nondegenerate.2
    intro Y
    have hmem : commMap (A i) Y ∈ (orbitSum A).range := by
      refine ⟨Pi.single i ((commMap (A i)).rangeRestrict Y), ?_⟩
      rw [orbitSum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    have hh := hX _ hmem
    rw [tracePairing_commMap] at hh
    exact neg_eq_zero.mp hh
  · intro hX Y hY
    have hc : ∀ i, commMap (A i) X = 0 := by
      simpa only [commonCentralizer, Submodule.mem_iInf, LinearMap.mem_ker] using hX
    obtain ⟨Z, rfl⟩ := hY
    simp only [orbitSum_apply, map_sum, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨W, hW⟩ := (Z i).property
    rw [← hW, tracePairing_commMap, hc i]
    simp

/-- The simultaneous conjugation directions lie in the kernel of the sum
map. Rank-nullity and the trace pairing give two full copies of the
dimension lost by passing to the common commutant. -/
theorem orbit_dimension_inequality (A : ι → Matrix n n ℂ)
    (hsum : ∑ i, A i = 0) :
    2 * finrank ℂ (Matrix n n ℂ) ≤
      finrank ℂ (OrbitProduct A) + 2 * finrank ℂ (commonCentralizer A) := by
  have hrank := (orbitFamily A).finrank_range_add_finrank_ker
  rw [ker_orbitFamily] at hrank
  have hsumrank := (orbitSum A).finrank_range_add_finrank_ker
  have htrace := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := tracePairing (n := n)) (orbitSum A).range
  rw [orthogonal_range_orbitSum, tracePairing_nondegenerate.ker_eq_bot,
    inf_bot_eq, finrank_bot, add_zero] at htrace
  have hle := Submodule.finrank_mono (orbitFamily_range_le_ker_orbitSum A hsum)
  omega

/-- An actual matrix-family version of the orbit-dimension inequality.
It applies even without Hermitian assumptions. -/
theorem centralizer_dimension_inequality (A : ι → Matrix n n ℂ)
    (hsum : ∑ i, A i = 0) :
    (∑ i, finrank ℂ (commMap (A i)).ker) + 2 * finrank ℂ (Matrix n n ℂ) ≤
      Fintype.card ι * finrank ℂ (Matrix n n ℂ) +
        2 * finrank ℂ (commonCentralizer A) := by
  have ho := orbit_dimension_inequality A hsum
  have hp : finrank ℂ (OrbitProduct A) = ∑ i, finrank ℂ (commMap (A i)).range :=
    Module.finrank_pi_fintype ℂ
  have hs : (∑ i, finrank ℂ (commMap (A i)).range) +
      (∑ i, finrank ℂ (commMap (A i)).ker) =
        Fintype.card ι * finrank ℂ (Matrix n n ℂ) := by
    rw [← Finset.sum_add_distrib]
    simp [LinearMap.finrank_range_add_finrank_ker]
  rw [hp] at ho
  omega

omit [Fintype ι] in
theorem commonCentralizer_finrank_of_scalar [Nonempty n]
    (A : ι → Matrix n n ℂ)
    (hirr : ∀ X : Matrix n n ℂ, (∀ i, X * A i = A i * X) →
      ∃ c : ℂ, X = c • (1 : Matrix n n ℂ)) :
    finrank ℂ (commonCentralizer A) = 1 := by
  have hc : commonCentralizer A = ℂ ∙ (1 : Matrix n n ℂ) := by
    ext X
    constructor
    · intro hX
      obtain ⟨c, rfl⟩ := hirr X ((mem_commonCentralizer A X).mp hX)
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    · intro hX
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hX
      apply (mem_commonCentralizer A _).mpr
      intro i
      simp
  rw [hc]
  exact finrank_span_singleton one_ne_zero

/-- The centralizer upper bound for an irreducible matrix triple whose
sum is zero. Irreducibility is stated as the exact common-commutant
criterion; the bound is derived, not supplied as a hypothesis. -/
theorem centralizer_triple_bound [Nonempty n]
    (A : Fin 3 → Matrix n n ℂ) (hsum : ∑ i, A i = 0)
    (hirr : ∀ X : Matrix n n ℂ, (∀ i, X * A i = A i * X) →
      ∃ c : ℂ, X = c • (1 : Matrix n n ℂ)) :
    (∑ i, finrank ℂ (commMap (A i)).ker) ≤ (Fintype.card n)^2 + 2 := by
  have h := centralizer_dimension_inequality A hsum
  rw [commonCentralizer_finrank_of_scalar A hirr] at h
  simp only [Fintype.card_fin, Module.finrank_matrix, Module.finrank_self,
    mul_one] at h
  nlinarith

section SpectralCounting

variable {α : Type*} [DecidableEq α]

omit [DecidableEq n] in
/-- Cauchy--Schwarz for the actual multiplicities of a finite map. -/
theorem cardinality_sq_le_levels_mul_equalPairs (values : n → α) :
    (Fintype.card n)^2 ≤ (Finset.univ.image values).card *
      Fintype.card {p : n × n // values p.1 = values p.2} := by
  classical
  let S := Finset.univ.image values
  let P := (Finset.univ : Finset (n × n)).filter (fun p => values p.1 = values p.2)
  let m := fun a => ((Finset.univ : Finset n).filter (fun i => values i = a)).card
  have hsum : Fintype.card n = ∑ a ∈ S, m a := by
    simpa only [Finset.card_univ] using
      (Finset.card_eq_sum_card_image values (Finset.univ : Finset n))
  have hfiber (a : α) :
      P.filter (fun p => values p.1 = a) =
        ((Finset.univ : Finset n).filter (fun i => values i = a)) ×ˢ
        ((Finset.univ : Finset n).filter (fun i => values i = a)) := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨he, h₁⟩
      exact ⟨h₁, he.symm.trans h₁⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁.trans h₂.symm, h₁⟩
  have hp : P.card = ∑ a ∈ S, m a ^ 2 := by
    calc
      P.card = ∑ a ∈ S, (P.filter (fun p => values p.1 = a)).card :=
        Finset.card_eq_sum_card_fiberwise (fun p _ =>
          Finset.mem_image_of_mem values (Finset.mem_univ p.1))
      _ = _ := by simp only [hfiber, Finset.card_product, m, pow_two]
  have hc : Fintype.card {p : n × n // values p.1 = values p.2} = P.card := by
    simp [P, Fintype.card_subtype]
  rw [hc, hp, hsum]
  exact sq_sum_le_card_mul_sum_sq

/-- Arbitrary coefficients on equal-eigenvalue matrix entries, extended
by zero elsewhere. -/
def diagonalCentralizerMap (values : n → ℝ) :
    ({p : n × n // values p.1 = values p.2} → ℂ) →ₗ[ℂ] Matrix n n ℂ where
  toFun v i j := if h : values i = values j then v ⟨(i, j), h⟩ else 0
  map_add' v w := by
    ext i j
    change (if h : values i = values j then (v + w) ⟨(i, j), h⟩ else 0) =
      (if h : values i = values j then v ⟨(i, j), h⟩ else 0) +
        (if h : values i = values j then w ⟨(i, j), h⟩ else 0)
    by_cases h : values i = values j <;> simp [h]
  map_smul' c v := by
    ext i j
    change (if h : values i = values j then (c • v) ⟨(i, j), h⟩ else 0) =
      c • (if h : values i = values j then v ⟨(i, j), h⟩ else 0)
    by_cases h : values i = values j <;> simp [h]

omit [Fintype n] [DecidableEq n] in
@[simp] theorem diagonalCentralizerMap_apply (values : n → ℝ)
    (v : {p : n × n // values p.1 = values p.2} → ℂ) (i j : n) :
    diagonalCentralizerMap values v i j =
      if h : values i = values j then v ⟨(i, j), h⟩ else 0 := rfl

omit [Fintype n] [DecidableEq n] in
theorem diagonalCentralizerMap_injective (values : n → ℝ) :
    Function.Injective (diagonalCentralizerMap values) := by
  intro v w h
  funext p
  have hp := congrArg (fun M : Matrix n n ℂ => M p.val.1 p.val.2) h
  simpa only [diagonalCentralizerMap_apply, dif_pos p.property] using hp

theorem diagonalCentralizerMap_commutes (values : n → ℝ)
    (v : {p : n × n // values p.1 = values p.2} → ℂ) :
    commMap (Matrix.diagonal (fun i => (values i : ℂ))) (diagonalCentralizerMap values v) = 0 := by
  apply sub_eq_zero.mpr
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : values i = values j
  · simp [h, mul_comm]
  · simp [h]

/-- The centralizer of an actual Hermitian matrix contains all matrix
entries within its equal-eigenvalue blocks. -/
theorem equalPairs_le_centralizer_finrank {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    Fintype.card {p : n × n // hA.eigenvalues p.1 = hA.eigenvalues p.2} ≤
      finrank ℂ (commMap A).ker := by
  let e := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary
  let f := e.toAlgEquiv.toLinearEquiv.toLinearMap.comp (diagonalCentralizerMap hA.eigenvalues)
  have hf (v : {p : n × n // hA.eigenvalues p.1 = hA.eigenvalues p.2} → ℂ) :
      f v ∈ (commMap A).ker := by
    change e (diagonalCentralizerMap hA.eigenvalues v) * A -
      A * e (diagonalCentralizerMap hA.eigenvalues v) = 0
    have hdiag : e (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) = A :=
      hA.spectral_theorem.symm
    calc
      _ = e (diagonalCentralizerMap hA.eigenvalues v) *
          e (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) -
        e (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) *
          e (diagonalCentralizerMap hA.eigenvalues v) := by rw [hdiag]
      _ = 0 := by
        rw [← map_mul, ← map_mul, ← map_sub]
        change e (commMap _ _) = 0
        rw [diagonalCentralizerMap_commutes, map_zero]
  let g := f.codRestrict (commMap A).ker hf
  have hg : Function.Injective g := by
    intro v w h
    apply diagonalCentralizerMap_injective hA.eigenvalues
    apply e.injective
    exact congrArg Subtype.val h
  have hd := LinearMap.finrank_le_finrank_of_injective hg
  simpa only [Module.finrank_pi] using hd

/-- The lower centralizer-dimension bound is obtained directly from the
spectral theorem and multiplicity counting. -/
theorem card_sq_le_levels_mul_centralizer {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (Fintype.card n)^2 ≤ (Finset.univ.image hA.eigenvalues).card *
      finrank ℂ (commMap A).ker :=
  (cardinality_sq_le_levels_mul_equalPairs hA.eigenvalues).trans
    (Nat.mul_le_mul_left _ (equalPairs_le_centralizer_finrank hA))

end SpectralCounting

/-- Actual Hermitian triples with at most three, three and two spectral
levels and scalar common commutant act in dimension at most three. -/
theorem hermitian_three_three_two_dimension_bound [Nonempty n]
    (A : Fin 3 → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian)
    (hsum : ∑ i, A i = 0)
    (hirr : ∀ X : Matrix n n ℂ, (∀ i, X * A i = A i * X) →
      ∃ c : ℂ, X = c • (1 : Matrix n n ℂ))
    (h₀ : (Finset.univ.image (hA 0).eigenvalues).card ≤ 3)
    (h₁ : (Finset.univ.image (hA 1).eigenvalues).card ≤ 3)
    (h₂ : (Finset.univ.image (hA 2).eigenvalues).card ≤ 2) :
    Fintype.card n ≤ 3 := by
  have hupper := centralizer_triple_bound A hsum hirr
  have hlow₀ := (card_sq_le_levels_mul_centralizer (hA 0)).trans
    (Nat.mul_le_mul_right _ h₀)
  have hlow₁ := (card_sq_le_levels_mul_centralizer (hA 1)).trans
    (Nat.mul_le_mul_right _ h₁)
  have hlow₂ := (card_sq_le_levels_mul_centralizer (hA 2)).trans
    (Nat.mul_le_mul_right _ h₂)
  apply InformationUnification.Frontier.three_level_dimension_bound (Fintype.card n)
    (finrank ℂ (commMap (A 0)).ker) (finrank ℂ (commMap (A 1)).ker)
    (finrank ℂ (commMap (A 2)).ker)
  · exact_mod_cast hlow₀
  · exact_mod_cast hlow₁
  · exact_mod_cast hlow₂
  · have hh : finrank ℂ (commMap (A 0)).ker + finrank ℂ (commMap (A 1)).ker +
        finrank ℂ (commMap (A 2)).ker ≤ (Fintype.card n)^2 + 2 := by
      simpa [Fin.sum_univ_succ, add_assoc] using hupper
    exact_mod_cast hh

/-- Irreducibility in its usual invariant-subspace formulation. -/
def IrreducibleFamily (A : ι → Matrix n n ℂ) : Prop :=
  ∀ W : Submodule ℂ (n → ℂ),
    (∀ i, ∀ v ∈ W, (A i).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

omit [Fintype ι] in
/-- The finite-dimensional complex Schur argument: an eigenspace of a
commuting matrix is common invariant, hence is the whole space. -/
theorem scalar_commutant_of_irreducible [Nonempty n]
    (A : ι → Matrix n n ℂ) (hirr : IrreducibleFamily A)
    (X : Matrix n n ℂ) (hX : ∀ i, X * A i = A i * X) :
    ∃ c : ℂ, X = c • (1 : Matrix n n ℂ) := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue X.mulVecLin
  have hinv : ∀ i, ∀ v ∈ (Module.End.eigenspace X.mulVecLin c),
      (A i).mulVec v ∈ (Module.End.eigenspace X.mulVecLin c) := by
    intro i v hv
    apply Module.End.mem_eigenspace_iff.mpr
    have hv' := Module.End.mem_eigenspace_iff.mp hv
    change X.mulVec v = c • v at hv'
    change X.mulVec ((A i).mulVec v) = c • (A i).mulVec v
    calc
      _ = (X * A i).mulVec v := Matrix.mulVec_mulVec v X (A i)
      _ = (A i * X).mulVec v := by rw [hX i]
      _ = (A i).mulVec (X.mulVec v) := (Matrix.mulVec_mulVec v (A i) X).symm
      _ = _ := by rw [hv', Matrix.mulVec_smul]
  have htop : (Module.End.eigenspace X.mulVecLin c) = ⊤ :=
    (hirr _ hinv).resolve_left hc
  refine ⟨c, Matrix.mulVec_injective ?_⟩
  funext v
  have hv : v ∈ (Module.End.eigenspace X.mulVecLin c) := by rw [htop]; trivial
  have hv' := Module.End.mem_eigenspace_iff.mp hv
  simpa only [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec] using hv'

theorem eigenvalue_levels_card_eq_spectrum_ncard {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    (Finset.univ.image hA.eigenvalues).card = (spectrum ℝ A).ncard := by
  have hset : (↑(Finset.univ.image hA.eigenvalues) : Set ℝ) =
      Set.range hA.eigenvalues := by simp
  rw [hA.spectrum_real_eq_range_eigenvalues, ← hset, Set.ncard_coe_finset]

/-- The dimension theorem stated directly using the actual spectra. -/
theorem hermitian_spectral_triple_dimension_bound [Nonempty n]
    (A : Fin 3 → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian)
    (hsum : ∑ i, A i = 0)
    (hirr : ∀ X : Matrix n n ℂ, (∀ i, X * A i = A i * X) →
      ∃ c : ℂ, X = c • (1 : Matrix n n ℂ))
    (h₀ : (spectrum ℝ (A 0)).ncard ≤ 3)
    (h₁ : (spectrum ℝ (A 1)).ncard ≤ 3)
    (h₂ : (spectrum ℝ (A 2)).ncard ≤ 2) :
    Fintype.card n ≤ 3 := by
  apply hermitian_three_three_two_dimension_bound A hA hsum hirr
  · simpa only [eigenvalue_levels_card_eq_spectrum_ncard] using h₀
  · simpa only [eigenvalue_levels_card_eq_spectrum_ncard] using h₁
  · simpa only [eigenvalue_levels_card_eq_spectrum_ncard] using h₂

/-- Every irreducible Hermitian triple summing to zero, with spectral
cardinalities at most (3,3,2), acts on a space of dimension at most three.
All hypotheses refer to the actual matrices and their invariant subspaces. -/
theorem irreducible_hermitian_triple_dimension_bound
    (A : Fin 3 → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian)
    (hsum : ∑ i, A i = 0) (hirr : IrreducibleFamily A)
    (h₀ : (spectrum ℝ (A 0)).ncard ≤ 3)
    (h₁ : (spectrum ℝ (A 1)).ncard ≤ 3)
    (h₂ : (spectrum ℝ (A 2)).ncard ≤ 2) :
    Fintype.card n ≤ 3 := by
  cases isEmpty_or_nonempty n with
  | inl hn =>
    let _ : IsEmpty n := hn
    simp
  | inr hn =>
    let _ : Nonempty n := hn
    exact hermitian_spectral_triple_dimension_bound A hA hsum
      (scalar_commutant_of_irreducible A hirr) h₀ h₁ h₂

end
end InformationUnification.FrontierDimension
