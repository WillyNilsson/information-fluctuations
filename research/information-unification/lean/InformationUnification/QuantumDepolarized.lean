import InformationUnification.QuantumFourier

/-!
# Faithful Fourier ensembles and a finite physical resource

Adding a positive scalar background to the Fourier projections gives
full-rank output states with an explicit capacity and Petz profile. Their
matrix logarithms have the finite width `log(b+c)-log b`. The same actual
ensemble consequently satisfies the physical fluctuation envelopes.
-/

namespace InformationUnification.QuantumDepolarized
set_option backward.isDefEq.respectTransparency false
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "M" => Matrix (ZMod N) (ZMod N) ℂ

/-- Positive scalar background plus a Fourier pure state. -/
def state (q : ZMod N → ℝ) (b c : ℝ) (x : ZMod N) : M :=
  algebraMap ℝ M b+c • QuantumFourier.state q x

def averageWeights (q : ZMod N → ℝ) (b c : ℝ) (j : ZMod N) : ℝ := b+c*q j

def average (q : ZMod N → ℝ) (b c : ℝ) : M :=
  diagonal (fun j => (averageWeights q b c j:ℂ))

/-- Explicit Holevo capacity when `N*b+c=1`. -/
def capacity (q : ZMod N → ℝ) (b c : ℝ) : ℝ :=
  (b+c)*log (b+c)+(N-1:ℝ)*b*log b -
    ∑ j, averageWeights q b c j*log (averageWeights q b c j)

def width (b c : ℝ) : ℝ := log (b+c)-log b

def profile (q : ZMod N → ℝ) (b c t : ℝ) : ℝ :=
  ∑ j, (b^(1+t)+((b+c)^(1+t)-b^(1+t))*q j)*(averageWeights q b c j)^(-t)

theorem state_posDef (q : ZMod N → ℝ) (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c)
    (x : ZMod N) : (state q b c x).PosDef := by
  have hi : (algebraMap ℝ M b).PosDef := by
    rw [Matrix.algebraMap_eq_diagonal]
    exact PosDef.diagonal (fun _ => Complex.zero_lt_real.mpr hb)
  apply hi.add_posSemidef
  exact Matrix.nonneg_iff_posSemidef.mp (smul_nonneg hc (QuantumFourier.state_posSemidef q x).nonneg)

theorem trace_affine (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j) (hunit : ∑ j, q j=1)
    (b c : ℝ) (x : ZMod N) : (state q b c x).trace.re = (N:ℝ)*b+c := by
  unfold state
  rw [trace_add, trace_smul, QuantumFourier.state_trace q hq hunit]
  simp [Matrix.algebraMap_eq_diagonal, ZMod.card, Complex.real_smul]

theorem state_trace (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j) (hunit : ∑ j, q j=1)
    (b c : ℝ) (hnorm : (N:ℝ)*b+c=1) (x : ZMod N) : (state q b c x).trace = 1 := by
  unfold state
  rw [trace_add, trace_smul, QuantumFourier.state_trace q hq hunit]
  have he : (((N:ℝ)*b+c:ℝ):ℂ)=1 := by exact_mod_cast hnorm
  simpa [Matrix.algebraMap_eq_diagonal, ZMod.card, Complex.real_smul] using he

theorem actual_average (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j) (b c : ℝ) :
    Channel.averageState QuantumFourier.prior (state q b c) = average q b c := by
  have hh : Channel.averageState QuantumFourier.prior (state q b c) =
      algebraMap ℝ M b+c • Channel.averageState QuantumFourier.prior (QuantumFourier.state q) := by
    simp only [Channel.averageState, state, smul_add, sum_add_distrib]
    rw [← sum_smul, QuantumFourier.prior_sum, one_smul, smul_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    exact smul_comm _ _ _
  rw [hh, QuantumFourier.actual_average q hq]
  ext i j
  by_cases hij : i=j
  · subst j
    simp [QuantumFourier.average, average, averageWeights,
      Matrix.algebraMap_eq_diagonal, Complex.real_smul]
  · simp [QuantumFourier.average, average, Matrix.algebraMap_eq_diagonal, hij]

omit [NeZero N] in
theorem averageWeights_pos (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j)
    (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (j : ZMod N) : 0 < averageWeights q b c j := by
  exact add_pos_of_pos_of_nonneg hb (mul_nonneg hc (hq j))

omit [NeZero N] in
theorem average_posDef (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j)
    (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) : (average q b c).PosDef := by
  exact PosDef.diagonal (fun j => Complex.zero_lt_real.mpr (averageWeights_pos q hq b c hb hc j))

theorem cfc_state (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j) (hunit : ∑ j, q j=1)
    (b c : ℝ) (x : ZMod N) (f : ℝ → ℝ) :
    cfc f (state q b c x) = state q (f b) (f (b+c)-f b) x := by
  let P := QuantumFourier.state q x
  have hP : P.IsHermitian := (QuantumFourier.state_posSemidef q x).isHermitian
  have haff : cfc (fun r : ℝ => b+c*r) P = state q b c x := by
    rw [cfc_const_add _ _ P (by fun_prop) hP.isSelfAdjoint,
      cfc_const_mul_id _ P hP.isSelfAdjoint]
    rfl
  rw [← haff, ← cfc_comp f (fun r : ℝ => b+c*r) P hP.isSelfAdjoint
    ((P.finite_real_spectrum.image _).continuousOn _) (by fun_prop),
    QuantumFourier.cfc_projection hP (QuantumFourier.state_idempotent q hq hunit x)]
  simp [state, P]

theorem state_diagonal (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j)
    (b c : ℝ) (x j : ZMod N) : state q b c x j j = (averageWeights q b c j:ℂ) := by
  simp [state, averageWeights, Matrix.algebraMap_eq_diagonal,
    QuantumFourier.state_diagonal q hq, Complex.real_smul]

theorem trace_diagonal_product (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j)
    (b c : ℝ) (x : ZMod N) (f : ZMod N → ℝ) :
    (state q b c x * diagonal (fun j => (f j:ℂ))).trace.re =
      ∑ j, averageWeights q b c j*f j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, state_diagonal q hq,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]

theorem average_log (q : ZMod N → ℝ) (b c : ℝ) :
    CFC.log (average q b c) = diagonal (fun j => (log (averageWeights q b c j):ℂ)) :=
  QuantumFourier.cfc_diagonal_real (averageWeights q b c) Real.log

theorem row_relativeEntropy (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j) (hunit : ∑ j, q j=1)
    (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (x : ZMod N) :
    Quantum.relativeEntropy (state q b c x) (average q b c) = capacity q b c := by
  let ρ := state q b c x
  have hρ := (state_posDef q b c hb hc x).isHermitian
  have hid : cfc (fun r : ℝ => r) ρ = ρ := cfc_id ℝ ρ hρ.isSelfAdjoint
  have hs : ρ * CFC.log ρ = cfc (fun r : ℝ => r*log r) ρ := by
    rw [cfc_mul _ _ ρ (ρ.finite_real_spectrum.continuousOn _)
      (ρ.finite_real_spectrum.continuousOn _), hid]
    rfl
  unfold Quantum.relativeEntropy
  rw [mul_sub, trace_sub, Complex.sub_re, hs, cfc_state q hq hunit,
    trace_affine q hq hunit, average_log, trace_diagonal_product q hq]
  unfold capacity averageWeights
  ring

/-- The uniform Fourier prior remains globally capacity-achieving after
depolarization, including boundary values of the distribution `q`. -/
theorem capacity_attained (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j) (hunit : ∑ j, q j=1)
    (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (hnorm : (N:ℝ)*b+c=1) :
    Channel.information QuantumFourier.prior (state q b c) = capacity q b c ∧
      ∀ p : ZMod N → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x=1) →
        Channel.information p (state q b c) ≤ capacity q b c := by
  have hh := QuantumBudgetPSD.balanced_maximizes_information QuantumFourier.prior
    (state q b c) (capacity q b c) QuantumFourier.prior_nonneg QuantumFourier.prior_sum
    (fun x => (state_posDef q b c hb hc x).posSemidef) (state_trace q hq hunit b c hnorm)
    (by rw [actual_average q hq]; exact average_posDef q hq b c hb hc)
    (by intro x; rw [actual_average q hq]; exact row_relativeEntropy q hq hunit b c hb hc x)
  refine ⟨hh.1, ?_⟩
  intro p hp hp1
  rw [← hh.1]
  exact hh.2 p hp hp1

theorem average_rpow (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j)
    (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (t : ℝ) :
    (average q b c)^t = diagonal (fun j => (((averageWeights q b c j)^t:ℝ):ℂ)) := by
  rw [CFC.rpow_eq_cfc_real (average_posDef q hq b c hb hc).posSemidef.nonneg]
  exact QuantumFourier.cfc_diagonal_real _ _

theorem row_petzMoment (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j) (hunit : ∑ j, q j=1)
    (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (x : ZMod N) (t : ℝ) :
    ((state q b c x)^(1+t)*(average q b c)^(-t)).trace.re = profile q b c t := by
  rw [CFC.rpow_eq_cfc_real (state_posDef q b c hb hc x).posSemidef.nonneg,
    cfc_state q hq hunit, average_rpow q hq b c hb hc, trace_diagonal_product q hq]
  rfl

/-- Exact real-order Petz profile of actual full-rank output states. -/
theorem petzMoment_formula (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j) (hunit : ∑ j, q j=1)
    (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (t : ℝ) :
    Channel.petzMoment QuantumFourier.prior (state q b c) t = profile q b c t := by
  unfold Channel.petzMoment
  rw [actual_average q hq]
  simp_rw [row_petzMoment q hq hunit b c hb hc]
  rw [← sum_mul, QuantumFourier.prior_sum, one_mul]

theorem width_nonneg (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) : 0 ≤ width b c :=
  sub_nonneg.mpr (log_le_log hb (le_add_of_nonneg_right hc))

/-- Actual logarithms lie in an interval of the displayed finite width. -/
theorem state_log_bounds (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j) (hunit : ∑ j, q j=1)
    (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (x : ZMod N) :
    algebraMap ℝ M (log b) ≤ CFC.log (state q b c x) ∧
      CFC.log (state q b c x) ≤ algebraMap ℝ M (log b+width b c) := by
  have hP : IsStarProjection (QuantumFourier.state q x) :=
    ⟨QuantumFourier.state_idempotent q hq hunit x,
      (QuantumFourier.state_posSemidef q x).isHermitian.isSelfAdjoint⟩
  have hB := width_nonneg b c hb hc
  change algebraMap ℝ M (log b) ≤ cfc Real.log (state q b c x) ∧
    cfc Real.log (state q b c x) ≤ algebraMap ℝ M (log b+width b c)
  rw [cfc_state q hq hunit]
  change algebraMap ℝ M (log b) ≤ algebraMap ℝ M (log b)+(width b c) • QuantumFourier.state q x ∧
    algebraMap ℝ M (log b)+(width b c) • QuantumFourier.state q x ≤
      algebraMap ℝ M (log b+width b c)
  refine ⟨le_add_of_nonneg_right (smul_nonneg hB hP.nonneg), ?_⟩
  have hh := add_le_add_left (smul_le_smul_of_nonneg_left hP.le_one hB)
    (algebraMap ℝ M (log b))
  simpa [map_add, Algebra.algebraMap_eq_smul_one] using hh

theorem pair_log_bound (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j) (hunit : ∑ j, q j=1)
    (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (x y : ZMod N) :
    CFC.log (state q b c x)-CFC.log (state q b c y) ≤ algebraMap ℝ M (width b c) := by
  have hh := sub_le_sub (state_log_bounds q hq hunit b c hb hc x).2
    (state_log_bounds q hq hunit b c hb hc y).1
  simpa only [← map_sub, add_sub_cancel_left] using hh

/-- The exact family is also governed by the finite physical resource
bound, connecting capacity, profile, and ordinary information variance. -/
theorem information_variance_bound (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hunit : ∑ j, q j=1) (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c)
    (hnorm : (N:ℝ)*b+c=1) :
    Channel.informationVariance QuantumFourier.prior (state q b c) ≤
      SharpScalar.coefficient (2*width b c)*capacity q b c-(capacity q b c)^2 := by
  have hh := Channel.information_variance_bound QuantumFourier.prior (state q b c)
    (fun _ => log b) (width b c) (width b c) QuantumFourier.prior_nonneg QuantumFourier.prior_sum
    (state_posDef q b c hb hc) (state_trace q hq hunit b c hnorm)
    (fun x => (state_log_bounds q hq hunit b c hb hc x).1)
    (fun x => (state_log_bounds q hq hunit b c hb hc x).2)
    (pair_log_bound q hq hunit b c hb hc)
  rw [(capacity_attained q hq hunit b c hb hc hnorm).1] at hh
  simpa only [two_mul] using hh

theorem physical_profile_bound (q : ZMod N → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hunit : ∑ j, q j=1) (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c)
    (hnorm : (N:ℝ)*b+c=1) (t : ℝ) (ht : 0 ≤ t) :
    profile q b c t ≤ 1+SharpScalar.exponentialCoefficient t (2*width b c)*capacity q b c := by
  have hh := Channel.petz_moment_bound QuantumFourier.prior (state q b c)
    (fun _ => log b) (width b c) (width b c) t ht
    QuantumFourier.prior_nonneg QuantumFourier.prior_sum
    (state_posDef q b c hb hc) (state_trace q hq hunit b c hnorm)
    (fun x => (state_log_bounds q hq hunit b c hb hc x).1)
    (fun x => (state_log_bounds q hq hunit b c hb hc x).2)
    (pair_log_bound q hq hunit b c hb hc)
  rw [petzMoment_formula q hq hunit b c hb hc,
    (capacity_attained q hq hunit b c hb hc hnorm).1] at hh
  simpa only [two_mul] using hh

end
end InformationUnification.QuantumDepolarized
