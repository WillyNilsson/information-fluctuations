import InformationUnification.QuantumBudget

/-! Quantum information-budget bounds allowing singular output states.
Only the average/reference state must be positive definite. The construction
retains the reference mass on zero eigenvalues of an output state. -/
namespace InformationUnification.QuantumBudgetPSD
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem cfc_mul_finite {H : Matrix n n ℂ} (_hH : H.IsHermitian) (f g : ℝ → ℝ) :
    cfc (fun x => f x * g x) H = cfc f H * cfc g H := by
  exact cfc_mul f g H (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _)

private theorem cfc_identity {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    cfc (fun x : ℝ => x) H = H := cfc_id ℝ H hH.isSelfAdjoint

theorem trace_log_difference {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    Quantum.relativeEntropy ρ σ = ∑ i, ∑ j,
      hρ.eigenvalues i * (log (hρ.eigenvalues i) - log (hσ.eigenvalues j)) *
        Quantum.overlap hρ hσ i j := by
  have hself : ρ * CFC.log ρ = cfc (fun x : ℝ => x * log x) ρ := by
    rw [cfc_mul_finite hρ, cfc_identity hρ]
    rfl
  have hs := Quantum.trace_cfc_product hρ hσ (fun x => x * log x) (fun _ => 1)
  have hc := Quantum.trace_cfc_product hρ hσ (fun x => x) Real.log
  rw [cfc_const_one ℝ σ hσ.isSelfAdjoint, mul_one, ← hself] at hs
  rw [cfc_identity hρ] at hc
  change (ρ * CFC.log σ).trace.re = _ at hc
  unfold Quantum.relativeEntropy
  rw [mul_sub, trace_sub, Complex.sub_re, hs, hc, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [mul_one]
  ring

theorem spectral_row_normalization {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) :
    ∑ i, ∑ j, hρ.eigenvalues i * Quantum.overlap hρ hσ i j = ρ.trace.re := by
  have hh := Quantum.trace_cfc_product hρ hσ (fun x => x) (fun _ => 1)
  rw [cfc_identity hρ, cfc_const_one ℝ σ hσ.isSelfAdjoint, mul_one] at hh
  simpa only [mul_one] using hh.symm

theorem spectral_reference_normalization {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) :
    ∑ i, ∑ j, hσ.eigenvalues j * Quantum.overlap hρ hσ i j = σ.trace.re := by
  have hh := Quantum.trace_cfc_product hρ hσ (fun _ => 1) (fun x => x)
  rw [cfc_const_one ℝ ρ hρ.isSelfAdjoint, cfc_identity hσ, one_mul] at hh
  simpa only [one_mul] using hh.symm

theorem pair_likelihood_representation {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (htρ : ρ.trace = 1) (htσ : σ.trace = 1) :
    ∃ q r : n × n → ℝ,
      InformationBudget.LikelihoodLaw q r ∧
      InformationBudget.information q r = Quantum.relativeEntropy ρ σ ∧
      (∀ t : ℝ, 0 ≤ t → InformationBudget.moment q r t =
        (ρ^(1+t) * σ^(-t)).trace.re) := by
  let a := hρ.isHermitian.eigenvalues
  let b := hσ.isHermitian.eigenvalues
  let S := Quantum.overlap hρ.isHermitian hσ.isHermitian
  let q : n × n → ℝ := fun z => b z.2 * S z.1 z.2
  let r : n × n → ℝ := fun z => a z.1 / b z.2
  have ha : ∀ i, 0 ≤ a i := hρ.eigenvalues_nonneg
  have hb : ∀ j, 0 < b j := hσ.eigenvalues_pos
  have hS : ∀ i j, 0 ≤ S i j := Quantum.overlap_nonneg _ _
  have hqr (z : n × n) : q z * r z = a z.1 * S z.1 z.2 := by
    dsimp [q, r]
    field_simp [(hb z.2).ne']
  have hlaw : InformationBudget.LikelihoodLaw q r := by
    refine ⟨fun z => mul_nonneg (hb z.2).le (hS z.1 z.2),
      fun z => div_nonneg (ha z.1) (hb z.2).le, ?_, ?_⟩
    · change (∑ z : n × n, b z.2 * S z.1 z.2) = 1
      rw [Fintype.sum_prod_type]
      change (∑ i, ∑ j, hσ.isHermitian.eigenvalues j *
        Quantum.overlap hρ.isHermitian hσ.isHermitian i j) = 1
      rw [spectral_reference_normalization, htσ]
      rfl
    · simp_rw [hqr]
      rw [Fintype.sum_prod_type]
      change (∑ i, ∑ j, hρ.isHermitian.eigenvalues i *
        Quantum.overlap hρ.isHermitian hσ.isHermitian i j) = 1
      rw [spectral_row_normalization, htρ]
      rfl
  refine ⟨q,r,hlaw,?_,?_⟩
  · rw [InformationBudget.information_eq_relativeEntropy hlaw, trace_log_difference]
    simp_rw [hqr]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hz : a i = 0
    · change a i * S i j * log (a i / b j) = a i * (log (a i) - log (b j)) * S i j
      simp [hz]
    · change a i * S i j * log (a i / b j) = a i * (log (a i) - log (b j)) * S i j
      rw [log_div hz (hb j).ne']
      ring
  · intro t ht
    rw [CFC.rpow_eq_cfc_real hρ.nonneg, CFC.rpow_eq_cfc_real hσ.posSemidef.nonneg,
      Quantum.trace_cfc_product hρ.isHermitian hσ.isHermitian]
    unfold InformationBudget.moment
    simp_rw [hqr]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    change a i * S i j * (a i / b j)^t = (a i)^(1+t) * (b j)^(-t) * S i j
    rw [Real.div_rpow (ha i) (hb j).le,
      Real.rpow_add_of_nonneg (ha i) (by norm_num) ht, Real.rpow_one,
      Real.rpow_neg (hb j).le]
    ring

theorem relativeEntropy_nonnegative {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (htρ : ρ.trace = 1) (htσ : σ.trace = 1) :
    0 ≤ Quantum.relativeEntropy ρ σ := by
  obtain ⟨q,r,hlaw,hD,_⟩ := pair_likelihood_representation hρ hσ htρ htσ
  rw [← hD]
  exact InformationBudget.information_nonneg hlaw

theorem eigenvalue_le_one {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (htrace : ρ.trace = 1) (i : n) : hρ.isHermitian.eigenvalues i ≤ 1 := by
  have he := hρ.isHermitian.trace_eq_sum_eigenvalues
  have hs : (∑ j, hρ.isHermitian.eigenvalues j) = 1 := by
    have hh := congrArg Complex.re he
    simpa [htrace] using hh.symm
  rw [← hs]
  exact single_le_sum (fun j _ => hρ.eigenvalues_nonneg j) (mem_univ i)

theorem second_moment_le_linear {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosDef)
    (htrace : ρ.trace = 1) :
    (ρ^(2 : ℝ) * σ^(-1 : ℝ)).trace.re ≤ (ρ * σ^(-1 : ℝ)).trace.re := by
  conv_rhs => rw [show ρ = ρ^(1 : ℝ) from (CFC.rpow_one ρ hρ.nonneg).symm]
  rw [CFC.rpow_eq_cfc_real hρ.nonneg, CFC.rpow_eq_cfc_real hσ.posSemidef.nonneg,
    CFC.rpow_eq_cfc_real hρ.nonneg]
  rw [Quantum.trace_cfc_product hρ.isHermitian hσ.isHermitian,
    Quantum.trace_cfc_product hρ.isHermitian hσ.isHermitian]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (Quantum.overlap_nonneg _ _ _ _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hσ.eigenvalues_pos j).le _)
  rw [Real.rpow_two, Real.rpow_one]
  have hl := eigenvalue_le_one hρ htrace i
  have hn := hρ.eigenvalues_nonneg i
  nlinarith

variable {X : Type*} [Fintype X]

theorem averageState_posSemidef (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hρ : ∀ x, (ρ x).PosSemidef) :
    (Channel.averageState p ρ).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  exact sum_nonneg fun x _ => smul_nonneg (hp x) (hρ x).nonneg

/-- Donald's identity for the actual average matrix, with total logarithms.
It is a finite trace identity before any positivity hypotheses are imposed. -/
theorem information_reference_decomposition (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (σ : Matrix n n ℂ) :
    (∑ x, p x * Quantum.relativeEntropy (ρ x) σ) =
      Channel.information p ρ + Quantum.relativeEntropy (Channel.averageState p ρ) σ := by
  let τ := Channel.averageState p ρ
  have he (x : X) : Quantum.relativeEntropy (ρ x) σ =
      Quantum.relativeEntropy (ρ x) τ + (ρ x * (CFC.log τ - CFC.log σ)).trace.re := by
    unfold Quantum.relativeEntropy
    rw [← Complex.add_re, ← Matrix.trace_add]
    congr 2
    noncomm_ring
  simp_rw [he, mul_add, sum_add_distrib]
  rw [← Channel.trace_average_mul]
  rfl

/-- A fixed positive reference state and a uniform row-divergence upper
bound certify the actual Holevo information against every input prior,
including boundary priors whose average is singular. -/
theorem information_le_reference_bound (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    {σ : Matrix n n ℂ} {C : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosSemidef) (htrace : ∀ x, (ρ x).trace = 1)
    (hσ : σ.PosDef) (htσ : σ.trace = 1)
    (hrows : ∀ x, Quantum.relativeEntropy (ρ x) σ ≤ C) :
    Channel.information p ρ ≤ C := by
  have hn := relativeEntropy_nonnegative (averageState_posSemidef p ρ hp hρ) hσ
    (Channel.averageState_trace p ρ hunit htrace) htσ
  have hb := sum_le_sum (s := (univ : Finset X)) (fun x _ =>
    mul_le_mul_of_nonneg_left (hrows x) (hp x))
  rw [information_reference_decomposition, ← sum_mul, hunit, one_mul] at hb
  linarith

/-- Equal divergences to the actual positive average certify global Holevo
capacity attainment for arbitrary positive-semidefinite output states. -/
theorem balanced_maximizes_information (p : X → ℝ) (ρ : X → Matrix n n ℂ) (C : ℝ)
    (_hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosSemidef) (htrace : ∀ x, (ρ x).trace = 1)
    (hσ : (Channel.averageState p ρ).PosDef)
    (hrows : ∀ x, Quantum.relativeEntropy (ρ x) (Channel.averageState p ρ) = C) :
    Channel.information p ρ = C ∧
      ∀ p' : X → ℝ, (∀ x, 0 ≤ p' x) → (∑ x, p' x = 1) →
        Channel.information p' ρ ≤ Channel.information p ρ := by
  have hc : Channel.information p ρ = C := by
    simp only [Channel.information, hrows, ← sum_mul, hunit, one_mul]
  refine ⟨hc, ?_⟩
  intro p' hp' hp'1
  rw [hc]
  exact information_le_reference_bound p' ρ hp' hp'1 hρ htrace hσ
    (Channel.averageState_trace p ρ hunit htrace) (fun x => (hrows x).le)

/-- The dimension budget also covers pure and other singular outputs. -/
theorem ensemble_orderTwo_le_dimension (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hρ : ∀ x, (ρ x).PosSemidef)
    (htrace : ∀ x, (ρ x).trace = 1) (hσ : (Channel.averageState p ρ).PosDef) :
    Channel.petzMoment p ρ 1 ≤ Fintype.card n := by
  let σ := Channel.averageState p ρ
  have hh := sum_le_sum (s := (univ : Finset X)) (fun x _ =>
    mul_le_mul_of_nonneg_left (second_moment_le_linear (hρ x) hσ (htrace x)) (hp x))
  have hsum : (∑ x, p x * (ρ x * σ^(-1 : ℝ)).trace.re) =
      (σ * σ^(-1 : ℝ)).trace.re := (Channel.trace_average_mul p ρ _).symm
  have hid : σ * σ^(-1 : ℝ) = 1 := by
    calc
      _ = σ^(1 : ℝ) * σ^(-1 : ℝ) := by rw [CFC.rpow_one σ hσ.posSemidef.nonneg]
      _ = σ^((1 : ℝ) + -1) := (CFC.rpow_add hσ.isStrictlyPositive.isUnit).symm
      _ = 1 := by norm_num [CFC.rpow_zero σ hσ.posSemidef.nonneg]
  rw [hsum, hid] at hh
  norm_num only [Channel.petzMoment, show (1 : ℝ) + 1 = 2 by norm_num]
  simpa [σ] using hh

/-- Full ensemble correspondence allowing zero output eigenvalues. -/
theorem ensemble_likelihood_representation (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosSemidef) (htrace : ∀ x, (ρ x).trace = 1)
    (hσ : (Channel.averageState p ρ).PosDef) :
    ∃ q r : X × (n × n) → ℝ,
      InformationBudget.LikelihoodLaw q r ∧
      InformationBudget.information q r = Channel.information p ρ ∧
      (∀ t : ℝ, 0 ≤ t → InformationBudget.moment q r t = Channel.petzMoment p ρ t) ∧
      InformationBudget.orderTwo q r ≤ Fintype.card n := by
  classical
  choose q r hlaw hD hM using fun x => pair_likelihood_representation (hρ x) hσ
    (htrace x) (Channel.averageState_trace p ρ hunit htrace)
  let Q : X × (n × n) → ℝ := fun z => p z.1 * q z.1 z.2
  let R : X × (n × n) → ℝ := fun z => r z.1 z.2
  have hl : InformationBudget.LikelihoodLaw Q R := by
    refine ⟨fun z => mul_nonneg (hp z.1) ((hlaw z.1).reference_nonneg z.2),
      fun z => (hlaw z.1).ratio_nonneg z.2, ?_, ?_⟩
    · change (∑ z : X × (n × n), p z.1 * q z.1 z.2) = 1
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ x, p x := by
          apply sum_congr rfl
          intro x _
          dsimp only
          rw [← mul_sum, (hlaw x).reference_sum, mul_one]
        _ = 1 := hunit
    · change (∑ z : X × (n × n), p z.1 * q z.1 z.2 * r z.1 z.2) = 1
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ x, p x := by
          apply sum_congr rfl
          intro x _
          dsimp only
          simp only [mul_assoc, ← mul_sum]
          rw [(hlaw x).compared_sum, mul_one]
        _ = 1 := hunit
  have hD' : InformationBudget.information Q R = Channel.information p ρ := by
    unfold InformationBudget.information
    change (∑ z : X × (n × n), p z.1 * q z.1 z.2 * Extensions.Dispersion.phi (r z.1 z.2)) = _
    rw [Fintype.sum_prod_type]
    unfold Channel.information
    apply sum_congr rfl
    intro x _
    dsimp only
    simp only [mul_assoc, ← mul_sum]
    rw [show (∑ i, q x i * Extensions.Dispersion.phi (r x i)) =
      Quantum.relativeEntropy (ρ x) (Channel.averageState p ρ) from hD x]
  have hM' : ∀ t : ℝ, 0 ≤ t → InformationBudget.moment Q R t = Channel.petzMoment p ρ t := by
    intro t ht
    unfold InformationBudget.moment
    change (∑ z : X × (n × n), p z.1 * q z.1 z.2 * r z.1 z.2 * (r z.1 z.2)^t) = _
    rw [Fintype.sum_prod_type]
    unfold Channel.petzMoment
    apply sum_congr rfl
    intro x _
    dsimp only
    have he : (∑ i, p x * q x i * r x i * (r x i)^t) =
        p x * InformationBudget.moment (q x) (r x) t := by
      unfold InformationBudget.moment
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [he, hM x t ht]
  refine ⟨Q,R,hl,hD',hM',?_⟩
  have he : InformationBudget.orderTwo Q R = InformationBudget.moment Q R 1 := by
    unfold InformationBudget.orderTwo InformationBudget.moment
    simp only [Real.rpow_one]
    apply sum_congr rfl
    intro z _
    ring
  rw [he, hM' 1 zero_le_one]
  exact ensemble_orderTwo_le_dimension p ρ hp hρ htrace hσ

/-- Finite dimension/information moment bound including pure outputs. -/
theorem ensemble_fractional_moment_bound (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosSemidef) (htrace : ∀ x, (ρ x).trace = 1)
    (hσ : (Channel.averageState p ρ).PosDef)
    {t k : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hk : 1 < k) :
    Channel.petzMoment p ρ t ≤ (exp k)^t +
      (Channel.information p ρ / (k-1))^(1-t) * (Fintype.card n : ℝ)^t := by
  obtain ⟨q,r,hlaw,hD,hM,hsecond⟩ := ensemble_likelihood_representation p ρ hp hunit hρ htrace hσ
  have hh := InformationBudget.fractional_moment_bound hlaw ht ht1 hk hsecond
  rwa [hD, hM t ht.le] at hh

end
end InformationUnification.QuantumBudgetPSD
