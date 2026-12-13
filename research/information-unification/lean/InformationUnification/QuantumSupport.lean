import InformationUnification.QuantumDimension

/-!
# Exact ensemble likelihood laws with singular average states

Zero eigenvalues of the actual average carry no compared probability.
That support fact is derived from the matrix average and positivity, then
used to retain a normalized finite likelihood law without compressing or
reindexing the Hilbert space. All input priors may contain zero weights.
-/

namespace InformationUnification.QuantumSupport
set_option backward.isDefEq.respectTransparency false
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectral projector onto the kernel, using actual finite CFC. -/
def kernelProjection (σ : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => if x=0 then 1 else 0) σ

theorem mul_kernelProjection_zero {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) :
    σ * kernelProjection σ = 0 := by
  have hid : cfc (fun x : ℝ => x) σ = σ := cfc_id ℝ σ hσ.isSelfAdjoint
  have hh : cfc (fun x : ℝ => x*(if x=0 then 1 else 0)) σ =
      σ * kernelProjection σ := by
    rw [cfc_mul _ _ σ (σ.finite_real_spectrum.continuousOn _)
      (σ.finite_real_spectrum.continuousOn _), hid]
    rfl
  rw [← hh]
  calc
    _ = cfc (fun _ : ℝ => 0) σ := by
      apply cfc_congr
      intro x _
      by_cases hx : x=0 <;> simp [hx]
    _ = 0 := cfc_const_zero ℝ σ

theorem trace_kernelProjection {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    (ρ * kernelProjection σ).trace.re = ∑ i, ∑ j,
      hρ.eigenvalues i * (if hσ.eigenvalues j=0 then 1 else 0) *
        Quantum.overlap hρ hσ i j := by
  have hh := Quantum.trace_cfc_product hρ hσ (fun x : ℝ => x)
    (fun x : ℝ => if x=0 then 1 else 0)
  have hid : cfc (fun x : ℝ => x) ρ = ρ := cfc_id ℝ ρ hρ.isSelfAdjoint
  rw [hid] at hh
  exact hh

variable {X : Type*} [Fintype X]

/-- A zero reference eigenvalue has zero compared ensemble weight. This
support condition follows from the actual average, including zero priors. -/
theorem spectral_support (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hρ : ∀ x, (ρ x).PosSemidef)
    (x : X) (i j : n)
    (hz : (QuantumBudgetPSD.averageState_posSemidef p ρ hp hρ).isHermitian.eigenvalues j = 0) :
    p x * (hρ x).isHermitian.eigenvalues i *
      Quantum.overlap (hρ x).isHermitian
        (QuantumBudgetPSD.averageState_posSemidef p ρ hp hρ).isHermitian i j = 0 := by
  let σ := Channel.averageState p ρ
  let hσ : σ.PosSemidef := QuantumBudgetPSD.averageState_posSemidef p ρ hp hρ
  let w (x : X) (i j : n) := p x * ((hρ x).isHermitian.eigenvalues i *
    (if hσ.isHermitian.eigenvalues j=0 then 1 else 0) *
      Quantum.overlap (hρ x).isHermitian hσ.isHermitian i j)
  have hn : ∀ x i j, 0 ≤ w x i j := by
    intro x i j
    dsimp [w]
    exact mul_nonneg (hp x) (mul_nonneg
      (mul_nonneg ((hρ x).eigenvalues_nonneg i) (by split_ifs <;> norm_num))
      (Quantum.overlap_nonneg _ _ _ _))
  have hs : (∑ x, ∑ i, ∑ j, w x i j) = 0 := by
    have hh := Channel.trace_average_mul p ρ (kernelProjection σ)
    rw [mul_kernelProjection_zero hσ.isHermitian] at hh
    simp only [Matrix.trace_zero, Complex.zero_re] at hh
    rw [hh]
    apply sum_congr rfl
    intro x _
    rw [trace_kernelProjection (hρ x).isHermitian hσ.isHermitian]
    simp only [w, mul_sum]
  have hx : (∑ i, ∑ j, w x i j) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg fun i _ =>
      sum_nonneg fun j _ => hn x i j)).mp hs x (mem_univ x)
  have hi : (∑ j, w x i j) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => hn x i j)).mp hx i (mem_univ i)
  have hj : w x i j = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun j _ => hn x i j)).mp hi j (mem_univ j)
  simpa [w, hσ, σ, hz, mul_assoc] using hj

/-- Exact spectral likelihood representation for arbitrary normalized PSD
ensembles. The actual average may be singular; no support hypothesis is
supplied by the caller. Negative matrix powers use the generalized inverse. -/
theorem ensemble_likelihood_representation (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosSemidef) (htrace : ∀ x, (ρ x).trace = 1) :
    ∃ q r : X × (n × n) → ℝ,
      InformationBudget.LikelihoodLaw q r ∧
      InformationBudget.information q r = Channel.information p ρ ∧
      (∀ t : ℝ, 0 ≤ t → InformationBudget.moment q r t = Channel.petzMoment p ρ t) ∧
      InformationBudget.orderTwo q r ≤ Fintype.card n := by
  let σ := Channel.averageState p ρ
  let hσ : σ.PosSemidef := QuantumBudgetPSD.averageState_posSemidef p ρ hp hρ
  let a := fun x => (hρ x).isHermitian.eigenvalues
  let b := hσ.isHermitian.eigenvalues
  let S := fun x => Quantum.overlap (hρ x).isHermitian hσ.isHermitian
  let q : X × (n × n) → ℝ := fun z => p z.1 * b z.2.2 * S z.1 z.2.1 z.2.2
  let r : X × (n × n) → ℝ := fun z => a z.1 z.2.1 / b z.2.2
  have ha : ∀ x i, 0 ≤ a x i := fun x => (hρ x).eigenvalues_nonneg
  have hb : ∀ j, 0 ≤ b j := hσ.eigenvalues_nonneg
  have hS : ∀ x i j, 0 ≤ S x i j := fun x => Quantum.overlap_nonneg _ _
  have hsupp (x : X) (i j : n) (hz : b j=0) : p x*a x i*S x i j=0 :=
    spectral_support p ρ hp hρ x i j hz
  have hqr (z : X × (n × n)) : q z*r z = p z.1*a z.1 z.2.1*S z.1 z.2.1 z.2.2 := by
    by_cases hz : b z.2.2=0
    · have hh := hsupp z.1 z.2.1 z.2.2 hz
      simp [q, r, hz, hh]
    · dsimp [q, r]
      field_simp
  have hlaw : InformationBudget.LikelihoodLaw q r := by
    refine ⟨fun z => mul_nonneg (mul_nonneg (hp z.1) (hb z.2.2)) (hS z.1 z.2.1 z.2.2),
      fun z => div_nonneg (ha z.1 z.2.1) (hb z.2.2), ?_, ?_⟩
    · change (∑ z : X × (n × n), p z.1*b z.2.2*S z.1 z.2.1 z.2.2) = 1
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ x, p x := by
          apply sum_congr rfl
          intro x _
          rw [Fintype.sum_prod_type]
          simp only [mul_assoc, ← mul_sum]
          have hh := QuantumBudgetPSD.spectral_reference_normalization
            (hρ x).isHermitian hσ.isHermitian
          change (∑ i, ∑ j, b j*S x i j) = σ.trace.re at hh
          rw [hh, Channel.averageState_trace p ρ hunit htrace]
          simp
        _ = 1 := hunit
    · simp_rw [hqr]
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ x, p x := by
          apply sum_congr rfl
          intro x _
          rw [Fintype.sum_prod_type]
          simp only [mul_assoc, ← mul_sum]
          have hh := QuantumBudgetPSD.spectral_row_normalization
            (hρ x).isHermitian hσ.isHermitian
          change (∑ i, ∑ j, a x i*S x i j) = (ρ x).trace.re at hh
          simp only [← mul_sum] at hh
          rw [hh, htrace]
          simp
        _ = 1 := hunit
  have hD : InformationBudget.information q r = Channel.information p ρ := by
    rw [InformationBudget.information_eq_relativeEntropy hlaw]
    simp_rw [hqr]
    rw [Fintype.sum_prod_type]
    unfold Channel.information
    apply sum_congr rfl
    intro x _
    rw [Fintype.sum_prod_type, QuantumBudgetPSD.trace_log_difference
      (hρ x).isHermitian hσ.isHermitian, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    change (p x*a x i*S x i j)*log (a x i/b j) =
      p x*(a x i*(log (a x i)-log (b j))*S x i j)
    rw [show p x*(a x i*(log (a x i)-log (b j))*S x i j) =
      (p x*a x i*S x i j)*(log (a x i)-log (b j)) by ring]
    by_cases hz : b j=0
    · rw [hsupp x i j hz]
      simp
    · by_cases ha0 : a x i=0
      · simp [ha0]
      · rw [log_div ha0 hz]
  have hM : ∀ t : ℝ, 0 ≤ t →
      InformationBudget.moment q r t = Channel.petzMoment p ρ t := by
    intro t ht
    unfold InformationBudget.moment Channel.petzMoment
    simp_rw [hqr]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [Fintype.sum_prod_type, CFC.rpow_eq_cfc_real (hρ x).nonneg,
      CFC.rpow_eq_cfc_real hσ.nonneg,
      Quantum.trace_cfc_product (hρ x).isHermitian hσ.isHermitian, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    change p x*a x i*S x i j*(a x i/b j)^t = p x*((a x i)^(1+t)*(b j)^(-t)*S x i j)
    rw [Real.div_rpow (ha x i) (hb j), Real.rpow_add_of_nonneg (ha x i) (by norm_num) ht,
      Real.rpow_one, Real.rpow_neg (hb j)]
    ring
  refine ⟨q,r,hlaw,hD,hM,?_⟩
  have he : InformationBudget.orderTwo q r = InformationBudget.moment q r 1 := by
    unfold InformationBudget.orderTwo InformationBudget.moment
    simp only [Real.rpow_one]
    apply sum_congr rfl
    intro z _
    ring
  rw [he, hM 1 zero_le_one]
  exact QuantumDimension.ensemble_orderTwo_le_dimension p ρ hp hρ htrace

/-- Nonnegativity of actual Holevo information, including singular averages. -/
theorem ensemble_information_nonnegative (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosSemidef) (htrace : ∀ x, (ρ x).trace = 1) :
    0 ≤ Channel.information p ρ := by
  obtain ⟨q,r,hlaw,hD,_,_⟩ := ensemble_likelihood_representation p ρ hp hunit hρ htrace
  rw [← hD]
  exact InformationBudget.information_nonneg hlaw

/-- The finite dimension/information bound has no positive-average or
active-support premise. All ensembles of normalized PSD states are covered. -/
theorem ensemble_fractional_moment_bound (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosSemidef) (htrace : ∀ x, (ρ x).trace = 1)
    {t k : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hk : 1 < k) :
    Channel.petzMoment p ρ t ≤ (exp k)^t +
      (Channel.information p ρ/(k-1))^(1-t)*(Fintype.card n : ℝ)^t := by
  obtain ⟨q,r,hlaw,hD,hM,hsecond⟩ := ensemble_likelihood_representation p ρ hp hunit hρ htrace
  have hh := InformationBudget.fractional_moment_bound hlaw ht ht1 hk hsecond
  rwa [hD, hM t ht.le] at hh

end
end InformationUnification.QuantumSupport
