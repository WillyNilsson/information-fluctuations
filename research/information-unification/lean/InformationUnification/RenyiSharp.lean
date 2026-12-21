import InformationUnification.RenyiParameters
import InformationUnification.QuantumDimension
import InformationUnification.QuantumFourier
import InformationUnification.RenyiSpectrum

namespace InformationUnification.Renyi
open Matrix Finset Real QuantumDimension
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n X : Type*} [Fintype n] [DecidableEq n] [Fintype X]

theorem entropy_eigs {ρ : Matrix n n ℂ} (h : ρ.PosSemidef) :
    Channel.entropy ρ = -∑ i, h.isHermitian.eigenvalues i * log (h.isHermitian.eigenvalues i) := by
  have hid : cfc (fun x : ℝ => x) ρ = ρ := cfc_id ℝ ρ h.isHermitian.isSelfAdjoint
  have he : ρ * CFC.log ρ = cfc (fun x : ℝ => x * log x) ρ := by
    rw [cfc_mul _ _ ρ (ρ.finite_real_spectrum.continuousOn _)
      (ρ.finite_real_spectrum.continuousOn _), hid]
    rfl
  rw [Channel.entropy, he, trace_cfc h.isHermitian]

theorem linear_bound {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (htrace : ρ.trace = 1) {t : ℝ} (ht : 1 < t) :
    (ρ^(1+t) * σ^(-t)).trace.re ≤ (ρ * σ^(-t)).trace.re := by
  conv_rhs => rw [show ρ = ρ^(1 : ℝ) from (CFC.rpow_one ρ hρ.nonneg).symm]
  rw [CFC.rpow_eq_cfc_real hρ.nonneg, CFC.rpow_eq_cfc_real hσ.nonneg,
    CFC.rpow_eq_cfc_real hρ.nonneg]
  rw [Quantum.trace_cfc_product hρ.isHermitian hσ.isHermitian,
    Quantum.trace_cfc_product hρ.isHermitian hσ.isHermitian]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (Quantum.overlap_nonneg _ _ _ _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hσ.eigenvalues_nonneg j) _)
  exact Real.rpow_le_rpow_of_exponent_ge' (hρ.eigenvalues_nonneg i)
    (QuantumBudgetPSD.eigenvalue_le_one hρ htrace i) zero_le_one (by linarith)

/-- Every ensemble above the specified information threshold obeys the bound.
There is no capacity optimality or invertibility hypothesis. -/
theorem quantum_envelope (p : X → ℝ) (ρ : X → Matrix n n ℂ)
    (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosSemidef) (htrace : ∀ x, (ρ x).trace = 1)
    {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht : 1 < t)
    (hm : a + (Fintype.card n - 1 : ℝ)*b = 1)
    (hc : -(a*log a) - (Fintype.card n - 1 : ℝ)*(b*log b) ≤ Channel.information p ρ) :
    Channel.petzMoment p ρ t ≤ a^(1-t) + (Fintype.card n - 1 : ℝ)*b^(1-t) := by
  let σ := Channel.averageState p ρ
  have hσ : σ.PosSemidef := QuantumBudgetPSD.averageState_posSemidef p ρ hp hρ
  have trace : σ.trace = 1 := Channel.averageState_trace p ρ hunit htrace
  have mass : (∑ i, hσ.isHermitian.eigenvalues i) = 1 := by
    have e := congrArg Complex.re hσ.isHermitian.trace_eq_sum_eigenvalues
    simpa [trace] using e.symm
  have hrow (x : X) : 0 ≤ Channel.entropy (ρ x) := by
    rw [entropy_eigs (hρ x)]
    apply neg_nonneg.mpr
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos ((hρ x).eigenvalues_nonneg i)
      (log_nonpos ((hρ x).eigenvalues_nonneg i)
        (QuantumBudgetPSD.eigenvalue_le_one (hρ x) (htrace x) i))
  have hi : Channel.information p ρ ≤ Channel.entropy σ := by
    rw [Channel.information_eq_entropy_difference]
    exact sub_le_self _ (sum_nonneg fun x _ => mul_nonneg (hp x) (hrow x))
  rw [entropy_eigs hσ] at hi
  have hH := hc.trans hi
  have floor := entropy_floor _ hσ.eigenvalues_nonneg mass ha hab hm hH
  have hh := sum_le_sum (s := (univ : Finset X)) (fun x _ =>
    mul_le_mul_of_nonneg_left (linear_bound (hρ x) hσ (htrace x) ht) (hp x))
  rw [← Channel.trace_average_mul p ρ] at hh
  have hid : cfc (fun x : ℝ => x) σ = σ := cfc_id ℝ σ hσ.isHermitian.isSelfAdjoint
  have he : σ * σ^(-t) = cfc (fun x : ℝ => x * x^(-t)) σ := by
    rw [cfc_mul _ _ σ (σ.finite_real_spectrum.continuousOn _)
      (σ.finite_real_spectrum.continuousOn _), hid, CFC.rpow_eq_cfc_real hσ.nonneg]
  refine hh.trans (le_trans ?_ (power_envelope _ hσ.eigenvalues_nonneg mass ha hab ht hm hH))
  change (σ * σ^(-t)).trace.re ≤ _
  rw [he, trace_cfc hσ.isHermitian]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [sub_eq_add_neg, rpow_add (ha.trans_le (floor i)), rpow_one]

end InformationUnification.Renyi

namespace InformationUnification.QuantumFourier
open Real Finset

/-- At the entropy of (a,b,...,b) the spectral bound is attained by a
capacity-achieving prior on an actual pure quantum ensemble. -/
theorem one_small_attains (N : ℕ) [NeZero N] {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 1 < t) (hm : a + (N - 1 : ℝ)*b = 1) :
    ∃ q : ZMod N → ℝ, (∀ i, 0 < q i) ∧ (∑ i, q i = 1) ∧
      Channel.information prior (state q) = -(a * log a) - (N - 1 : ℝ)*(b * log b) ∧
      (∀ p : ZMod N → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x = 1) →
        Channel.information p (state q) ≤ Channel.information prior (state q)) ∧
      Channel.petzMoment prior (state q) t = a^(1-t) + (N - 1 : ℝ)*b^(1-t) := by
  let q := fun i : ZMod N => if i = 0 then a else b
  have pos : ∀ i, 0 < q i := by
    intro i
    unfold q
    split <;> assumption
  have sums (f : ℝ → ℝ) : ∑ i, f (q i) = f a + (N - 1 : ℝ)*f b := by
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod N))]
    have he : ∑ i ∈ univ.erase (0 : ZMod N), f (q i) =
        ∑ _i ∈ univ.erase (0 : ZMod N), f b := by
      exact sum_congr rfl fun i hi => by rw [show q i = b from if_neg (mem_erase.mp hi).1]
    rw [he, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
      ZMod.card, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)), Nat.cast_one]
    simp only [q, if_true]
  have mass : ∑ i, q i = 1 := (sums id).trans hm
  obtain ⟨eq,opt⟩ := capacity_attained q pos mass
  refine ⟨q,pos,mass,?_,opt,?_⟩
  · rw [eq, entropy, sums (fun z => z * log z)]
    ring
  · rw [petzMoment_formula q pos mass t (by linarith)]
    exact sums (fun z => z^(1-t))

end InformationUnification.QuantumFourier
namespace InformationUnification.Renyi
open Real Finset QuantumFourier
open scoped ComplexOrder

/-- Sharp upper bound for any finite input alphabet at information at least C,
with a capacity-achieving N-state witness at exactly C. -/
theorem sharp_quantum_interior (N : ℕ) [NeZero N] (hd : 1 < (N : ℝ))
    {C t : ℝ} (lo : log ((N : ℝ)-1) < C) (hi : C < log N) (ht : 1 < t) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ a + (N - 1 : ℝ)*b = 1 ∧
      -(a*log a) - (N - 1 : ℝ)*(b*log b) = C ∧
      (∀ (X n : Type) [Fintype X] [Fintype n] [DecidableEq n], Fintype.card n = N →
        ∀ (p : X → ℝ) (ρ : X → Matrix n n ℂ),
        (∀ x, 0 ≤ p x) → (∑ x, p x = 1) → (∀ x, (ρ x).PosSemidef) →
        (∀ x, (ρ x).trace = 1) → C ≤ Channel.information p ρ →
        Channel.petzMoment p ρ t ≤ a^(1-t) + (N - 1 : ℝ)*b^(1-t)) ∧
      (∃ (p : ZMod N → ℝ) (ρ : ZMod N → Matrix (ZMod N) (ZMod N) ℂ),
        (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ (∀ x, (ρ x).PosSemidef) ∧
        (∀ x, (ρ x).trace = 1) ∧ Channel.information p ρ = C ∧
        (∀ r : ZMod N → ℝ, (∀ x, 0 ≤ r x) → (∑ x, r x = 1) → Channel.information r ρ ≤ C) ∧
        Channel.petzMoment p ρ t = a^(1-t) + (N - 1 : ℝ)*b^(1-t)) := by
  obtain ⟨a,b,ha,hab,hm,hc⟩ := parameters hd lo hi
  refine ⟨a,b,ha,hab,hm,hc,?_,?_⟩
  · intro X n _ _ _ card p ρ hp hs hρ htr hinfo
    subst N
    exact quantum_envelope p ρ hp hs hρ htr ha hab ht hm (hc.le.trans hinfo)
  · obtain ⟨q,hq,hs,eq,opt,val⟩ := one_small_attains N ha (ha.trans hab) ht hm
    have cap := eq.trans hc
    exact ⟨prior,state q,prior_nonneg,prior_sum,state_posSemidef q,
      state_trace q (fun j => (hq j).le) hs,cap,fun r hr hr1 =>
        (opt r hr hr1).trans cap.le,val⟩

end InformationUnification.Renyi
