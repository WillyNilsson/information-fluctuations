import InformationUnification.QuantumDepolarized
import InformationUnification.CapacityFractional

/-!
# Faithful approximation of the pure Fourier profile

Along `c = 1-N*b`, positive background levels give normalized faithful
states. Their exact capacities and moments converge to the pure family as
`b` tends to zero, while the logarithmic resource width diverges. A strict
quantum/classical moment gap persists for sufficiently small positive noise.
-/

namespace InformationUnification.QuantumDepolarizedLimit
open Matrix Finset Real Filter Set
open InformationUnification.QuantumDepolarized
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {N : ℕ} [NeZero N]

theorem capacity_zero (q : ZMod N → ℝ) :
    capacity q 0 (1-(N:ℝ)*0) = QuantumFourier.entropy q := by
  simp [capacity, averageWeights, QuantumFourier.entropy]

theorem capacity_continuous (q : ZMod N → ℝ) :
    Continuous (fun b : ℝ => capacity q b (1-(N:ℝ)*b)) := by
  have he (b : ℝ) : capacity q b (1-(N:ℝ)*b) =
      -negMulLog (b+(1-(N:ℝ)*b))-(N-1:ℝ)*negMulLog b+
        ∑ j, negMulLog (averageWeights q b (1-(N:ℝ)*b) j) := by
    simp [capacity, negMulLog, sum_neg_distrib]
    ring
  simp_rw [he]
  unfold averageWeights
  fun_prop

theorem profile_zero (q : ZMod N → ℝ) (hq : ∀ j, 0 < q j)
    (t : ℝ) (ht : 0 ≤ t) :
    profile q 0 (1-(N:ℝ)*0) t = ∑ j, (q j)^(1-t) := by
  simp only [profile, mul_zero, sub_zero, zero_add,
    Real.zero_rpow (show 1+t≠0 by linarith), Real.one_rpow, sub_zero,
    one_mul, averageWeights]
  apply sum_congr rfl
  intro j _
  rw [Real.rpow_sub (hq j), Real.rpow_one, Real.rpow_neg (hq j).le, div_eq_mul_inv]

theorem profile_continuousAt_zero (q : ZMod N → ℝ) (hq : ∀ j, 0 < q j)
    (t : ℝ) (ht : 0 ≤ t) :
    ContinuousAt (fun b : ℝ => profile q b (1-(N:ℝ)*b) t) 0 := by
  have h₀ : ContinuousAt (fun b : ℝ => b^(1+t)) 0 :=
    continuousAt_id.rpow_const (Or.inr (by linarith))
  have h₁ : ContinuousAt (fun b : ℝ => (b+(1-(N:ℝ)*b))^(1+t)) 0 :=
    (by fun_prop : ContinuousAt (fun b : ℝ => b+(1-(N:ℝ)*b)) 0).rpow_const
      (Or.inl (by norm_num))
  unfold profile
  apply tendsto_finsetSum
  intro j _
  have hm : ContinuousAt (fun b : ℝ => (averageWeights q b (1-(N:ℝ)*b) j)^(-t)) 0 := by
    apply (by unfold averageWeights; fun_prop :
      ContinuousAt (fun b : ℝ => averageWeights q b (1-(N:ℝ)*b) j) 0).rpow_const
    left
    simpa [averageWeights] using (hq j).ne'
  exact (h₀.add ((h₁.sub h₀).mul_const (q j))).mul hm

theorem capacity_tendsto_pure (q : ZMod N → ℝ) :
    Tendsto (fun b : ℝ => capacity q b (1-(N:ℝ)*b)) (𝓝 0)
      (𝓝 (QuantumFourier.entropy q)) := by
  simpa only [capacity_zero] using (capacity_continuous q).continuousAt.tendsto (x := (0:ℝ))

theorem profile_tendsto_pure (q : ZMod N → ℝ) (hq : ∀ j, 0 < q j)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun b : ℝ => profile q b (1-(N:ℝ)*b) t) (𝓝 0)
      (𝓝 (∑ j, (q j)^(1-t))) := by
  simpa only [profile_zero q hq t ht] using (profile_continuousAt_zero q hq t ht).tendsto

omit [NeZero N] in
/-- Approaching the pure boundary spends an unbounded logarithmic resource. -/
theorem width_tendsto_atTop :
    Tendsto (fun b : ℝ => width b (1-(N:ℝ)*b)) (𝓝[>] 0) atTop := by
  have hc : ContinuousAt (fun b : ℝ => log (b+(1-(N:ℝ)*b))) 0 := by
    apply ContinuousAt.log (by fun_prop)
    norm_num
  have hl : Tendsto (fun b : ℝ => log (b+(1-(N:ℝ)*b))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hn : Tendsto (fun b : ℝ => -log b) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  simpa only [width, sub_eq_add_neg] using hl.add_atTop hn

/-- Any strict pure-state gap above the finite classical order-two
envelope survives sufficiently small positive background noise. The
capacity used in the gap is the actual noisy channel's capacity. -/
theorem exists_positive_noise_gap (q : ZMod N → ℝ) (hq : ∀ j, 0 < q j)
    (hunit : ∑ j, q j=1) (hC : 0 < QuantumFourier.entropy q)
    (hgap : 1+QuantumFourier.entropy q*CapacityFractional.coefficient 1 N < (N:ℝ)) :
    ∃ b : ℝ, 0 < b ∧ 0 ≤ 1-(N:ℝ)*b ∧
      0 < Channel.information QuantumFourier.prior (state q b (1-(N:ℝ)*b)) ∧
      1+Channel.information QuantumFourier.prior (state q b (1-(N:ℝ)*b))*
        CapacityFractional.coefficient 1 N <
          Channel.petzMoment QuantumFourier.prior (state q b (1-(N:ℝ)*b)) 1 := by
  have hleft : ContinuousAt (fun b : ℝ => 1+capacity q b (1-(N:ℝ)*b)*
      CapacityFractional.coefficient 1 N) 0 := by
    exact continuousAt_const.add ((capacity_continuous q).continuousAt.mul_const _)
  have hright := profile_continuousAt_zero q hq 1 zero_le_one
  have hegap : ∀ᶠ b : ℝ in 𝓝 0,
      1+capacity q b (1-(N:ℝ)*b)*CapacityFractional.coefficient 1 N <
        profile q b (1-(N:ℝ)*b) 1 := by
    apply hleft.eventually_lt hright
    change 1+capacity q 0 (1-(N:ℝ)*0)*CapacityFractional.coefficient 1 N <
      profile q 0 (1-(N:ℝ)*0) 1
    rw [capacity_zero, profile_zero q hq 1 zero_le_one]
    simpa [ZMod.card] using hgap
  have hecap : ∀ᶠ b : ℝ in 𝓝 0, 0 < capacity q b (1-(N:ℝ)*b) := by
    apply continuousAt_const.eventually_lt (capacity_continuous q).continuousAt
    simpa only [capacity_zero] using hC
  have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  have hsmall : ∀ᶠ b : ℝ in 𝓝[>] 0, b < 1/(N:ℝ) :=
    (eventually_lt_nhds (show (0:ℝ)<1/(N:ℝ) by positivity)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,hbsmall,hbc,hbg⟩ :=
    (hpos.and (hsmall.and ((hecap.filter_mono nhdsWithin_le_nhds).and
      (hegap.filter_mono nhdsWithin_le_nhds)))).exists
  have hc : 0 ≤ 1-(N:ℝ)*b := by
    have hh := (lt_div_iff₀ hN).mp hbsmall
    nlinarith
  have hnorm : (N:ℝ)*b+(1-(N:ℝ)*b)=1 := by ring
  have hcap := (capacity_attained q (fun j => (hq j).le) hunit b (1-(N:ℝ)*b) hb hc hnorm).1
  have hmoment := petzMoment_formula q (fun j => (hq j).le) hunit b (1-(N:ℝ)*b) hb hc 1
  refine ⟨b,hb,hc,?_,?_⟩
  · rwa [hcap]
  · rwa [hcap, hmoment]

/-- A faithful binary ensemble with a strict gap exists unconditionally.
Its pure-limit entropy is half a bit; no unproved gap assumption remains. -/
theorem exists_faithful_binary_gap :
    ∃ (q : ZMod 2 → ℝ) (b : ℝ), (∀ j, 0 < q j) ∧ (∑ j, q j=1) ∧
      0 < b ∧ 0 ≤ 1-2*b ∧
      0 < Channel.information QuantumFourier.prior (state q b (1-2*b)) ∧
      1+Channel.information QuantumFourier.prior (state q b (1-2*b))*
        CapacityFractional.coefficient 1 2 <
          Channel.petzMoment QuantumFourier.prior (state q b (1-2*b)) 1 := by
  have hL : (2/3:ℝ)<log 2 := by
    have hh := lt_log_one_add_of_pos (show (0:ℝ)<1 by norm_num)
    norm_num at hh
    exact hh
  have hC : (0:ℝ)<log 2/2 := by linarith
  obtain ⟨q,hq,hu,hE⟩ := QuantumFourier.exists_positive_entropy (N := 2) (log 2/2) hC (by linarith)
  have hd : (0:ℝ)<2*log 2-1 := by linarith
  have hr : (log (2:ℝ)/2)/(2*log 2-1)<1 := (div_lt_one hd).mpr (by linarith)
  have hgap : 1+QuantumFourier.entropy q*CapacityFractional.coefficient 1 2 < (2:ℝ) := by
    rw [hE, CapacityFractional.coefficient_one]
    norm_num [Extensions.Dispersion.phi]
    rw [show 2*log (2:ℝ)-2+1=2*log (2:ℝ)-1 by ring]
    rw [div_eq_mul_inv] at hr
    linarith
  have hepos : 0 < QuantumFourier.entropy q := by rw [hE]; exact hC
  obtain ⟨b,hb,hc,hinfo,hsep⟩ := exists_positive_noise_gap q hq hu hepos hgap
  exact ⟨q,b,hq,hu,hb,hc,hinfo,hsep⟩

/-- The gap is a strict comparison with every actual classical optimizer
of the same capacity and matching minimum alphabet size. -/
theorem gap_implies_classical_separation
    {X Y : Type*} [Fintype X] [Fintype Y]
    (q : ZMod N → ℝ) (b c : ℝ)
    (hgap : 1+Channel.information QuantumFourier.prior (state q b c)*
      CapacityFractional.coefficient 1 N < Channel.petzMoment QuantumFourier.prior (state q b c) 1)
    (p : X → ℝ) (W : X → Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hunit : ∑ i, p i=1)
    (hW : ∀ i j, 0 ≤ W i j) (hrows : ∀ i, ∑ j, W i j=1)
    (hopt : ∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i=1) →
      Capacity.mutualInformation r W ≤ Capacity.mutualInformation p W)
    (hcard : min (Fintype.card X) (Fintype.card Y)=N)
    (hsame : Capacity.mutualInformation p W = Channel.information QuantumFourier.prior (state q b c)) :
    Capacity.orderTwoMoment p W (Capacity.outputLaw p W) <
      Channel.petzMoment QuantumFourier.prior (state q b c) 1 := by
  have hh := CapacityFractional.capacity_envelope_of_optimizer p W hp hunit hW hrows hopt
    (t := 1) zero_lt_one le_rfl
  rw [CapacityFractional.moment_one, hcard, hsame] at hh
  exact hh.trans_lt hgap

end
end InformationUnification.QuantumDepolarizedLimit
