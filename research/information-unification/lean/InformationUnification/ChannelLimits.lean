import InformationUnification.LocalChannelQubit

/-!
# Optimal large-background growth for actual quantum channels

The pairwise contrast is bounded above by a fixed positive resource Δ.
The lower examples are faithful binary qubit channels at their actual
capacity-achieving prior. Their contrast may be smaller than Δ; this
module does not assert equality with the allowed contrast.
-/

namespace InformationUnification.ChannelLimits
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

/-- The existing actual Nussbaum–Szkoła channel bound gives a uniform
coefficient at every resource scale, without a local smallness condition. -/
theorem resource_coefficient_uniform (B Δ : ℝ) :
    LocalChannel.UniformChannelCoefficient B Δ (SharpScalar.coefficient (B+Δ)) := by
  intro m d p ρ h
  obtain ⟨hp,hunit,hρ,htrace,hbackground,hpair⟩ := h
  choose a hlo hhi using hbackground
  have hh := Oscillation.information_variance_bound p ρ a B Δ hp hunit hρ htrace
    hlo hhi hpair
  exact hh.trans (sub_le_self _ (sq_nonneg _))

/-- Pairwise log-contrast alone cannot bound the variance-to-capacity
ratio, even for faithful binary qubit channels at a capacity-achieving
prior. The missing resource is the output background log width. -/
theorem fixed_contrast_capacity_ratio_unbounded (Δ K : ℝ) (hΔ : 0 < Δ) :
    ∃ B c s : ℝ,
      LocalChannel.AdmissibleEnsemble LocalChannelQubit.prior
        (LocalChannelQubit.output B c s) B Δ ∧
      0 < Channel.information LocalChannelQubit.prior (LocalChannelQubit.output B c s) ∧
      K*Channel.information LocalChannelQubit.prior (LocalChannelQubit.output B c s) <
        Channel.informationVariance LocalChannelQubit.prior (LocalChannelQubit.output B c s) ∧
      (∀ p : Fin 2 → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x=1) →
        Channel.information p (LocalChannelQubit.output B c s) ≤
          Channel.information LocalChannelQubit.prior (LocalChannelQubit.output B c s)) := by
  let B := max 1 (K+1)
  have hB : 0 < B := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (le_max_left _ _)
  have hKB : K < B := lt_of_lt_of_le (by linarith : K < K+1) (le_max_right _ _)
  have hr := QubitNoGo.polarization_positive B hB
  have hr1 := PhysicalSharpness.polarization_lt_one B
  have hh : B ≤ B/Qubit.polarization B := (le_div_iff₀ hr).mpr (by nlinarith)
  exact ⟨B,LocalChannelQubit.actual_sharp_channel_witness B Δ K hB hΔ (hKB.trans_le hh)⟩

/-- Quantified sharpness of the leading large-background coefficient.
The upper statement is uniform over all finite alphabets and output
dimensions; the lower statement is witnessed by an actual binary qubit
channel whose chosen input law maximizes Holevo information globally. -/
theorem asymptotically_sharp_resource_growth (Δ ε : ℝ) (hΔ : 0 < Δ) (hε : 0 < ε) :
    ∃ B₀ > 0, ∀ B : ℝ, B₀ ≤ B →
      LocalChannel.UniformChannelCoefficient B Δ ((1+ε)*B) ∧
      ∃ c s : ℝ,
        LocalChannel.AdmissibleEnsemble LocalChannelQubit.prior
          (LocalChannelQubit.output B c s) B Δ ∧
        0 < Channel.information LocalChannelQubit.prior (LocalChannelQubit.output B c s) ∧
        (1-ε)*B*Channel.information LocalChannelQubit.prior
          (LocalChannelQubit.output B c s) <
          Channel.informationVariance LocalChannelQubit.prior (LocalChannelQubit.output B c s) ∧
        (∀ p : Fin 2 → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x=1) →
          Channel.information p (LocalChannelQubit.output B c s) ≤
            Channel.information LocalChannelQubit.prior (LocalChannelQubit.output B c s)) := by
  let B₀ := max 2 ((Δ+2)/ε)
  have hB₀ : 0 < B₀ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_left _ _)
  refine ⟨B₀,hB₀,?_⟩
  intro B hBbound
  have hB2 : 2 ≤ B := (le_max_left _ _).trans hBbound
  have hB : 0 < B := by linarith
  have hbound : (Δ+2)/ε ≤ B := (le_max_right _ _).trans hBbound
  have he : Δ+2 ≤ ε*B := by simpa [mul_comm] using (div_le_iff₀ hε).mp hbound
  constructor
  · apply LocalChannel.uniform_coefficient_mono B Δ (SharpScalar.coefficient (B+Δ))
      ((1+ε)*B) (resource_coefficient_uniform B Δ)
    have hc := PhysicalSharpness.coefficient_le_add_two (B+Δ) (by linarith)
    nlinarith
  · apply LocalChannelQubit.actual_sharp_channel_witness B Δ ((1-ε)*B) hB hΔ
    have hr := QubitNoGo.polarization_positive B hB
    have hr1 := PhysicalSharpness.polarization_lt_one B
    have hh : B ≤ B/Qubit.polarization B := (le_div_iff₀ hr).mpr (by nlinarith)
    exact lt_of_lt_of_le (by nlinarith : (1-ε)*B < B) hh

end
end InformationUnification.ChannelLimits
