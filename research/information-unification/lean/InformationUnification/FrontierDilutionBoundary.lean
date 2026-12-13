import InformationUnification.FrontierDilutionLimit

/-!
# Dilution at the boundary of the contrast constraint

A small scaling of the exceptional perturbation provides strict room for
the bulk logarithmic correction. Continuity of the actual matrix quotient
then removes that scaling loss.
-/

namespace InformationUnification.FrontierDilution

open Matrix Finset Real Filter
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

private theorem continuous_matrix_exp {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) :=
  continuous_iff_continuousAt.mpr (fun H =>
    (NormedSpace.exp_analytic (𝕂 := ℝ) H).continuousAt)

theorem quotient_scaling_continuousAt {d : ℕ}
    {ω L : Matrix (Fin d) (Fin d) ℂ} (hω : ω.PosDef)
    (hL : L.IsHermitian) (hne : L ≠ 0) :
    ContinuousAt (fun s : ℝ => FrontierBlocks.quotient ω (s • L)) 1 := by
  have hn : Continuous (fun s : ℝ => FrontierBlocks.numerator ω (s • L)) := by
    unfold FrontierBlocks.numerator
    fun_prop
  have he : Continuous (fun s : ℝ => NormedSpace.exp (CFC.log ω-s • L)) :=
    continuous_matrix_exp.comp (continuous_const.sub (continuous_id.smul continuous_const))
  have hd : Continuous (fun s : ℝ => FrontierBlocks.denominator ω (s • L)) := by
    unfold FrontierBlocks.denominator
    have hm : Continuous (fun s : ℝ => (ω*(s • L)).trace.re) := by fun_prop
    exact (hm.add (Complex.continuous_re.comp he.matrix_trace)).sub continuous_const
  exact hn.continuousAt.div hd.continuousAt
    (by simpa only [one_smul] using (FrontierBlocks.denominator_positive hω hL hne).ne')

/-- Scaling a contrast interval slightly towards zero creates strictly
positive padding inside the original allowed width, even when zero was an
endpoint of the original exceptional interval. -/
theorem scaled_contrast_interval {d : ℕ} {L : Matrix (Fin d) (Fin d) ℂ}
    (c Δ s : ℝ) (hΔ : 0 < Δ) (hc : c ≤ 0) (hcΔ : 0 ≤ c+Δ)
    (hs : s ∈ Set.Ioo 0 1)
    (hlo : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) c ≤ L)
    (hhi : L ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (c+Δ)) :
    ∃ c' : ℝ, c' < 0 ∧ 0 < c'+Δ ∧
      algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) c' ≤ s • L ∧
      s • L ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (c'+Δ) := by
  let e := (1-s)*Δ/2
  have he : 0 < e := div_pos (mul_pos (sub_pos.mpr hs.2) hΔ) (by norm_num)
  have hl : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (s*c) ≤ s • L := by
    simpa only [Algebra.algebraMap_eq_smul_one,smul_smul] using
      smul_le_smul_of_nonneg_left hlo hs.1.le
  have hu : s • L ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (s*(c+Δ)) := by
    simpa only [Algebra.algebraMap_eq_smul_one,smul_smul] using
      smul_le_smul_of_nonneg_left hhi hs.1.le
  refine ⟨s*c-e,?_,?_,?_,?_⟩
  · have hh := mul_nonpos_of_nonneg_of_nonpos hs.1.le hc
    linarith
  · have hh := mul_nonneg hs.1.le hcΔ
    dsimp [e] at he ⊢
    nlinarith
  · exact (algebraMap_mono _ (by linarith : s*c-e ≤ s*c)).trans hl
  · apply hu.trans (algebraMap_mono _ ?_)
    dsimp [e]
    nlinarith [mul_pos (sub_pos.mpr hs.2) hΔ]

/-- Every nonzero exceptional block with the full closed contrast
constraint is approximated from below by actual faithful normalized
states preserving the same background and contrast allowances. -/
theorem exists_admissible_approximation {d : ℕ} [NeZero d]
    {ω L : Matrix (Fin d) (Fin d) ℂ} (hω : ω.PosDef) (ht : ω.trace=1)
    (hL : L.IsHermitian) (hne : L ≠ 0) (a B c Δ : ℝ)
    (hωlo : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) a ≤ CFC.log ω)
    (hωhi : CFC.log ω ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (a+B))
    (hLlo : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) c ≤ L)
    (hLhi : L ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (c+Δ))
    (hc : c ≤ 0) (hcΔ : 0 ≤ c+Δ) (hΔ : 0 < Δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (ρ σ : Matrix (Space d (n+1)) (Space d (n+1)) ℂ),
      PhysicalSharpness.AdmissiblePair ρ σ B Δ ∧
        0 < Quantum.relativeEntropy ρ σ ∧
        FrontierBlocks.quotient ω L-ε < Quantum.relativeVariance ρ σ/Quantum.relativeEntropy ρ σ := by
  have hq := (quotient_scaling_continuousAt hω hL hne).tendsto.mono_left
    (show 𝓝[<] (1:ℝ) ≤ 𝓝 (1:ℝ) from nhdsWithin_le_nhds)
  have hq' : ∀ᶠ s : ℝ in 𝓝[<] (1:ℝ),
      FrontierBlocks.quotient ω L-ε/2 < FrontierBlocks.quotient ω (s • L) := by
    have hh := hq.eventually (Ioi_mem_nhds (show FrontierBlocks.quotient ω L-ε/2 <
      FrontierBlocks.quotient ω ((1:ℝ) • L) by simp only [one_smul]; linarith))
    exact hh
  have hspos : ∀ᶠ s : ℝ in 𝓝[<] (1:ℝ), 0 < s :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))
  have hslt : ∀ᶠ s : ℝ in 𝓝[<] (1:ℝ), s < 1 := self_mem_nhdsWithin
  obtain ⟨s,hpos,hlt,hnear⟩ := (hspos.and (hslt.and hq')).exists
  have hs : s ∈ Set.Ioo 0 1 := ⟨hpos,hlt⟩
  have hLs : (s • L).IsHermitian := hL.smul (IsSelfAdjoint.all _)
  have hnes : s • L ≠ 0 := smul_ne_zero hpos.ne' hne
  obtain ⟨c',hc',hc'Δ,hlo',hhi'⟩ := scaled_contrast_interval c Δ s hΔ hc hcΔ hs hLlo hLhi
  have ha := eventual_admissible hω ht hLs hnes a B c' Δ hωlo hωhi hlo' hhi' hc' hc'Δ
  have hr := (relativeRatio_tendsto hω ht hLs hnes).eventually
    (Ioi_mem_nhds (show FrontierBlocks.quotient ω (s • L)-ε/2 <
      FrontierBlocks.quotient ω (s • L) by linarith))
  obtain ⟨n,⟨had,hD⟩,hR⟩ := (ha.and hr).exists
  refine ⟨n,dilutedFirst ω n,dilutedSecond ω (s • L) n,had,hD,?_⟩
  linarith

end
end InformationUnification.FrontierDilution
