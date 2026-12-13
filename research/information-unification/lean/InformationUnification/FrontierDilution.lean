import InformationUnification.FrontierBlocks
import InformationUnification.PhysicalSharpness
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Actual matrix dilution of an exceptional block

The auxiliary bulk dimension varies. The bulk eigenvalue of the first
state is chosen to equal the mean eigenvalue of its exceptional block,
so the background logarithmic width does not grow during dilution.
-/

namespace InformationUnification.FrontierDilution

open Matrix Finset Real Filter
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

def blockSize (d k : ℕ) : Bool → ℕ
  | false => d
  | true => k

abbrev Space (d k : ℕ) := Σ b : Bool, Fin (blockSize d k b)

def blocks {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin k) (Fin k) ℂ) :
    ∀ b : Bool, Matrix (Fin (blockSize d k b)) (Fin (blockSize d k b)) ℂ
  | false => A
  | true => B

def directSum {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin k) (Fin k) ℂ) : Matrix (Space d k) (Space d k) ℂ :=
  Matrix.blockDiagonal' (blocks A B)

theorem directSum_trace {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin k) (Fin k) ℂ) : (directSum A B).trace = A.trace+B.trace := by
  rw [directSum,Matrix.trace_blockDiagonal']
  rw [Fintype.sum_bool]
  change B.trace+A.trace=A.trace+B.trace
  exact add_comm _ _

theorem directSum_mul {d k : ℕ} (A C : Matrix (Fin d) (Fin d) ℂ)
    (B D : Matrix (Fin k) (Fin k) ℂ) :
    directSum A B*directSum C D = directSum (A*C) (B*D) := by
  unfold directSum
  rw [← Matrix.blockDiagonal'_mul]
  congr 1
  funext b
  cases b <;> rfl

theorem directSum_sub {d k : ℕ} (A C : Matrix (Fin d) (Fin d) ℂ)
    (B D : Matrix (Fin k) (Fin k) ℂ) :
    directSum A B-directSum C D = directSum (A-C) (B-D) := by
  unfold directSum
  rw [← Matrix.blockDiagonal'_sub]
  congr 1
  funext b
  cases b <;> rfl

theorem directSum_star {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin k) (Fin k) ℂ) : star (directSum A B) = directSum (star A) (star B) := by
  simp only [star_eq_conjTranspose,directSum,Matrix.blockDiagonal'_conjTranspose]
  congr 1
  funext b
  cases b <;> rfl

theorem directSum_nonnegative {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {B : Matrix (Fin k) (Fin k) ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ directSum A B := by
  obtain ⟨R,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  obtain ⟨S,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  rw [← directSum_mul,← directSum_star]
  exact star_mul_self_nonneg _

theorem directSum_mono {d k : ℕ} {A C : Matrix (Fin d) (Fin d) ℂ}
    {B D : Matrix (Fin k) (Fin k) ℂ} (hA : A ≤ C) (hB : B ≤ D) :
    directSum A B ≤ directSum C D := by
  rw [← sub_nonneg,directSum_sub]
  exact directSum_nonnegative (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)

theorem directSum_posDef {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {B : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (directSum A B).PosDef := by
  apply FrontierBlocks.blockDiagonal_posDef
  intro b
  cases b
  · exact hA
  · exact hB

theorem log_directSum {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {B : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    CFC.log (directSum A B) = directSum (CFC.log A) (CFC.log B) := by
  rw [directSum,FrontierBlocks.log_blockDiagonal _ (by
    intro b
    cases b
    · exact hA
    · exact hB)]
  congr 1
  funext b
  cases b <;> rfl

theorem directSum_scalar (d k : ℕ) (x : ℝ) :
    directSum (algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) x)
      (algebraMap ℝ (Matrix (Fin k) (Fin k) ℂ) x) =
        algebraMap ℝ (Matrix (Space d k) (Space d k) ℂ) x := by
  unfold directSum
  have he : blocks (algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) x)
      (algebraMap ℝ (Matrix (Fin k) (Fin k) ℂ) x) =
      fun b => algebraMap ℝ (Matrix (Fin (blockSize d k b)) (Fin (blockSize d k b)) ℂ) x := by
    funext b
    cases b <;> rfl
  rw [he,FrontierBlocks.blockDiagonal_algebraMap]

theorem scalar_posDef (d : ℕ) {x : ℝ} (hx : 0 < x) :
    (algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) x).PosDef := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Matrix.PosDef.one.smul hx

theorem scalar_trace (d : ℕ) (x : ℝ) :
    (algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) x).trace = (d:ℂ)*(x:ℂ) := by
  simp [Algebra.algebraMap_eq_smul_one,Matrix.trace_smul,Complex.real_smul]
  ring

def tilted {d : ℕ} (ω L : Matrix (Fin d) (Fin d) ℂ) :=
  NormedSpace.exp (CFC.log ω-L)

def tiltedTrace {d : ℕ} (ω L : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (tilted ω L).trace.re

def firstState {d : ℕ} (ω : Matrix (Fin d) (Fin d) ℂ) (w : ℝ) (k : ℕ) :=
  directSum (w • ω) (algebraMap ℝ (Matrix (Fin k) (Fin k) ℂ) ((1-w)/k))

def secondState {d : ℕ} (ω L : Matrix (Fin d) (Fin d) ℂ) (w : ℝ) (k : ℕ) :=
  directSum (w • tilted ω L)
    (algebraMap ℝ (Matrix (Fin k) (Fin k) ℂ) ((1-w*tiltedTrace ω L)/k))

def bulkContrast (T w : ℝ) : ℝ := log (1-w)-log (1-w*T)

theorem tilted_posDef {d : ℕ} (ω : Matrix (Fin d) (Fin d) ℂ)
    {L : Matrix (Fin d) (Fin d) ℂ} (hL : L.IsHermitian) : (tilted ω L).PosDef :=
  Quantum.gibbs_posDef (IsSelfAdjoint.log.isHermitian.sub hL)

theorem tilted_log {d : ℕ} (ω : Matrix (Fin d) (Fin d) ℂ)
    {L : Matrix (Fin d) (Fin d) ℂ} (hL : L.IsHermitian) :
    CFC.log (tilted ω L) = CFC.log ω-L :=
  CFC.log_exp _ (IsSelfAdjoint.log.sub hL.isSelfAdjoint)

theorem tiltedTrace_positive {d : ℕ} [NeZero d]
    (ω : Matrix (Fin d) (Fin d) ℂ) {L : Matrix (Fin d) (Fin d) ℂ}
    (hL : L.IsHermitian) : 0 < tiltedTrace ω L :=
  (Complex.pos_iff.mp (tilted_posDef ω hL).trace_pos).1

theorem tiltedTrace_complex {d : ℕ} [NeZero d]
    (ω : Matrix (Fin d) (Fin d) ℂ) {L : Matrix (Fin d) (Fin d) ℂ}
    (hL : L.IsHermitian) : (tiltedTrace ω L : ℂ) = (tilted ω L).trace := by
  apply Complex.ext
  · rfl
  · exact (Complex.pos_iff.mp (tilted_posDef ω hL).trace_pos).2

theorem firstState_posDef {d k : ℕ} [NeZero k]
    {ω : Matrix (Fin d) (Fin d) ℂ} (hω : ω.PosDef) {w : ℝ}
    (hw : 0 < w) (hw1 : w < 1) : (firstState ω w k).PosDef := by
  apply directSum_posDef (hω.smul hw)
  exact scalar_posDef k (div_pos (sub_pos.mpr hw1) (by exact_mod_cast NeZero.pos k))

theorem secondState_posDef {d k : ℕ} [NeZero k]
    (ω : Matrix (Fin d) (Fin d) ℂ) {L : Matrix (Fin d) (Fin d) ℂ}
    (hL : L.IsHermitian) {w : ℝ} (hw : 0 < w) (hT : w*tiltedTrace ω L < 1) :
    (secondState ω L w k).PosDef := by
  apply directSum_posDef ((tilted_posDef ω hL).smul hw)
  exact scalar_posDef k (div_pos (sub_pos.mpr hT) (by exact_mod_cast NeZero.pos k))

theorem firstState_trace {d k : ℕ} [NeZero k]
    {ω : Matrix (Fin d) (Fin d) ℂ} (ht : ω.trace=1) (w : ℝ) :
    (firstState ω w k).trace=1 := by
  simp only [firstState,directSum_trace,Matrix.trace_smul,ht,Complex.real_smul,mul_one,
    scalar_trace]
  push_cast
  have hk : (k:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp
  ring

theorem secondState_trace {d k : ℕ} [NeZero d] [NeZero k]
    (ω : Matrix (Fin d) (Fin d) ℂ) {L : Matrix (Fin d) (Fin d) ℂ}
    (hL : L.IsHermitian) (w : ℝ) : (secondState ω L w k).trace=1 := by
  simp only [secondState,directSum_trace,Matrix.trace_smul,Complex.real_smul,
    scalar_trace,← tiltedTrace_complex ω hL]
  push_cast
  have hk : (k:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp
  ring

/-- The logarithmic difference is the original exceptional perturbation
on the first block and a scalar correction on the auxiliary bulk. -/
theorem logContrast {d k : ℕ} [NeZero k]
    {ω L : Matrix (Fin d) (Fin d) ℂ} (hω : ω.PosDef) (hL : L.IsHermitian)
    {w : ℝ} (hw : 0 < w) (hw1 : w < 1) (hT : w*tiltedTrace ω L < 1) :
    CFC.log (firstState ω w k)-CFC.log (secondState ω L w k) =
      directSum L (algebraMap ℝ (Matrix (Fin k) (Fin k) ℂ) (bulkContrast (tiltedTrace ω L) w)) := by
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  have hr := scalar_posDef k (div_pos (sub_pos.mpr hw1) hk)
  have hs := scalar_posDef k (div_pos (sub_pos.mpr hT) hk)
  rw [firstState,secondState,log_directSum (hω.smul hw) hr,
    log_directSum ((tilted_posDef ω hL).smul hw) hs,directSum_sub,
    CFC.log_smul' ω hw hω.isStrictlyPositive,
    CFC.log_smul' (tilted ω L) hw (tilted_posDef ω hL).isStrictlyPositive,
    tilted_log ω hL,CFC.log_algebraMap,CFC.log_algebraMap]
  have hb : log ((1-w)/k)-log ((1-w*tiltedTrace ω L)/k) =
      bulkContrast (tiltedTrace ω L) w := by
    rw [log_div (sub_pos.mpr hw1).ne' hk.ne',log_div (sub_pos.mpr hT).ne' hk.ne']
    unfold bulkContrast
    ring
  congr 1
  · abel
  · rw [← map_sub,hb]

/-- Exact relative entropy of the actual normalized block pair. -/
theorem relativeEntropy_formula {d k : ℕ} [NeZero k]
    {ω L : Matrix (Fin d) (Fin d) ℂ} (hω : ω.PosDef) (hL : L.IsHermitian)
    {w : ℝ} (hw : 0 < w) (hw1 : w < 1) (hT : w*tiltedTrace ω L < 1) :
    Quantum.relativeEntropy (firstState ω w k) (secondState ω L w k) =
      w*(ω*L).trace.re+(1-w)*bulkContrast (tiltedTrace ω L) w := by
  rw [Quantum.relativeEntropy,logContrast hω hL hw hw1 hT,
    firstState,directSum_mul,directSum_trace,← map_mul]
  simp only [Matrix.smul_mul,Matrix.trace_smul,scalar_trace,Complex.add_re,
    Complex.real_smul,Complex.ofReal_re,Complex.mul_re,
    Complex.natCast_re,Complex.natCast_im,Complex.ofReal_im,mul_zero,sub_zero]
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp
  ring

/-- Exact ordinary relative entropy variance, including the bulk term. -/
theorem relativeVariance_formula {d k : ℕ} [NeZero k]
    {ω L : Matrix (Fin d) (Fin d) ℂ} (hω : ω.PosDef) (hL : L.IsHermitian)
    {w : ℝ} (hw : 0 < w) (hw1 : w < 1) (hT : w*tiltedTrace ω L < 1) :
    Quantum.relativeVariance (firstState ω w k) (secondState ω L w k) =
      w*FrontierBlocks.numerator ω L+(1-w)*(bulkContrast (tiltedTrace ω L) w)^2-
        (w*(ω*L).trace.re+(1-w)*bulkContrast (tiltedTrace ω L) w)^2 := by
  rw [Quantum.relativeVariance,relativeEntropy_formula hω hL hw hw1 hT,
    logContrast hω hL hw hw1 hT,pow_two,directSum_mul,
    firstState,directSum_mul,directSum_trace,← map_mul,← map_mul]
  simp only [Matrix.smul_mul,Matrix.trace_smul,scalar_trace,Complex.add_re,
    Complex.real_smul,Complex.ofReal_re,Complex.mul_re,
    Complex.natCast_re,Complex.natCast_im,Complex.ofReal_im,mul_zero,sub_zero,
    FrontierBlocks.numerator,pow_two]
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp
  ring

theorem uniform_trace (d : ℕ) [NeZero d] :
    (algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (1/(d:ℝ))).trace = 1 := by
  rw [scalar_trace]
  push_cast
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp

/-- Normalization forces the logarithm of the mean eigenvalue into every
scalar interval containing the logarithm of the background state. -/
theorem log_mean_in_interval {d : ℕ} [NeZero d]
    {ω : Matrix (Fin d) (Fin d) ℂ} (hω : ω.PosDef) (ht : ω.trace=1)
    (a B : ℝ) (hlo : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) a ≤ CFC.log ω)
    (hhi : CFC.log ω ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (a+B)) :
    a ≤ log (1/(d:ℝ)) ∧ log (1/(d:ℝ)) ≤ a+B := by
  let σ := algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (1/(d:ℝ))
  have hd : (0:ℝ)<d := by exact_mod_cast NeZero.pos d
  have hσ : σ.PosDef := scalar_posDef d (one_div_pos.mpr hd)
  have hlog : CFC.log σ = algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (log (1/(d:ℝ))) :=
    CFC.log_algebraMap
  have hl : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (a-log (1/(d:ℝ))) ≤
      CFC.log ω-CFC.log σ := by
    rw [hlog,map_sub]
    exact sub_le_sub_right hlo _
  have hu : CFC.log ω-CFC.log σ ≤
      algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (a-log (1/(d:ℝ))+B) := by
    rw [hlog,show a-log (1/(d:ℝ))+B = (a+B)-log (1/(d:ℝ)) by ring,map_sub]
    exact sub_le_sub_right hhi _
  have hh := Oscillation.log_contrast_interval_contains_zero hω hσ ht (uniform_trace d)
    (a-log (1/(d:ℝ))) B hl hu
  constructor <;> linarith [hh.1,hh.2]

def weight (d k : ℕ) : ℝ := (d:ℝ)/((d:ℝ)+k)

theorem weight_positive (d k : ℕ) [NeZero d] : 0 < weight d k := by
  have hd : (0:ℝ)<d := by exact_mod_cast NeZero.pos d
  unfold weight
  positivity

theorem weight_lt_one (d k : ℕ) [NeZero d] [NeZero k] : weight d k < 1 := by
  have hd : (0:ℝ)<d := by exact_mod_cast NeZero.pos d
  have hk : (0:ℝ)<k := by exact_mod_cast NeZero.pos k
  unfold weight
  apply (div_lt_one (by positivity : (0:ℝ)<(d:ℝ)+k)).mpr
  linarith

/-- The auxiliary bulk has the same eigenvalue as the mean of the
scaled exceptional block, independently of its varying dimension. -/
theorem weight_bulk (d k : ℕ) [NeZero d] [NeZero k] :
    (1-weight d k)/(k:ℝ) = weight d k*(1/(d:ℝ)) := by
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hdk : (d:ℝ)+(k:ℝ) ≠ 0 := ne_of_gt (by positivity)
  unfold weight
  field_simp
  ring

/-- The varying-dimensional first states preserve the background
logarithmic interval width exactly; only its scalar origin changes. -/
theorem firstState_background {d k : ℕ} [NeZero d] [NeZero k]
    {ω : Matrix (Fin d) (Fin d) ℂ} (hω : ω.PosDef) (ht : ω.trace=1)
    (a B : ℝ) (hlo : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) a ≤ CFC.log ω)
    (hhi : CFC.log ω ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (a+B)) :
    PhysicalSharpness.HasBackgroundBound (firstState ω (weight d k) k) B := by
  have hw := weight_positive d k
  have hw1 := weight_lt_one d k
  have hunit : (0:ℝ)<1/(d:ℝ) := one_div_pos.mpr (by exact_mod_cast NeZero.pos d)
  have hc := log_mean_in_interval hω ht a B hlo hhi
  have hbulk : (0:ℝ) < (1-weight d k)/k := by
    exact div_pos (sub_pos.mpr hw1) (by exact_mod_cast NeZero.pos k)
  rw [PhysicalSharpness.HasBackgroundBound,firstState,
    log_directSum (hω.smul hw) (scalar_posDef k hbulk),
    CFC.log_smul' ω hw hω.isStrictlyPositive,CFC.log_algebraMap,
    weight_bulk,log_mul hw.ne' hunit.ne']
  refine ⟨log (weight d k)+a,?_,?_⟩
  · rw [← directSum_scalar d k]
    apply directSum_mono
    · simpa only [map_add,add_comm] using
        add_le_add_left hlo (algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (log (weight d k)))
    · exact algebraMap_mono _ (by linarith [hc.1])
  · rw [← directSum_scalar d k]
    apply directSum_mono
    · simpa only [map_add,add_assoc,add_comm,add_left_comm] using
        add_le_add_left hhi (algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (log (weight d k)))
    · exact algebraMap_mono _ (by linarith [hc.2])

/-- A common scalar interval for the exceptional perturbation and the
bulk correction is an actual logarithmic oscillation bound for the states. -/
theorem pair_contrast {d k : ℕ} [NeZero k]
    {ω L : Matrix (Fin d) (Fin d) ℂ} (hω : ω.PosDef) (hL : L.IsHermitian)
    {w : ℝ} (hw : 0 < w) (hw1 : w < 1) (hT : w*tiltedTrace ω L < 1)
    (c Δ : ℝ) (hlo : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) c ≤ L)
    (hhi : L ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (c+Δ))
    (hbulk : bulkContrast (tiltedTrace ω L) w ∈ Set.Icc c (c+Δ)) :
    Oscillation.HasLogOscillationBound (firstState ω w k) (secondState ω L w k) Δ := by
  refine ⟨c,?_,?_⟩
  · rw [logContrast hω hL hw hw1 hT,← directSum_scalar d k]
    exact directSum_mono hlo (algebraMap_mono _ hbulk.1)
  · rw [logContrast hω hL hw hw1 hT,← directSum_scalar d k]
    exact directSum_mono hhi (algebraMap_mono _ hbulk.2)

end
end InformationUnification.FrontierDilution
