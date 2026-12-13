import InformationUnification.ClassicalErasure

/-!
# Uniform-output symmetric channels with every intermediate capacity

The identity/uniform mixture is an actual stochastic channel. Its uniform
input globally maximizes mutual information, and continuity realizes every
capacity from zero to the logarithm of the alphabet size.
-/

namespace InformationUnification.ClassicalSymmetric
open Finset Real Extensions.Dispersion
open InformationUnification.Capacity
noncomputable section
variable {N : ℕ}

def diagonalProbability (N : ℕ) (s : ℝ) : ℝ := s+(1-s)/N
def offProbability (N : ℕ) (s : ℝ) : ℝ := (1-s)/N
def channel (s : ℝ) (i j : Fin N) : ℝ :=
  if i=j then diagonalProbability N s else offProbability N s
def rowCapacity (N : ℕ) (s : ℝ) : ℝ :=
  log N+diagonalProbability N s*log (diagonalProbability N s)+
    ((N:ℝ)-1)*offProbability N s*log (offProbability N s)

theorem sum_one_distinguished (f : ℝ → ℝ) (a b : ℝ) (i : Fin N) :
    (∑ j : Fin N, f (if i=j then a else b))=f a+((N:ℝ)-1)*f b := by
  classical
  calc
    _ = ∑ j : Fin N, ((if i=j then f a-f b else 0)+f b) := by
      apply sum_congr rfl
      intro j _
      by_cases hij : i=j <;> simp [hij]
    _ = _ := by
      simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

theorem channel_symmetric (s : ℝ) (i j : Fin N) : channel s i j=channel s j i := by
  simp only [channel,eq_comm]

theorem channel_rows [NeZero N] (s : ℝ) (i : Fin N) : ∑ j, channel s i j=1 := by
  unfold channel
  rw [sum_one_distinguished (fun x => x)]
  unfold diagonalProbability offProbability
  field_simp [NeZero.ne (N:ℝ)]
  ring

theorem channel_columns [NeZero N] (s : ℝ) (j : Fin N) : ∑ i, channel s i j=1 := by
  simp_rw [channel_symmetric s _ j]
  exact channel_rows s j

theorem channel_nonneg (s : ℝ) (hs : s ∈ Set.Icc 0 1) (i j : Fin N) :
    0 ≤ channel s i j := by
  unfold channel diagonalProbability offProbability
  have hns : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  split_ifs
  · exact add_nonneg hs.1 (div_nonneg hns (Nat.cast_nonneg N))
  · exact div_nonneg hns (Nat.cast_nonneg N)

theorem row_divergence [NeZero N] (s : ℝ) (i : Fin N) :
    (∑ j, channel s i j*log (channel s i j/(1/N)))=rowCapacity N s := by
  have hN : (N:ℝ)≠0 := NeZero.ne _
  have hc (w : ℝ) : w*log (w/(1/N))=w*log w+w*log N := by
    by_cases hw : w=0
    · simp [hw]
    · rw [log_div hw (one_div_ne_zero hN),one_div,log_inv]
      ring
  simp_rw [hc]
  rw [sum_add_distrib,← sum_mul,channel_rows,one_mul]
  unfold channel
  rw [sum_one_distinguished (fun x => x*log x)]
  unfold rowCapacity
  ring

theorem balanced [NeZero N] (s : ℝ) (hs : s ∈ Set.Icc 0 1) :
    Balanced (ClassicalErasure.prior (N := N)) (channel s) (fun _ => 1/N) (rowCapacity N s) := by
  have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  refine ⟨ClassicalErasure.prior_nonneg,ClassicalErasure.prior_sum,
    channel_nonneg s hs,channel_rows s,?_,?_,?_,row_divergence s⟩
  · intro j
    positivity
  · simp [hN.ne']
  · intro j
    unfold ClassicalErasure.prior
    rw [← mul_sum,channel_columns,mul_one]

theorem rowCapacity_continuous (N : ℕ) : Continuous (rowCapacity N) := by
  have ha : Continuous (diagonalProbability N) := by unfold diagonalProbability; fun_prop
  have hb : Continuous (offProbability N) := by unfold offProbability; fun_prop
  have hconst : Continuous (fun _ : ℝ => log N) := continuous_const
  have hh := (hconst.add (continuous_mul_log.comp ha)).add
    ((continuous_mul_log.comp hb).const_mul ((N:ℝ)-1))
  convert hh using 1
  funext s
  dsimp only [Pi.add_apply,Function.comp_def]
  unfold rowCapacity
  ring

theorem rowCapacity_zero [NeZero N] : rowCapacity N 0=0 := by
  simp only [rowCapacity,diagonalProbability,offProbability,sub_zero,zero_add,one_div,log_inv]
  field_simp [NeZero.ne (N:ℝ)]
  ring

theorem rowCapacity_one (N : ℕ) : rowCapacity N 1=log N := by
  simp [rowCapacity,diagonalProbability,offProbability]

/-- Every target between the endpoint capacities is attained by an actual
symmetric channel with uniform input and uniform output. -/
theorem exists_balanced_capacity [NeZero N] (C : ℝ) (hC : 0 ≤ C) (hupper : C ≤ log N) :
    ∃ s : ℝ, s ∈ Set.Icc 0 1 ∧
      Balanced (ClassicalErasure.prior (N := N)) (channel s) (fun _ => 1/N) C := by
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    (rowCapacity_continuous N).continuousOn
    (show C ∈ Set.Icc (rowCapacity N 0) (rowCapacity N 1) by
      rw [rowCapacity_zero,rowCapacity_one]
      exact ⟨hC,hupper⟩)
  exact ⟨s,hs,he ▸ balanced s hs⟩

end
end InformationUnification.ClassicalSymmetric
