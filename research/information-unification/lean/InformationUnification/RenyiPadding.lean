import InformationUnification.RenyiCompact
import InformationUnification.RenyiSharp

namespace InformationUnification.Renyi
open Real Finset Capacity CapacityFractional
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y] {d : ℕ}

private def pad {A : Type*} (e : A ↪ Fin d) (p : A → ℝ) :=
  Function.extend e p (fun _ => (0 : ℝ))

private theorem pad_nonneg {A : Type*} (e : A ↪ Fin d) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i)
    (k : Fin d) : 0 ≤ pad e p k := by
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hk
    simpa only [pad,e.injective.extend_apply] using hp i
  · unfold pad
    rw [Function.extend_apply' _ _ _ hk]

private theorem pad_eval {A : Type*} [Fintype A] (e : A ↪ Fin d) (p : A → ℝ)
    (f : Fin d → ℝ) : ∑ k, pad e p k*f k = ∑ i, p i*f (e i) := by
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro j hj
    unfold pad
    rw [Function.extend_apply' _ _ _ hj,zero_mul]
  · intro i
    rw [pad,e.injective.extend_apply]

private theorem pad_prob {A : Type*} [Fintype A] (e : A ↪ Fin d) (p : A → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) : prob (pad e p) :=
  ⟨pad_nonneg e p hp,by simpa only [mul_one,hs] using pad_eval e p (fun _ => 1)⟩

private theorem transform (W : X → Y → ℝ) (e : Y ↪ Fin d) (g : Fin d → X)
    (r : Fin d → ℝ) (p : X → ℝ)
    (link : ∀ f : X → ℝ, ∑ k, r k*f (g k) = ∑ i, p i*f i) (K : ℝ → ℝ) :
    let V := fun k => pad e (W (g k))
    (∑ k, ∑ j, r k * V k j * K (V k j/outputLaw r V j)) =
      ∑ i, ∑ y, p i*W i y*K (W i y/outputLaw p W y) := by
  intro V
  have law_eq (y : Y) : outputLaw r V (e y) = outputLaw p W y := by
    unfold outputLaw V pad
    simp_rw [e.injective.extend_apply]
    exact link (fun i => W i y)
  simp_rw [mul_assoc, ← mul_sum]
  rw [← link (fun i => ∑ y, W i y * K (W i y / outputLaw p W y))]
  apply sum_congr rfl
  intro k _
  congr 1
  unfold V
  rw [pad_eval]
  apply sum_congr rfl
  intro y _
  rw [show pad e (W (g k)) (e y) = W (g k) y from e.injective.extend_apply _ _ y,law_eq]

/-- Every admissible smaller experiment has an equal-moment square representative.
Competitors on the enlarged input alphabet are pushed back by merging copies. -/
theorem square_representative {C : ℝ} (t : ℝ) (p : X → ℝ) (W : X → Y → ℝ)
    (hx : Fintype.card X ≤ d) (hy : Fintype.card Y ≤ d)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hw : ∀ i j, 0 ≤ W i j) (hr : ∀ i, ∑ j, W i j = 1)
    (he : mutualInformation p W = C)
    (ho : ∀ r : X → ℝ, (∀ i, 0 ≤ r i) → (∑ i, r i = 1) → mutualInformation r W ≤ C) :
    ∃ z ∈ feasible d C, obj t z = moment p W (outputLaw p W) t := by
  classical
  obtain ⟨x,_,_⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  let _ : Nonempty X := ⟨x⟩
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X ≤ Fintype.card (Fin d) by simpa using hx)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Y ≤ Fintype.card (Fin d) by simpa using hy)
  let g := Function.invFun u
  have left : Function.LeftInverse g u := Function.leftInverse_invFun u.injective
  let V := fun k => pad e (W (g k))
  have link (f : X → ℝ) : ∑ k, pad u p k*f (g k) = ∑ i, p i*f i := by
    rw [pad_eval u p (fun k => f (g k))]
    simp_rw [show ∀ i, g (u i) = i from left]
  refine ⟨(pad u p,V),?_,transform W e g _ _ link (fun w => w^t)⟩
  refine (feasible_iff (pad_prob u p hp hs)
    (fun k => pad_prob e (W (g k)) (hw _) (hr _))).mpr ⟨(transform W e g _ _ link log).trans he,?_⟩
  intro r h
  let w := fun i => ∑ k, if g k = i then r k else 0
  have hw' (i : X) : 0 ≤ w i :=
    sum_nonneg fun k _ => by split <;> [exact h.1 k;exact le_rfl]
  have back (f : X → ℝ) : ∑ k, r k*f (g k) = ∑ i, w i*f i := by
    unfold w
    simp_rw [sum_mul]
    rw [sum_comm (f := fun i k => (if g k = i then r k else 0)*f i)]
    simp [ite_mul]
  have hw1 : ∑ i, w i = 1 := by simpa only [mul_one,h.2] using (back (fun _ => 1)).symm
  exact (transform W e g r w back log).le.trans (ho w hw' hw1)

end
end InformationUnification.Renyi

namespace InformationUnification.Renyi
open Real Finset
open scoped ComplexOrder
variable {n X : Type*} [Fintype n] [DecidableEq n] [Fintype X]

/-- At information above log(d−1), any allowed output space has dimension d. -/
theorem full_dimension {d : ℕ} (hd : 1 < (d : ℝ)) (hn : Fintype.card n ≤ d)
    (p : X → ℝ) (ρ : X → Matrix n n ℂ) (hp : ∀ x, 0 ≤ p x) (hunit : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).PosSemidef) (htrace : ∀ x, (ρ x).trace = 1)
    (lo : log ((d : ℝ)-1) < Channel.information p ρ) : Fintype.card n = d := by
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
  by_contra hne
  have hc : (Fintype.card n : ℝ) + 1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt (hn.lt_of_ne hne)
  have hpos := sub_pos.mpr hd
  have hh := sum_le_sum (s := univ) (fun i _ =>
    entropy_tangent (hσ.eigenvalues_nonneg i) (inv_pos.mpr hpos))
  rw [sum_neg_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum,
    mass,mul_one,log_inv] at hh
  have hb : (Fintype.card n : ℝ) * ((d : ℝ)-1)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hpos]
    linarith
  linarith only [lo,hi,hh,hb]

end InformationUnification.Renyi
