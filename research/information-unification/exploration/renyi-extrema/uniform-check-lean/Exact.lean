import Compress
import Profiles
open Lean.Grind
namespace SparseLaw
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I R : Type}

/-- Ratios at an optimal prior after column weights are divided by capacity.
The scale weights in this predicate need not produce stochastic rows. -/
structure Balanced (rs : List R) (cs : List I) (p : R → K) (a : I → K)
    (r : R → I → K) (φ : K → K) : Prop where
  row : ∀ i ∈ rs, 0 < p i
  col : ∀ j ∈ cs, 0 < a j
  nn : ∀ i ∈ rs, ∀ j ∈ cs, 0 ≤ r i j
  mass : dot rs p (fun _ => 1) = 1
  balance : ∀ j ∈ cs, dot rs p (fun i => r i j) = 1
  cost : ∀ i ∈ rs, dot cs a (fun j => φ (r i j)) = 1

def moment (rs : List R) (cs : List I) (p : R → K) (a : I → K)
    (r : R → I → K) : K :=
  dot rs p (fun i => dot cs a (fun j => (r i j - 1) * (r i j - 1)))

/-- The remaining optimization hypothesis is explicit.
It is the original exact limiting-profile statement in dimension d. -/
def Endpoint (φ : K → K) (d : Nat) (B : K) : Prop :=
  ∀ M : Dimension.Profile K, M.ExactAt φ d →
    2 + M.gain (fun t => (t-1)*(t-1)-2*φ t) ≤ B

abbrev embed (b : Nat) (rs : List R) (cs : List I) (p : R → K) (a : I → K)
    (r : R → I → K) : Dimension.Profile K where
  I := R
  J := I
  U := Nat
  rows := rs
  cols := cs
  quad := List.range (b-cs.length)
  p := p
  scale := a
  r := r
  u := fun _ _ => 0

variable {rs : List R} {cs : List I} {p : R → K} {a : I → K}
  {r : R → I → K} {φ : K → K} {b : Nat} {B : K}

theorem zeroQuad (b : Nat) (i : R) :
    (embed b rs cs p a r).sq i = 0 := by
  change Dimension.total (List.range (b-cs.length)) (fun _ => (0:K)*0) = 0
  simp only [Semiring.mul_zero,Dimension.zeros]

/-- Every sparse cost system satisfying the balance equations is
an exact profile in dimension b+1, with all vector entries zero. -/
theorem valid (w : Balanced rs cs p a r φ)
    (hr : rs.length ≤ b+1) (hc : cs.length ≤ b) :
    (embed b rs cs p a r).ExactAt φ (b+1) := by
  refine ⟨⟨w.row,w.col,w.nn,?_,w.balance,?_,?_⟩,hr,?_⟩
  · have h := w.mass
    simp only [dot,Semiring.mul_one] at h
    exact h
  · intro l _
    exact zeroRight p (fun _ _ => rfl)
  · intro i hi
    have e : (embed b rs cs p a r).cost φ i = 1 := by
      unfold Dimension.Profile.cost
      rw [zeroQuad,Semiring.add_zero]
      exact w.cost i hi
    exact ⟨Std.le_of_eq e,fun _ => e⟩
  · change cs.length + (List.range (b-cs.length)).length + 1 = b+1
    rw [List.length_range]
    omega

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem score (b : Nat) (w : Balanced rs cs p a r φ) :
    2 + (embed b rs cs p a r).gain (fun t => (t-1)*(t-1)-2*φ t)
      = moment rs cs p a r := by
  let f := fun i => dot cs a (fun j => (r i j - 1) * (r i j - 1))
  have roweq (i : R) (hi : i ∈ rs) :
      (embed b rs cs p a r).rare (fun t => (t-1)*(t-1)-2*φ t) i = f i - 2*1 := by
    change dot cs a (fun j => (r i j - 1) * (r i j - 1) - 2*φ (r i j)) = _
    rw [right cs 2 a (fun j => (r i j - 1) * (r i j - 1)) (fun j => φ (r i j)),w.cost i hi]
  change 2 + dot rs p ((embed b rs cs p a r).rare (fun t => (t-1)*(t-1)-2*φ t)) = dot rs p f
  have cmp : dot rs p ((embed b rs cs p a r).rare (fun t => (t-1)*(t-1)-2*φ t))
      = dot rs p (fun i => f i - 2*1) := replaceOn (fun _ _ => rfl) roweq
  rw [cmp,right rs 2 p f (fun _ => 1),w.mass]
  grind

theorem smallBound (upper : Endpoint φ (b+1) B) (w : Balanced rs cs p a r φ)
    (hr : rs.length ≤ b+1) (hc : cs.length ≤ b) :
    moment rs cs p a r ≤ B := by
  rw [← score b w]
  exact upper _ (valid w hr hc)

#print axioms valid
#print axioms score
#print axioms smallBound

end SparseLaw
