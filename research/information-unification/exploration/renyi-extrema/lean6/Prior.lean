import Std
open Lean.Grind
namespace BinaryPrior

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- At posterior x use entropy contributions -x log x, -(1-x) log(1-x)
and powers x^T, (1-x)^T. Only their algebraic properties are needed. -/
structure Atom (K : Type) where
  weight : K
  x : K
  leftH : K
  rightH : K
  leftP : K
  rightP : K

def E (xs : List (Atom K)) (f : Atom K → K) :=
  (xs.map fun i => i.weight * f i).sum

def H (i : Atom K) := i.leftH + i.rightH
def bias (i : Atom K) := 2*i.x - 1
def power (i : Atom K) := i.leftP + i.rightP
def diff (i : Atom K) := i.leftP - i.rightP

/-- These residuals already include the orientation sign. -/
def RJ (b : K) (i : Atom K) := i.rightH - i.leftH - b*bias i
def RG (b : K) (i : Atom K) := (1-b)*bias i - diff i

/-- B = 1 - F(z) + a H(z). -/
def Q (B a : K) (i : Atom K) := B - power i - a*H i
def moment (xs : List (Atom K)) (S D : K) :=
  E xs (fun i => (S+D)*i.leftP + (S-D)*i.rightP)

def EitherBound (A q r : K) : Prop :=
  r*r ≤ 4*A*q ∨ (r ≤ 10000*q ∧ -r ≤ 10000*q)

private theorem square (x : K) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact OrderedRing.mul_nonneg hx hx
  have := OrderedRing.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
  grind

theorem orient {A q r : K} (h : EitherBound A q r) : EitherBound A q (-r) := by
  unfold EitherBound at *
  grind

theorem complete {A q r m : K} (ha : 0 < A) (hm : 0 < m)
    (hs : 10000*m ≤ 1) (cert : EitherBound A q r) :
    0 ≤ q + m*r + m*m*A := by
  rcases cert with h | ⟨h,k⟩
  · have := square (r+2*m*A)
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos ha (show 0 < -(q + m*r + m*m*A) by grind)
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_left k (show 0 ≤ m by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left hs (show 0 ≤ q by grind)
  have := OrderedRing.mul_pos (OrderedRing.mul_pos hm hm) ha
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
private theorem lin (xs : List (Atom K)) (c d e : K) (f g : Atom K → K) :
    E xs (fun i => c+d*f i+e*g i) =
    c*E xs (fun _ => 1) + d*E xs f + e*E xs g := by
  induction xs with
  | nil => simp [E]; grind
  | cons i xs ih =>
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    grind

private theorem positive {xs : List (Atom K)} {f : Atom K → K}
    (wt : ∀ i ∈ xs, 0 ≤ i.weight) (ok : ∀ i ∈ xs, 0 ≤ f i) : 0 ≤ E xs f := by
  induction xs with
  | nil => simp [E]
  | cons i xs ih =>
    have := ih (fun j hj => wt j (by simp [hj])) (fun j hj => ok j (by simp [hj]))
    have := OrderedRing.mul_nonneg (wt i (by simp)) (ok i (by simp))
    rw [show E (i::xs) f = i.weight*f i + E xs f by simp [E]]
    grind

variable {xs : List (Atom K)} {B a δ b c m h S D I J : K}

structure Law (xs : List (Atom K)) (m δ I J : K) : Prop where
  wt : ∀ i ∈ xs, 0 ≤ i.weight
  norm : E xs (fun _ => 1) = 1
  mean : 2*E xs Atom.x = 1-m
  left : 2*E xs Atom.leftH = (1-m)*δ - (I-J)
  right : 2*E xs Atom.rightH = (1+m)*δ - (I+J)

theorem identities (w : Law xs m δ I J) (b c : K) :
    E xs H = δ-I ∧ E xs (RJ b) = m*(δ+b)-J ∧
    E xs (RG c) = -(1-c)*m - E xs diff := by
  have eb : E xs bias = -m := by
    have := w.mean
    rw [show bias (K:=K) = (fun i => -1+2*i.x+0*i.x) by funext i; unfold bias; grind,
      lin, w.norm]
    grind
  have l := w.left
  have r := w.right
  have hh : E xs H = δ-I := by
    rw [show H (K:=K) = (fun i => 0+1*i.leftH+1*i.rightH) by funext i; unfold H; grind,
      lin, w.norm]
    grind
  refine ⟨hh,?_,?_⟩
  · rw [show RJ b = (fun i => 0+1*(0+1*i.rightH+(-1)*i.leftH)+(-b)*bias i)
        by funext i; unfold RJ; grind, lin, lin, w.norm, eb]
    grind
  rw [show RG c = (fun i => 0+(1-c)*bias i+(-1)*diff i)
        by funext i; unfold RG; grind, lin, w.norm, eb]
  grind

def loss (B a h m c : K) (i : Atom K) := Q B a i + h*m*RG c i

theorem expand (w : Law xs m δ I J) (rel : D = h*m*S) (B a c : K) :
    moment xs S D = S*((B-a*δ) + a*I - h*m*m*(1-c) - E xs (loss B a h m c)) := by
  obtain ⟨hh,_,gg⟩ := identities w 0 c
  rw [show loss B a h m c = (fun i => 0+1*(B+(-1)*power i+(-a)*H i)+(h*m)*RG c i)
      by funext i; unfold loss Q; grind, lin, lin, w.norm, hh, gg]
  unfold moment
  rw [show (fun i : Atom K => (S+D)*i.leftP+(S-D)*i.rightP) =
      (fun i => 0+S*power i+D*diff i) by funext i; unfold power diff; grind,
      lin, w.norm, rel]
  grind

theorem average (w : Law xs m δ I J) (hm : 0 < m) (small : 10000*m ≤ 1)
    (ent : ∀ i ∈ xs, 0 ≤ H i)
    (cert : ∀ i ∈ xs, EitherBound (15+47000*H i) (Q B a i) (900*RJ b i+h*RG c i))
    (db : 100000*δ ≤ 1056) (bb : 10000000*b ≤ 2)
    (i0 : 0 ≤ I) (jb : 999*m ≤ 1000*J) :
    378*m*m < E xs (loss B a h m c) := by
  have pos : 0 ≤ E xs (fun i => 15*m*m+1*loss B a h m c i+
      1*(0+(900*m)*RJ b i+(47000*m*m)*H i)) := by
    apply positive w.wt
    intro i hi
    have := complete (show 0 < 15+47000*H i by have := ent i hi; grind)
      hm small (cert i hi)
    unfold loss
    grind
  obtain ⟨hh,jj,_⟩ := identities w b c
  rw [lin,lin,w.norm,hh,jj] at pos
  have mm := OrderedRing.mul_pos hm hm
  have := OrderedRing.mul_le_mul_of_nonneg_left jb (show 0 ≤ m by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left
    (show 900*(δ+b)+47000*(δ-I) ≤ 506 by grind) (show 0 ≤ m*m by grind)
  grind

/-- S - 1 ≤ 370 S m² is the cleared normalization bound. -/
theorem strict (w : Law xs m δ I J) (hm : 0 < m) (small : 10000*m ≤ 1)
    (ent : ∀ i ∈ xs, 0 ≤ H i)
    (cert : ∀ i ∈ xs, EitherBound (15+47000*H i) (Q B a i) (900*RJ b i+h*RG c i))
    (db : 100000*δ ≤ 1056) (bb : 10000000*b ≤ 2)
    (i0 : 0 ≤ I) (jb : 999*m ≤ 1000*J)
    (ib : I ≤ m*m) (ab : 1000*a ≤ 1443) (cb : c ≤ 1) (hb : 0 ≤ h)
    (rel : D = h*m*S) (s1 : 1 ≤ S) (sb : S-1 ≤ 370*S*m*m)
    (n0 : B-a*δ ≤ 1) :
    moment xs S D < B-a*δ := by
  have av := average w hm small ent cert db bb i0 jb
  rw [expand w rel B a c]
  have mm := OrderedRing.mul_pos hm hm
  have := OrderedRing.mul_le_mul_of_nonneg_left ab i0
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hb (show 0 ≤ m*m by grind))
    (show 0 ≤ 1-c by grind)
  have neg : 0 < E xs (loss B a h m c) + h*m*m*(1-c) - a*I - 370*m*m := by grind
  have := OrderedRing.mul_pos (show 0 < S by grind) neg
  have := OrderedRing.mul_le_mul_of_nonneg_left n0 (show 0 ≤ S-1 by grind)
  grind

#print axioms orient
#print axioms complete
#print axioms identities
#print axioms expand
#print axioms average
#print axioms strict
end BinaryPrior
