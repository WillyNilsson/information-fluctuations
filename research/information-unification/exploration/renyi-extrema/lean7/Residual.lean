import Prior
open Lean.Grind
namespace BinaryPrior

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- At the near-zero contact take d = |w-z|. At the half contact
take d = 1/2-w. Bounds on j and g accept either orientation.
The middle branch takes a lower estimate q₀ of Q. -/
inductive ResidualData (H q j g k : K) : Prop where
  | zero (d : K) (dist : 0 ≤ d)
      (curvature : 7150000*d*d ≤ q)
      (jUp : j ≤ 21*d) (jLo : -j ≤ 21*d)
      (gUp : g ≤ 31*d) (gLo : -g ≤ 31*d)
  | half (d : K) (dist : 0 ≤ d)
      (curvature : 287*d*d ≤ 100*q) (entropy : 69 ≤ 100*H)
      (jUp : 1000*j ≤ 614*d) (jLo : -(1000*j) ≤ 614*d)
      (gUp : g ≤ 2*d) (gLo : -g ≤ 2*d)
  | middle (q₀ v r A : K)
      (upper : v ≤ r) (lower : -v ≤ r)
      (sign : 900*j+k*g = v ∨ 900*j+k*g = -v)
      (aBound : A ≤ 15+47000*H)
      (qPos : 0 < q₀) (qBound : q₀ ≤ q)
      (test : r*r < 4*A*q₀ ∨ r < 10000*q₀)

variable {H₀ q j g k d : K}

/-- A cell may supply bounds on the unoriented combination V.
Both signs are allowed to account for the orientation of a posterior. -/
theorem cell {v r A q₀ : K} (upper : v ≤ r) (lower : -v ≤ r)
    (sign : 900*j+k*g = v ∨ 900*j+k*g = -v)
    (aBound : A ≤ 15+47000*H₀)
    (qPos : 0 < q₀) (qBound : q₀ ≤ q)
    (test : r*r < 4*A*q₀ ∨ r < 10000*q₀) :
    EitherBound (15+47000*H₀) q₀ (900*j+k*g) ∧ 0 < q := by
  refine ⟨?_, by grind⟩
  rcases test with sq | lin
  · left
    have := OrderedRing.mul_nonneg (show 0 ≤ r-v by grind) (show 0 ≤ r+v by grind)
    have := OrderedRing.mul_le_mul_of_nonneg_right aBound (show 0 ≤ q₀ by grind)
    rcases sign with e | e <;> rw [e] <;> grind
  · right
    grind

theorem residualBound (ent : 0 ≤ H₀) (lo : 0 ≤ k) (hi : k ≤ 27)
    (data : ResidualData H₀ q j g k) :
    EitherBound (15+47000*H₀) q (900*j+k*g) := by
  cases data with
  | zero d dist curvature jUp jLo gUp gLo =>
    left
    have := OrderedRing.mul_le_mul_of_nonneg_left gUp lo
    have := OrderedRing.mul_le_mul_of_nonneg_left gLo lo
    have := OrderedRing.mul_le_mul_of_nonneg_right hi dist
    have := OrderedRing.mul_nonneg
      (show 0 ≤ 19737*d - (900*j+k*g) by grind)
      (show 0 ≤ 19737*d + (900*j+k*g) by grind)
    have := OrderedRing.mul_nonneg dist dist
    have := OrderedRing.mul_nonneg ent (show 0 ≤ q by grind)
    grind
  | half d dist curvature entropy jUp jLo gUp gLo =>
    left
    have := OrderedRing.mul_le_mul_of_nonneg_left gUp lo
    have := OrderedRing.mul_le_mul_of_nonneg_left gLo lo
    have := OrderedRing.mul_le_mul_of_nonneg_right hi dist
    have := OrderedRing.mul_nonneg
      (show 0 ≤ 607*d - (900*j+k*g) by grind)
      (show 0 ≤ 607*d + (900*j+k*g) by grind)
    have := OrderedRing.mul_nonneg dist dist
    have := OrderedRing.mul_le_mul_of_nonneg_right entropy (show 0 ≤ q by grind)
    grind
  | middle q₀ v r A up low sign ab qp qb test =>
    have pass := (cell up low sign ab qp qb test).1
    have := OrderedRing.mul_le_mul_of_nonneg_left qb ent
    unfold EitherBound at *
    grind

variable {xs : List (Atom K)} {B a δ b c m h S D I J : K}

/-- The posterior residual alternatives in the strict near-uniform comparison
follow from endpoint bounds and middle cell enclosures. -/
theorem strictFromRegions (w : Law xs m δ I J) (hm : 0 < m) (small : 10000*m ≤ 1)
    (ent : ∀ i ∈ xs, 0 ≤ H i)
    (regions : ∀ i ∈ xs, ResidualData (H i) (Q B a i) (RJ b i) (RG c i) h)
    (db : 100000*δ ≤ 1056) (bb : 10000000*b ≤ 2)
    (i0 : 0 ≤ I) (jb : 999*m ≤ 1000*J)
    (ib : I ≤ m*m) (ab : 1000*a ≤ 1443) (cb : c ≤ 1) (hb : 0 ≤ h)
    (hu : h ≤ 27)
    (rel : D = h*m*S) (s1 : 1 ≤ S) (sb : S-1 ≤ 370*S*m*m)
    (n0 : B-a*δ ≤ 1) :
    moment xs S D < B-a*δ :=
  strict w hm small ent (fun i hi => residualBound (ent i hi) hb hu (regions i hi))
    db bb i0 jb ib ab cb hb rel s1 sb n0

#print axioms residualBound
#print axioms cell
#print axioms strictFromRegions
end BinaryPrior
