import Std
open Lean.Grind
namespace Higher
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {I J : Type}

/-- Expectation over the finite law on rows. -/
def E (rows : List I) (p f : I → K) := (rows.map (fun i => p i * f i)).sum

/-- A sum of column entries with the original scale coefficients. -/
def rowSum (cols : List J) (a : J → K) (f : J → I → K) (i : I) :=
  (cols.map (fun j => a j * f j i)).sum

private theorem lin (rows : List I) (p f g : I → K) (a b : K) :
    E rows p (fun i => a*f i + b*g i) = a*E rows p f + b*E rows p g := by
  induction rows with
  | nil => simp [E]; grind
  | cons i rows ih =>
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
private theorem agree (rows : List I) (p f g : I → K)
    (eq : ∀ i ∈ rows, f i = g i) : E rows p f = E rows p g := by
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    have h := ih (fun j hj => eq j (by simp [hj]))
    have hi := eq i (by simp)
    simp only [E,List.map_cons,List.sum_cons] at h ⊢
    rw [hi,h]

/-- Columnwise scale stationarity and complementary slackness imply E m = V.
The low row may have slack because its multiplier is zero. -/
theorem mean_multiplier (rows : List I) (cols : List J) (p m : I → K) (a : J → K)
    (gain cost : J → I → K) (V : K)
    (stationary : ∀ j ∈ cols, E rows p (fun i => gain j i - m i * cost j i) = 0)
    (slack : ∀ i ∈ rows, m i * rowSum cols a cost i = m i)
    (value : E rows p (rowSum cols a gain) = V) : E rows p m = V := by
  let net := fun (js : List J) (i : I) => rowSum js a gain i - m i * rowSum js a cost i
  have cancel (js : List J)
      (hs : ∀ j ∈ js, E rows p (fun i => gain j i - m i * cost j i) = 0) :
      E rows p (net js) = 0 := by
    induction js with
    | nil =>
      have h := lin rows p m m 0 0
      have eq : net [] = fun i => 0*m i + 0*m i := by
        funext i
        simp [net,rowSum]
        grind
      rw [eq,h]
      grind
    | cons j js ih =>
      have h₁ := hs j (by simp)
      have h₂ := ih (fun l hl => hs l (by simp [hl]))
      have eq : net (j::js) = fun i => a j*(gain j i-m i*cost j i)+1*net js i := by
        funext i
        simp only [net,rowSum,List.map_cons,List.sum_cons]
        grind
      rw [eq,lin rows p (fun i => gain j i-m i*cost j i) (net js) (a j) 1,h₁,h₂]
      grind
  have h := cancel cols stationary
  have eq := agree rows p (net cols) (fun i => 1*rowSum cols a gain i + (-1)*m i)
    (by intro i hi; unfold net; rw [slack i hi]; grind)
  rw [eq,lin rows p (rowSum cols a gain) m 1 (-1),value] at h
  grind

/-- z stands for log r. The identity only uses its supplied value. -/
def phi (r z : K) := r*z-r+1
def gain (r z : K) := (r-1)*(r-1)-2*phi r z

/-- For a fixed column, its high row contributes zero to M.
Writing the expectation over all rows is therefore equivalent to skipping it. -/
def correction (rows : List I) (p m r : I → K) (H μ : K) :=
  E rows p (fun i => r i*(H-r i+m i-μ))

theorem correction_identity (rows : List I) (p m r z : I → K) (H μ lam Z eps V : K)
    (mass : E rows p (fun _ => 1) = 1) (balance : E rows p r = 1)
    (mean : E rows p m = V)
    (stationary : E rows p (fun i => gain (r i) (z i) - m i * phi (r i) (z i)) = 0)
    (contact : ∀ i ∈ rows, 2*(r i-1) - (2+m i)*z i = lam)
    (price : lam = H-2*Z-eps) :
    correction rows p m r H μ = H-1-lam+V-μ ∧
    μ = 2*Z-1+V-correction rows p m r H μ+eps := by
  let f := fun i => gain (r i) (z i)-m i*phi (r i) (z i)
  let A := H-μ-lam-2
  have eq := agree rows p (fun i => r i*(H-r i+m i-μ))
    (fun i => 1*(1*f i + A*r i) + 1*(1*1+1*m i)) (by
      intro i hi
      have c := congrArg (fun x => x * r i) (contact i hi)
      unfold A f gain phi
      grind)
  change E rows p f = 0 at stationary
  rw [lin rows p (fun i => 1*f i+A*r i) (fun i => 1*1+1*m i) 1 1,
      lin rows p f r 1 A,lin rows p (fun _ => 1) m 1 1,mass,mean,balance,stationary] at eq
  unfold correction
  unfold A at eq
  grind

#print axioms mean_multiplier
#print axioms correction_identity
end Higher
