import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A compact-domain boundary minimum principle

A small negative quadratic perturbation turns a nonpositive directional
curvature into a strictly negative one. Compactness then forces the
perturbed minimum to the boundary, and letting the perturbation vanish
gives the unperturbed result. No implicit-function or gluing argument is
needed. Curvatures below are actual second derivatives of the function.
-/

namespace InformationUnification.BoundaryMinimum
open Set Filter
open scoped Topology
noncomputable section

theorem second_derivative_nonnegative_at_minimum {f : ℝ → ℝ} {x : ℝ}
    (hc : ContinuousAt f x) (hmin : IsLocalMin f x) :
    0 ≤ deriv (deriv f) x := by
  by_contra hn
  have hneg : deriv (deriv f) x < 0 := lt_of_not_ge hn
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmin,hmax] with y hy hz
    exact le_antisymm hz hy
  have hh := he.deriv.deriv_eq
  simp only [deriv_const'] at hh
  linarith

def secondAlong (f : ℝ × ℝ → ℝ) (x v : ℝ × ℝ) : ℝ :=
  deriv (deriv (fun t : ℝ => f (x+t • v))) 0

def hessian (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) := fderiv ℝ (fderiv ℝ f) x

private theorem affine_line_derivative (x v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x+s • v) v t := by
  simpa only [zero_add,one_smul] using!
    (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)

theorem secondAlong_eq_hessian {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x v : ℝ × ℝ) : secondAlong f x v = hessian f x v v := by
  have he : deriv (fun s : ℝ => f (x+s • v)) =
      fun s => fderiv ℝ f (x+s • v) v := by
    funext t
    exact ((hf.differentiable (by norm_num) (x+t • v)).hasFDerivAt.comp_hasDerivAt
      t (affine_line_derivative x v t)).deriv
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hh := (hd (x+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0
    (affine_line_derivative x v 0)
  have hh' := hh.clm_apply (hasDerivAt_const (0:ℝ) v)
  unfold secondAlong
  rw [he]
  simpa only [zero_smul,add_zero,ContinuousLinearMap.map_zero,hessian,Function.comp_def]
    using hh'.deriv

def hessianXX (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) := hessian f x (1,0) (1,0)
def hessianXY (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :=
  (hessian f x (1,0) (0,1)+hessian f x (0,1) (1,0))/2
def hessianYY (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) := hessian f x (0,1) (0,1)

theorem secondAlong_quadratic {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x v : ℝ × ℝ) : secondAlong f x v =
      hessianXX f x*v.1^2+2*hessianXY f x*v.1*v.2+hessianYY f x*v.2^2 := by
  rw [secondAlong_eq_hessian hf]
  have hv : v=v.1 • ((1,0):ℝ × ℝ)+v.2 • ((0,1):ℝ × ℝ) := by ext <;> simp
  calc
    hessian f x v v = hessian f x
        (v.1 • ((1,0):ℝ × ℝ)+v.2 • ((0,1):ℝ × ℝ))
        (v.1 • ((1,0):ℝ × ℝ)+v.2 • ((0,1):ℝ × ℝ)) := by rw [← hv]
    _ = _ := by
      simp only [map_add,map_smul,add_apply,
        smul_apply,smul_eq_mul,hessianXX,hessianXY,hessianYY]
      ring

def perturb (f : ℝ × ℝ → ℝ) (ε : ℝ) : ℝ × ℝ → ℝ :=
  fun x => f x-ε*x.1^2

private theorem line_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x v : ℝ × ℝ) : ContDiff ℝ 2 (fun t : ℝ => f (x+t • v)) :=
  hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

theorem secondAlong_perturb {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x v : ℝ × ℝ) (ε : ℝ) :
    secondAlong (perturb f ε) x v = secondAlong f x v-2*ε*v.1^2 := by
  let g := fun t : ℝ => f (x+t • v)
  have hg : ContDiff ℝ 2 g := line_contDiff hf x v
  have hp (t : ℝ) : HasDerivAt (fun u : ℝ => ε*(x.1+u*v.1)^2)
      (ε*(2*(x.1+t*v.1)*v.1)) t := by
    convert ((((hasDerivAt_id t).mul_const v.1).const_add x.1).pow 2).const_mul ε
      using 1 <;> first | rfl | (dsimp; ring)
  have he : deriv (fun t : ℝ => perturb f ε (x+t • v)) =
      fun t => deriv g t-ε*(2*(x.1+t*v.1)*v.1) := by
    funext t
    have hh := ((hg.differentiable (by norm_num) t).hasDerivAt).sub (hp t)
    convert! hh.deriv using 1
  have hp' : HasDerivAt (fun t : ℝ => ε*(2*(x.1+t*v.1)*v.1))
      (2*ε*v.1^2) 0 := by
    convert (((((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add x.1).const_mul 2).mul_const
      v.1).const_mul ε using 1 <;> first | rfl | ring
  unfold secondAlong
  rw [he]
  exact (((hg.differentiable_deriv_two 0).hasDerivAt).sub hp').deriv

private theorem perturbed_minimum_boundary {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {S : Set (ℝ × ℝ)} (hS : IsCompact S) (hne : S.Nonempty)
    (hcurv : ∀ x ∈ interior S, ∃ v : ℝ × ℝ, v.1 ≠ 0 ∧ secondAlong f x v ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ S, x ∉ interior S ∧ IsMinOn (perturb f ε) S x := by
  have hc : Continuous (perturb f ε) := by
    unfold perturb
    exact hf.continuous.sub (continuous_const.mul (continuous_fst.pow 2))
  obtain ⟨x,hx,hmin⟩ := hS.exists_isMinOn hne hc.continuousOn
  refine ⟨x,hx,?_,hmin⟩
  intro hi
  obtain ⟨v,hv,hv2⟩ := hcurv x hi
  have hl := hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hi)
  have hcpath : ContinuousAt (fun t : ℝ => x+t • v) 0 := by fun_prop
  have hm : IsLocalMin (fun t : ℝ => perturb f ε (x+t • v)) 0 := by
    have hh : IsLocalMin (perturb f ε) (x+(0:ℝ) • v) := by simpa using hl
    exact hh.comp_continuous (g := fun t : ℝ => x+t • v) (b := 0) hcpath
  have hnonneg := second_derivative_nonnegative_at_minimum
    (hc.continuousAt.comp hcpath) hm
  change 0 ≤ secondAlong (perturb f ε) x v at hnonneg
  rw [secondAlong_perturb hf] at hnonneg
  have hp := mul_pos hε (sq_pos_of_ne_zero hv)
  nlinarith

/-- A compact planar domain's minimum is attained on its boundary if at
each interior point some direction with nonzero first coordinate has
nonpositive actual second derivative. -/
theorem exists_boundary_minimum {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {S : Set (ℝ × ℝ)} (hS : IsCompact S) (hne : S.Nonempty)
    (hcurv : ∀ x ∈ interior S, ∃ v : ℝ × ℝ, v.1 ≠ 0 ∧ secondAlong f x v ≤ 0) :
    ∃ x ∈ frontier S, IsMinOn f S x := by
  have hfro : frontier S = S \ interior S := by
    rw [frontier, hS.isClosed.closure_eq]
  have hcompact : IsCompact (frontier S) := by
    rw [hfro]
    exact hS.diff isOpen_interior
  have hne' : (frontier S).Nonempty := by
    obtain ⟨x,hx,hn,_⟩ := perturbed_minimum_boundary hf hS hne hcurv (by norm_num : (0:ℝ)<1)
    exact ⟨x,by rw [hfro]; exact ⟨hx,hn⟩⟩
  obtain ⟨x,hx,hmin⟩ := hcompact.exists_isMinOn hne' hf.continuous.continuousOn
  obtain ⟨R,hR⟩ := hS.bddAbove_image (show ContinuousOn (fun z : ℝ × ℝ => z.1^2) S by fun_prop)
  refine ⟨x,hx,?_⟩
  intro y hy
  change f x ≤ f y
  apply le_of_forall_pos_le_add
  intro η hη
  let ε := η/(max R 0+1)
  have hden : 0 < max R 0+1 := by positivity
  have hε : 0 < ε := div_pos hη hden
  obtain ⟨z,hz,hzi,hzm⟩ := perturbed_minimum_boundary hf hS hne hcurv hε
  have hzf : z ∈ frontier S := by rw [hfro]; exact ⟨hz,hzi⟩
  have hxz := hmin hzf
  change f x ≤ f z at hxz
  have hzy := hzm hy
  change f z-ε*z.1^2 ≤ f y-ε*y.1^2 at hzy
  have hzR : z.1^2 ≤ R := hR (mem_image_of_mem _ hz)
  have hscale : ε*z.1^2 ≤ η := by
    have hh := mul_le_mul_of_nonneg_left (hzR.trans (le_max_left R 0)) hε.le
    have he : ε*(max R 0+1)=η := div_mul_cancel₀ η hden.ne'
    nlinarith
  have hy0 := mul_nonneg hε.le (sq_nonneg y.1)
  linarith

/-- The two-by-two Hessian sign criterion implies the actual directional
curvature hypothesis. The displayed quadratic form is linked explicitly
to the second derivative of the supplied function, not an abstract proxy. -/
theorem exists_boundary_minimum_of_hessian {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {S : Set (ℝ × ℝ)} (hS : IsCompact S) (hne : S.Nonempty)
    (A B C : (ℝ × ℝ) → ℝ)
    (hsecond : ∀ x ∈ interior S, ∀ v : ℝ × ℝ,
      secondAlong f x v=A x*v.1^2+2*B x*v.1*v.2+C x*v.2^2)
    (hC : ∀ x ∈ interior S, 0 < C x)
    (hdet : ∀ x ∈ interior S, A x*C x-(B x)^2 ≤ 0) :
    ∃ x ∈ frontier S, IsMinOn f S x := by
  apply exists_boundary_minimum hf hS hne
  intro x hx
  refine ⟨(1,-B x/C x),by norm_num,?_⟩
  rw [hsecond x hx]
  dsimp
  have he : A x*1^2+2*B x*1*(-B x/C x)+C x*(-B x/C x)^2 =
      (A x*C x-(B x)^2)/C x := by
    field_simp [(hC x hx).ne']
    ring
  rw [he]
  exact div_nonpos_of_nonpos_of_nonneg (hdet x hx) (hC x hx).le

/-- The boundary minimum principle stated entirely in terms of the
function's actual Frechet Hessian. No supplied Hessian identification or
matrix-to-scalar bridge is required for this calculus theorem. -/
theorem boundary_minimum {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {S : Set (ℝ × ℝ)} (hS : IsCompact S) (hne : S.Nonempty)
    (hyy : ∀ x ∈ interior S, 0 < hessianYY f x)
    (hdet : ∀ x ∈ interior S,
      hessianXX f x*hessianYY f x-(hessianXY f x)^2 ≤ 0) :
    ∃ x ∈ frontier S, IsMinOn f S x := by
  exact exists_boundary_minimum_of_hessian hf hS hne
    (hessianXX f) (hessianXY f) (hessianYY f)
    (fun x _ v => secondAlong_quadratic hf x v) hyy hdet

end
end InformationUnification.BoundaryMinimum
