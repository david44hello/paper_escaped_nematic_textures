-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.PhysicalScale

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Real
open scoped Topology Matrix ContDiff
namespace Nematic.RadialWitness

open Global PhysicalScale

/-!
## A smooth helical perturbation of the axial state

The auxiliary frame can be discontinuous at a pole. We compute both the
director and the gradient in laboratory coordinates, where the formulae
are smooth, including at the boundary of the support of the angle.
-/

/-- A compact polar angle with azimuth varying linearly along the field. -/
def profile (θ : Space → ℝ) (w : ℝ) (x : Space) : Coord :=
  ![sin (θ x) * cos (w * x 2), sin (θ x) * sin (w * x 2), cos (θ x)]

def slope (θ : Space → ℝ) (x : Space) (j : Fin 3) := fderiv ℝ θ x (axisVector j)

/-- The columns are the polar and azimuthal derivatives of the spherical
parametrization, weighted by the derivatives of the two angles. -/
def jac (θ : Space → ℝ) (w : ℝ) (x : Space) : Mat := Matrix.of fun i j =>
  let a := θ x
  let b := w * x 2
  let u := slope θ x j
  let v := w * axisVector j 2
  ![cos a * cos b * u - sin a * sin b * v,
    cos a * sin b * u + sin a * cos b * v, -sin a * u] i

theorem sphere (θ : Space → ℝ) (w : ℝ) (x : Space) :
    profile θ w x 0 ^ 2 + profile θ w x 1 ^ 2 + profile θ w x 2 ^ 2 = 1 := by
  simp [profile]
  linear_combination sin (θ x) ^ 2 * sin_sq_add_cos_sq (w * x 2) + sin_sq_add_cos_sq (θ x)

def basisAt (θ : Space → ℝ) (w : ℝ) (x : Space) : Frame :=
  ⟨rotation (profile θ w x), rotation_ortho _ (sphere θ w x), rotation_det _ (sphere θ w x)⟩

private theorem basis_axis (θ : Space → ℝ) (w : ℝ) (x : Space) (i : Fin 3) :
    (basisAt θ w x).O i 2 = profile θ w x i := by
  fin_cases i <;> rfl

def localJac (θ : Space → ℝ) (w : ℝ) (x : Space) :=
  (basisAt θ w x).Oᵀ * jac θ w x * (basisAt θ w x).O

private theorem tangent (θ : Space → ℝ) (w : ℝ) (x : Space) (j : Fin 3) :
    localJac θ w x 2 j = 0 := by
  have hz (l : Fin 3) : ((basisAt θ w x).Oᵀ * jac θ w x) 2 l = 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, basis_axis]
    simp [Fin.sum_univ_three, profile, jac]
    linear_combination sin (θ x) * cos (θ x) * slope θ x l * sin_sq_add_cos_sq (w * x 2)
  rw [localJac, Matrix.mul_apply]
  simp [hz]

/-- The director in the same frame and jet representation as Theorem 3(b). -/
def field (θ : Space → ℝ) (w : ℝ) : Director where
  frame := basisAt θ w
  jet x := let B := localJac θ w x
           ⟨B 0 0, B 0 1, B 1 0, B 1 1, -B 0 2, -B 1 2⟩
  tr := fun _ => axial 1

theorem field_n (θ : Space → ℝ) (w : ℝ) : (field θ w).n = profile θ w :=
  funext fun x => funext (basis_axis θ w x)

theorem field_G (θ : Space → ℝ) (w : ℝ) : (field θ w).G = jac θ w := by
  funext x
  have hj : ((field θ w).jet x).matrix = localJac θ w x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [field, Jet.matrix, tangent]
  have h := mul_eq_one_comm.mp (basisAt θ w x).ortho
  rw [Director.G, Frame.lab, hj, localJac]
  change (basisAt θ w x).O * _ * (basisAt θ w x).Oᵀ = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, one_mul, Matrix.mul_assoc, h, mul_one]

theorem axial_outside (θ : Space → ℝ) (w : ℝ) (x : Space) (hx : x ∉ tsupport θ) :
    (field θ w).n x = axial 1 := by
  simp [field_n, profile, image_eq_zero_of_notMem_tsupport hx, axial]

variable {θ : Space → ℝ}

/-- Frequency and position vary jointly and smoothly in the physical field. -/
theorem smooth_family (hs : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (fun p : ℝ × Space => (field θ p.1).n p.2) := by
  have ht : ContDiff ℝ ∞ (fun p : ℝ × Space => θ p.2) := hs.comp contDiff_snd
  have hz : ContDiff ℝ ∞ (fun p : ℝ × Space => p.1 * p.2 2) :=
    contDiff_fst.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd)
  apply contDiff_pi.mpr
  intro i
  simp only [field_n]
  fin_cases i
  · exact ht.sin.mul hz.cos
  · exact ht.sin.mul hz.sin
  · exact ht.cos

theorem smooth (hs : ContDiff ℝ ∞ θ) (w : ℝ) : ContDiff ℝ ∞ (field θ w).n := by
  have h : ContDiff ℝ ∞ (fun x : Space => (w, x)) := contDiff_const.prodMk contDiff_id
  simpa only [Function.comp_def] using (smooth_family hs).comp h

theorem phase_deriv (w : ℝ) (x : Space) :
    HasFDerivAt (fun y : Space => w * y 2) (w • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul w

theorem classical_gradient (hs : ContDiff ℝ ∞ θ) (w : ℝ) (x : Space) (i j : Fin 3) :
    (field θ w).G x i j = fderiv ℝ (fun y => (field θ w).n y i) x (axisVector j) := by
  rw [field_G, field_n]
  have ht := (hs.differentiable (by simp) x).hasFDerivAt
  have hz := phase_deriv w x
  fin_cases i
  · change _ = fderiv ℝ (fun y : Space => sin (θ y) * cos (w * y 2)) x _
    rw [(ht.sin.fun_mul hz.cos).fderiv]
    simp [jac, slope, EuclideanSpace.proj]
    ring
  · change _ = fderiv ℝ (fun y : Space => sin (θ y) * sin (w * y 2)) x _
    rw [(ht.sin.fun_mul hz.sin).fderiv]
    simp [jac, slope, EuclideanSpace.proj]
    ring
  · change _ = fderiv ℝ (fun y => cos (θ y)) x _
    rw [ht.cos.fderiv]
    simp [jac, slope]

theorem genuine (hs : ContDiff ℝ ∞ θ) (w : ℝ) : Genuine (field θ w) :=
  Eventually.of_forall (classical_gradient hs w)

private theorem column_norm (θ : Space → ℝ) (w : ℝ) (x : Space) (j : Fin 3) :
    (∑ i, jac θ w x i j ^ 2) =
      slope θ x j ^ 2 + sin (θ x) ^ 2 * (w * axisVector j 2) ^ 2 := by
  simp [jac, Fin.sum_univ_three]
  linear_combination
    (cos (θ x) ^ 2 * slope θ x j ^ 2 + sin (θ x) ^ 2 * (w * axisVector j 2) ^ 2) *
      sin_sq_add_cos_sq (w * x 2) + slope θ x j ^ 2 * sin_sq_add_cos_sq (θ x)

private theorem slope_norm (θ : Space → ℝ) (x : Space) :
    (∑ j, slope θ x j ^ 2) = ‖fderiv ℝ θ x‖ ^ 2 := by
  obtain ⟨u, hu⟩ := (InnerProductSpace.toDual ℝ Space).surjective (fderiv ℝ θ x)
  simp [slope, axisVector, ← hu, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_right, EuclideanSpace.real_norm_sq_eq]

/-- The azimuthal contribution to the Dirichlet density is purely axial. -/
theorem frob_eq (θ : Space → ℝ) (w : ℝ) (x : Space) :
    frob ((field θ w).G x) = ‖fderiv ℝ θ x‖ ^ 2 + w ^ 2 * sin (θ x) ^ 2 := by
  rw [field_G, frob, Finset.sum_comm]
  simp only [column_norm, Finset.sum_add_distrib, slope_norm]
  simp [axisVector, mul_comm]

/-- The signed twist, before integration by parts in the two lateral variables. -/
theorem twist_density (θ : Space → ℝ) (w : ℝ) (x : Space) :
    twist (field θ w) x =
      slope θ x 0 * sin (w * x 2) - slope θ x 1 * cos (w * x 2) - w * sin (θ x) ^ 2 := by
  rw [twist, field_n, field_G]
  simp [dotProduct, Fin.sum_univ_three, profile, curl, jac, axisVector]
  linear_combination
    (slope θ x 0 * sin (w * x 2) - slope θ x 1 * cos (w * x 2)) *
      sin_sq_add_cos_sq (θ x) - w * sin (θ x) ^ 2 * sin_sq_add_cos_sq (w * x 2)

theorem grad_integrable (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) :
    Integrable (fun x => ‖fderiv ℝ θ x‖ ^ 2) := by
  have hd : Continuous (fun x => ‖fderiv ℝ θ x‖ ^ 2) :=
    (hs.continuous_fderiv (by simp)).norm.pow 2
  apply hd.integrable_of_hasCompactSupport
  exact (hc.fderiv ℝ).comp_left (g := fun f : Space →L[ℝ] ℝ => ‖f‖ ^ 2) (by simp)

theorem sin_integrable (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) :
    Integrable (fun x => sin (θ x) ^ 2) := by
  have hd : Continuous (fun x => sin (θ x) ^ 2) := hs.sin.continuous.pow 2
  apply hd.integrable_of_hasCompactSupport
  exact hc.comp_left (g := fun t => sin t ^ 2) (by simp)

theorem frob_integrable (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (w : ℝ) :
    Integrable (fun x => frob ((field θ w).G x)) := by
  simp only [frob_eq]
  exact (grad_integrable hs hc).add ((sin_integrable hs hc).const_mul _)

/-- Each member of the frequency family belongs to the whole-space physical class. -/
theorem homogeneous (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (w : ℝ) :
    Homogeneous (field θ w) := by
  apply homogeneous_of_sobolev (v := axial 1)
  refine sobolev_of_smooth finite_empty (smooth hs w).contDiffOn (genuine hs w)
    ?_ hc.isCompact (axial_outside θ w)
  simpa only [Director.G, Frame.lab_grad] using frob_integrable hs hc w

theorem decay (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (w t q χ H : ℝ) :
    Decay (field θ w) t q χ H :=
  decay_of_compact (homogeneous hs hc w) hc.isCompact
    (Eventually.of_forall (axial_outside θ w)) t q χ H

end Nematic.RadialWitness
