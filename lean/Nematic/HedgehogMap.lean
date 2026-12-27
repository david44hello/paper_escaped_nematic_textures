-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SharpnessBody
public import Nematic.ColloidWitness
public import Nematic.GlobalFrame
public import Nematic.HedgehogWeak

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace

namespace Nematic.Hedgehog

open Sharpness Colloid

variable {D : Body} {R : ℝ}

/-! The two nonzero entries of the radial jet are both 1/r. Rotating
this jet into the laboratory frame gives the orthogonal projection
onto the tangent plane divided by the radius. -/

private theorem unit_sq {x : Space} (hx : x ≠ 0) :
    hedgehog x 0 ^ 2 + hedgehog x 1 ^ 2 + hedgehog x 2 ^ 2 = 1 := by
  have h := congrArg (fun r : ℝ => r ^ 2) (hedgehog_unit hx)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow] at h
  exact h

private def radialFrame (x : Space) : Frame :=
  if hx : x = 0 then ⟨1, by simp, by simp⟩
  else ⟨Global.rotation (hedgehog x), Global.rotation_ortho _ (unit_sq hx),
    Global.rotation_det _ (unit_sq hx)⟩

private def radialMap : Director where
  frame := radialFrame
  jet x := ⟨‖x‖⁻¹, 0, 0, ‖x‖⁻¹, 0, 0⟩
  tr := hedgehog

private theorem radial_axis {x : Space} (hx : x ≠ 0) : radialMap.n x = hedgehog x := by
  change (radialFrame x).axis = _
  rw [radialFrame, dite_eq_right hx]
  funext i
  fin_cases i <;> rfl

private theorem lab_projection (e : Frame) (t : ℝ) (i j : Fin 3) :
    e.lab ⟨t, 0, 0, t, 0, 0⟩ i j =
      t * ((if i = j then 1 else 0) - e.axis i * e.axis j) := by
  have h := congrArg (fun M : Mat => M i j) (mul_eq_one_comm.mp e.ortho)
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply] at h
  rw [← h]
  simp [Frame.lab, Jet.matrix, Matrix.mul_apply, Fin.sum_univ_three, Frame.axis]
  ring

private theorem radial_derivative {x : Space} (hx : x ≠ 0) (i j : Fin 3) :
    derivativeMatrix hedgehog x i j =
      ‖x‖⁻¹ * ((if i = j then 1 else 0) - hedgehog x i * hedgehog x j) := by
  have hn := norm_ne_zero_iff.mpr hx
  have hs := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hs
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt x hs
  simp only [Function.comp_def] at hi
  rw [hedgehog, scaled_derivative hi.differentiableAt, hi.fderiv]
  change ‖x‖⁻¹ * _ + x i * (-(‖x‖ ^ 2)⁻¹ * (1 / (2 * ‖x‖) *
    (2 • ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ))) = _
  have he : ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = x j := by
    simp [EuclideanSpace.inner_single_right]
  rw [he, two_smul]
  unfold scaledPosition
  ring

private theorem radial_lab {x : Space} (hx : x ≠ 0) :
    radialMap.G x = derivativeMatrix hedgehog x := by
  ext i j
  rw [radial_derivative hx, ← radial_axis hx]
  exact lab_projection (radialFrame x) ‖x‖⁻¹ i j

/-- In dimension three the polar Jacobian cancels the square of the singularity. -/
private theorem inv_radius_mem (hB : D.region = Metric.ball (0 : Space) R) :
    MemLp (fun x : Space => ‖x‖⁻¹) 2 D.μ := by
  have hm : Measurable (fun x : Space => ‖x‖⁻¹) := by fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  rw [Body.μ, hB]
  apply (integrableOn_fun_norm_addHaar volume (f := fun r : ℝ => (r⁻¹)^2)).mpr
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 R) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  refine hi.congr_fun ?_ measurableSet_Ioo
  intro r hr
  have hp : 0 < r := hr.1
  simp [Space, smul_eq_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hp.ne')]

private theorem ae_off_origin (D : Body) : ∀ᵐ x ∂D.μ, x ≠ 0 :=
  ae_restrict_of_ae (volume.ae_ne (0 : Space))

private theorem derivative_mem (hi : MemLp (fun x : Space => ‖x‖⁻¹) 2 D.μ) (i j : Fin 3) :
    MemLp (fun x => derivativeMatrix hedgehog x i j) 2 D.μ := by
  have mul_axis (k : Fin 3) {f : Space → ℝ} (hf : MemLp f 2 D.μ) :
      MemLp (fun x => f x * hedgehog x k) 2 D.μ := by
    have hm : Measurable (fun x => hedgehog x k) := by
      unfold hedgehog scaledPosition
      fun_prop
    apply hf.of_le (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    filter_upwards [ae_off_origin D] with x hx
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (hedgehog x k)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Pullback.component_le (unit_sq hx) k)
  refine ((hi.mul_const (if i = j then 1 else 0)).sub (mul_axis j (mul_axis i hi))).ae_eq ?_
  filter_upwards [ae_off_origin D] with x hx
  rw [Pi.sub_apply, radial_derivative hx, mul_sub, mul_assoc]

/-- The radial director on a ball. Its value at the centre is the third
coordinate vector, a change on a volume-null set. -/
theorem radial_exists (hD : Genuine D) (hr : 0 < R) (hB : D.region = Metric.ball (0 : Space) R) :
    ∃ d : Director, d.H1 D ∧ FiniteJet D.μ d.jet ∧ (∀ᵐ x ∂D.σ, d.tr x = hedgehog x) ∧
      (∀ x : Space, x ≠ 0 → d.n x = hedgehog x) ∧
      (∀ x : Space, x ≠ 0 → d.jet x = (⟨‖x‖⁻¹, 0, 0, ‖x‖⁻¹, 0, 0⟩ : Jet)) := by
  have hi := inv_radius_mem hB
  refine ⟨radialMap, ⟨fun i => ?_, ?_⟩,
    ⟨hi, MemLp.zero', MemLp.zero', hi, MemLp.zero', MemLp.zero'⟩,
    Eventually.of_forall (fun _ => rfl), fun _ hx => radial_axis hx, fun _ _ => rfl⟩
  · obtain ⟨hv, ht, hg, hw⟩ := radial_h1 hD hr hB i (derivative_mem hi i)
    refine ⟨hv.ae_eq ?_, ht, fun j => (hg j).ae_eq ?_, fun φ hφ hs j => ?_⟩
    · filter_upwards [ae_off_origin D] with x hx
      exact congrFun (radial_axis hx).symm i
    · filter_upwards [ae_off_origin D] with x hx
      exact congrArg (fun M : Mat => M i j) (radial_lab hx).symm
    · refine Eq.trans (integral_congr_ae ?_) (hw φ hφ hs j)
      filter_upwards [ae_off_origin D] with x hx
      simp only [Director.component, radial_axis hx, radial_lab hx]
  · rw [hD.area]
    filter_upwards [area_ae_frontier D.region] with x hx
    rw [hD.isOpen.frontier_eq] at hx
    exact unit_sq (fun he => hx.2 (by rw [he, hB]; exact Metric.mem_ball_self hr))

end Nematic.Hedgehog
