-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapeProjection

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.Escape

variable {m b R L : ℝ} {twist : Bool} {u : ℝ → ℝ}

open Real

/-- Surface area of the curved wall, parametrized by azimuth and height. -/
def wallArea (R L : ℝ) : Measure Space :=
  R.toNNReal • (volume.restrict (rect 0 (2*π) 0 L)).map
    (fun p : ℝ × ℝ => side R p.2 p.1)

def faceArea (R z : ℝ) : Measure Space :=
  (volume.restrict (Metric.ball (0 : Plane) R)).map (capPoint z)

/-- Geometric cylinder, with ordinary area on all three faces. The circles
at their intersections have area zero. -/
def body (R L : ℝ) : Body :=
  ⟨cylinder R L, wallArea R L + faceArea R L + faceArea R 0, normal R L⟩

theorem area_finite (R L : ℝ) : IsFiniteMeasure (body R L).σ := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Plane) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (rect 0 (2*π) 0 L)) :=
    isFiniteMeasure_restrict.mpr (by
      rw [rect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      finiteness)
  unfold body wallArea faceArea
  dsimp only
  infer_instance

private theorem normal_measurable (R L : ℝ) (j : Fin 3) :
    Measurable (fun x => normal R L x j) := by
  have hc : Measurable (fun x : Space => x 2) := by fun_prop
  simp only [normal, ite_apply]
  apply Measurable.ite (measurableSet_eq_fun hc measurable_const) measurable_const
  apply Measurable.ite (measurableSet_eq_fun hc measurable_const) measurable_const
  fin_cases j <;> simp <;> fun_prop

private theorem wall_flux (hR : 0 < R) (L : ℝ) (j : Fin 3)
    {f : Space → ℝ} (hf : Continuous f) :
    Integrable (fun x => f x * normal R L x j) (wallArea R L) ∧
    (∫ x, f x * normal R L x j ∂wallArea R L) =
      R * ∫ p in rect 0 (2*π) 0 L, wallIntegrand R j f p := by
  let μ := volume.restrict (rect 0 (2*π) 0 L)
  let P := fun p : ℝ × ℝ => side R p.2 p.1
  let F := fun x => f x * normal R L x j
  have hm : Measurable P :=
    (continuous_point (x := fun p : ℝ × ℝ => R*cos p.1)
      (y := fun p => R*sin p.1) (by fun_prop) (by fun_prop) continuous_snd).measurable
  have hF : Measurable F := hf.measurable.mul (normal_measurable R L j)
  have he : F ∘ P =ᵐ[μ] wallIntegrand R j f := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (rect 0 (2*π) 0 L) from
      measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    have hz : side R p.2 p.1 2 = p.2 := rfl
    simp only [Function.comp_apply, F, P, normal, hz, ite_eq_right hp.2.1.ne',
      ite_eq_right hp.2.2.ne, wallIntegrand]
    have hx : side R p.2 p.1 0 = R * cos p.1 := rfl
    have hy : side R p.2 p.1 1 = R * sin p.1 := rfl
    rw [hx, hy, mul_div_cancel_left₀ _ hR.ne', mul_div_cancel_left₀ _ hR.ne']
  have hi : Integrable F (μ.map P) :=
    (integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).mpr
      ((rect_integrable (continuous_wall R j hf) _ _ _ _).congr he.symm)
  refine ⟨hi.smul_measure_nnreal, ?_⟩
  change (∫ x, F x ∂(R.toNNReal • μ.map P)) = _
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ hR.le, smul_eq_mul,
    integral_map hm.aemeasurable hF.aestronglyMeasurable]
  exact congrArg (R * ·) (integral_congr_ae he)

private theorem face_integrable (R z : ℝ) {f : Space → ℝ} (hf : Continuous f) :
    IntegrableOn (fun y => f (capPoint z y)) (Metric.ball (0 : Plane) R) := by
  have hc : Continuous (capPoint z) :=
    continuous_point (by fun_prop) (by fun_prop) continuous_const
  exact ((hf.comp hc).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    Metric.ball_subset_closedBall

private theorem face_flux (R L z s : ℝ) (j : Fin 3) {f : Space → ℝ} (hf : Continuous f)
    (hn : ∀ p, normal R L (capPoint z p) = axial s) :
    Integrable (fun x => f x * normal R L x j) (faceArea R z) ∧
    (∫ x, f x * normal R L x j ∂faceArea R z) =
      (∫ p in Metric.ball (0 : Plane) R, f (capPoint z p)) * axial s j := by
  have hc : Continuous (capPoint z) :=
    continuous_point (by fun_prop) (by fun_prop) continuous_const
  have hm : Measurable (fun x => f x * normal R L x j) := hf.measurable.mul (normal_measurable R L j)
  unfold faceArea
  rw [integrable_map_measure hm.aestronglyMeasurable hc.measurable.aemeasurable,
    integral_map hc.measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [Function.comp_def, hn, integral_mul_const]
  exact ⟨(face_integrable R z hf).mul_const _, trivial⟩

theorem slice_vertical (R L : ℝ) {f : Space → ℝ} (hf : Continuous f) :
    sliceFlux R L 2 f = (∫ p in Metric.ball (0:Plane) R, f (capPoint L p)) -
      ∫ p in Metric.ball (0:Plane) R, f (capPoint 0 p) := by
  rw [← integral_sub (face_integrable R L hf) (face_integrable R 0 hf),
    ← integral_indicator measurableSet_ball, sliceFlux]
  apply integral_congr_ae
  filter_upwards with y
  simp [window, lower, upper, line_cap, indicator]

theorem body_surface (hR : 0 < R) (hL : 0 < L) : CylinderSurface R L (body R L) := by
  refine ⟨rfl, area_finite R L, ?_⟩
  intro j f hf
  have htop (p : Plane) : normal R L (capPoint L p) = axial 1 := by
    simp [normal, capPoint, point, hL.ne']
  have hbot (p : Plane) : normal R L (capPoint 0 p) = axial (-1) := by
    simp [normal, capPoint, point]
  obtain ⟨iw, hw⟩ := wall_flux hR L j hf
  obtain ⟨it, ht⟩ := face_flux R L L 1 j hf htop
  obtain ⟨ib, hb⟩ := face_flux R L 0 (-1) j hf hbot
  change (∫ x, f x * normal R L x j ∂(wallArea R L + faceArea R L + faceArea R 0)) = _
  rw [integral_add_measure (integrable_add_measure.mpr ⟨iw,it⟩) ib,
    integral_add_measure iw it, hw, ht, hb]
  by_cases hj : j = 2
  · subst j
    rw [slice_vertical R L hf]
    simp [axial, wallIntegrand, sub_eq_add_neg]
  · rw [side_projection hR L j hj hf]
    fin_cases j <;> first | contradiction | simp [axial]

end Nematic.Escape
