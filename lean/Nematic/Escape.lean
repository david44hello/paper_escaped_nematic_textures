-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapeSurface
public import Nematic.EscapeArc

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic.Escape

variable {m b R L : ℝ} {twist : Bool} {u : ℝ → ℝ}

/-- The project uses the cone construction of arclength. This is the exact
conversion between its wall measure and the angle-height chart. -/
theorem wall_measure_eq (R L : ℝ) :
    (volume.restrict (rect 0 (2*π) 0 L)).map (fun p : ℝ × ℝ => side R p.2 p.1) =
      ((Cylinder.dz L).prod RelativeDegree.arc).map
        (fun p => RelativeDegree.wallPoint R p.1 p.2) := by
  let μ := volume.restrict (Ioo (0:ℝ) (2*π))
  let ν := Cylinder.dz L
  let P := fun p : ℝ × ℝ => side R p.2 p.1
  let Q := fun p : ℝ × RelativeDegree.Circle => RelativeDegree.wallPoint R p.1 p.2
  let : IsFiniteMeasure μ := by unfold μ; infer_instance
  let : IsFiniteMeasure ν := by unfold ν Cylinder.dz; infer_instance
  have hp : Measurable P :=
    (continuous_point (x := fun p : ℝ × ℝ => R * Real.cos p.1)
      (y := fun p => R * Real.sin p.1) (by fun_prop) (by fun_prop) continuous_snd).measurable
  have hq : Measurable Q := by
    apply Cylinder.embed_measurable.comp
    unfold RelativeDegree.rim
    exact measurable_fst.prodMk (by fun_prop)
  rw [rect, Measure.volume_eq_prod, ← Measure.prod_restrict]
  change (μ.prod ν).map P = (ν.prod RelativeDegree.arc).map Q
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hi := (f.integrable ((μ.prod ν).map P)).comp_measurable hp
  have hj := (f.integrable ((ν.prod RelativeDegree.arc).map Q)).comp_measurable hq
  rw [integral_map hp.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hq.aemeasurable f.continuous.aestronglyMeasurable,
    integral_prod_symm (fun p => f (P p)) hi, integral_prod (fun p => f (Q p)) hj]
  apply integral_congr_ae
  filter_upwards with z
  let g := fun p : Plane => f (point (R * p 0) (R * p 1) z)
  have hg : Continuous g :=
    f.continuous.comp (continuous_point (by fun_prop) (by fun_prop) continuous_const)
  exact (arc_integral hg).symm

theorem relative_body_eq (R L : ℝ) : RelativeDegree.body R L = body R L := by
  have hreg : (RelativeDegree.body R L).region = cylinder R L := by
    ext x
    have he : xy x = (!₂[x 0,x 1] : Plane) := by
      ext i
      fin_cases i <;> rfl
    simp [RelativeDegree.body, Cylinder.disk, cylinder, rho, he]
  have hs : (RelativeDegree.body R L).σ = (body R L).σ := by
    unfold body wallArea faceArea
    dsimp only [RelativeDegree.body, Cylinder.area, Cylinder.disk]
    rw [wall_measure_eq, add_right_comm]
    rfl
  exact congrArg₂ (fun s σ => Body.mk s σ (normal R L)) hreg hs

theorem relative_surface (hR : 0 < R) (hL : 0 < L) :
    CylinderSurface R L (RelativeDegree.body R L) := by
  rw [relative_body_eq]
  exact body_surface hR hL

theorem Half.relative_wall (h : Half m b twist u) (hR : 0 < R) (L : ℝ) :
    RelativeDegree.WallTrace R L 0 (if twist then 0 else 1) (if twist then 1 else 0)
      (field twist u R) := by
  refine Eventually.of_forall fun z => Eventually.of_forall fun p => ?_
  let x := RelativeDegree.wallPoint R z p
  have he : xy x = RelativeDegree.rim R p := by
    ext i
    fin_cases i <;> rfl
  have hr : rho x = R := by rw [rho, he, RelativeDegree.rim_norm hR]
  have hx : x 0 = R * p.val 0 := rfl
  have hy : x 1 = R * p.val 1 := rfl
  change (field twist u R).tr x = _
  rw [h.strong_wall hR hr]
  cases twist <;>
    simp [direction, cx, cy, hr, hx, hy, RelativeDegree.latitude, hR.ne']

theorem field_periodic (twist : Bool) (u : ℝ → ℝ) (R L : ℝ) :
    ∀ᵐ y ∂Cylinder.area R,
      (field twist u R).tr (Cylinder.embed (0,y)) =
        (field twist u R).tr (Cylinder.embed (L,y)) :=
  Eventually.of_forall fun p => (field_axial_invariance twist u R
    (x := Cylinder.embed (0,p)) (y := Cylinder.embed (L,p)) rfl rfl).1

theorem field_G_invariance (twist : Bool) (u : ℝ → ℝ) (R : ℝ) {x y : Space}
    (hx : x 0 = y 0) (hy : x 1 = y 1) :
    (field twist u R).G x = (field twist u R).G y := by
  have hr : rho x = rho y := by rw [rho_eq, rho_eq y, hx, hy]
  have ht : turn x = turn y := by simp [turn, cx, cy, hx, hy, hr]
  have ho : ((field twist u R).frame x).O = ((field twist u R).frame y).O := by
    by_cases hp : 0 < rho y <;> simp [field, cylFrame, liftFrame, tilt, hr, hp, ht]
  rw [Director.G, Director.G, (field_axial_invariance twist u R hx hy).2,
    Frame.lab, Frame.lab, ho]

theorem Half.ae_zero_z (h : Half m b twist u) (hR : 0 < R) (L : ℝ) :
    ∀ᵐ x ∂Cylinder.cyl R L, ∀ i, (field twist u R).G x i 2 = 0 := by
  rw [← RelativeDegree.body_volume, Body.μ]
  have he : (RelativeDegree.body R L).region = cylinder R L := by
    rw [relative_body_eq]
    rfl
  rw [he]
  filter_upwards [ae_restrict_mem (cylinder_open R L).measurableSet] with x hx
  exact h.zero_z hR hx.2.le

/-- Attainment of the strong capillary energy by the actual director.
Use false with (min_eq_left h).symm for radial and true with
(min_eq_right h).symm for circular anchoring. -/
theorem physical_attains (K₁ K₂ b q R L : ℝ) (twist : Bool)
    (h₁ : 0 < K₁) (h₂ : 0 < K₂) (hb : 0 < b) (hR : 0 < R) (hL : 0 < L)
    (hchoice : (if twist then K₂ else K₁) = min K₁ K₂) :
    ∃ u, Physical K₁ K₂ b q R L twist u := by
  obtain ⟨u, hu, _, ha, h⟩ :=
    cylinder_attains K₁ K₂ b q R L twist h₁ h₂ hb hR hL hchoice
  have hs := relative_surface hR hL
  obtain ⟨hg, hi, he⟩ := h _ hs.region
  exact ⟨u, hu, hu.continuous_field hR, hu.H1 hR hL hs hg, hu.relative_wall hR L, ha,
    field_periodic twist u R L, hg, hi, he⟩

theorem Physical.grad_cyl {K₁ K₂ q : ℝ} (h : Physical K₁ K₂ b q R L twist u) :
    Integrable (fun x => ((field twist u R).jet x).grad) (Cylinder.cyl R L) := by
  rw [← RelativeDegree.body_volume]
  exact h.grad

/-- The third Cartesian column vanishes everywhere, including on the axis.
This purely algebraic identity also covers the extension past the wall. -/
theorem field_zero_z (twist : Bool) (u : ℝ → ℝ) (R : ℝ) (x : Space) (i : Fin 3) :
    (field twist u R).G x i 2 = 0 := by
  have hz (hj : (field twist u R).jet x = ⟨0,0,0,0,0,0⟩) :
      (field twist u R).G x i 2 = 0 := by
    rw [Director.G, Frame.lab, hj]
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Jet.matrix]
  rcases (rho_nonneg x).eq_or_lt with hr | hr
  · apply hz
    change radialJet twist u R (rho x) = _
    cases twist <;> simp [radialJet, jet, axisJet, ← hr]
  let s := logRadius R (rho x)
  by_cases hx : 0 < 1 - u s^2
  · have hl : -1 ≤ u s := by nlinarith
    have hu : u s ≤ 1 := by nlinarith
    let d := angleSpeed (u s) (deriv u s)
    let e := frame twist (Real.sin (tilt u R x)) (Real.cos (tilt u R x))
      (Real.sin_sq_add_cos_sq _)
    have ho : ((field twist u R).frame x).O = turn x * e.O := by
      change (liftFrame x e).O = _
      simp [liftFrame, hr]
    have hj : (field twist u R).jet x = axisJet twist (rho x) (Real.sin (tilt u R x))
        (Real.cos (tilt u R x)) d := by
      have hv : Real.sin (tilt u R x) = Real.sqrt (1-u s^2) := Real.sin_arccos _
      have hc : Real.cos (tilt u R x) = u s := Real.cos_arccos hl hu
      rw [hv, hc]
      rfl
    have he : (field twist u R).G x = turn x *
        gradient twist (rho x) (Real.sin (tilt u R x)) (Real.cos (tilt u R x)) d *
        (turn x).transpose := by
      rw [Director.G, Frame.lab, ho, Matrix.transpose_mul, hj,
        ← lab_axisJet _ _ _ _ _ (Real.sin_sq_add_cos_sq _)]
      simp only [Frame.lab, e, Matrix.mul_assoc]
    rw [he]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
    cases twist <;> fin_cases i <;> simp [turn, gradient]
  · apply hz
    have hzero := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hx)
    change jet twist (rho x) (u s) (deriv u s) = _
    cases twist <;> simp [jet, hzero, axisJet]

theorem physical_radial (K₁ K₂ b q R L : ℝ) (h₁ : 0 < K₁) (h₂ : 0 < K₂)
    (hb : 0 < b) (hR : 0 < R) (hL : 0 < L) (h : K₁ ≤ K₂) :
    ∃ u, Physical K₁ K₂ b q R L false u :=
  physical_attains K₁ K₂ b q R L false h₁ h₂ hb hR hL (min_eq_left h).symm

theorem physical_circular (K₁ K₂ b q R L : ℝ) (h₁ : 0 < K₁) (h₂ : 0 < K₂)
    (hb : 0 < b) (hR : 0 < R) (hL : 0 < L) (h : K₂ ≤ K₁) :
    ∃ u, Physical K₁ K₂ b q R L true u :=
  physical_attains K₁ K₂ b q R L true h₁ h₂ hb hR hL (min_eq_right h).symm

end Nematic.Escape
