-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapeArea

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology

namespace Nematic.Escape

variable {m b R L : ℝ} {twist : Bool} {u : ℝ → ℝ}

theorem splitAt_volume (i : Fin 3) : MeasurePreserving (splitAt i) := by
  exact ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))).comp
    ((volume_preserving_piFinSuccAbove (fun _ => ℝ) i).comp (PiLp.volume_preserving_ofLp (Fin 3)))

theorem xy_zero (x : Space) : xy x 0 = x 0 := rfl
theorem xy_one (x : Space) : xy x 1 = x 1 := rfl

theorem rho_sq (x : Space) : rho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [rho, PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_succ, xy_zero, xy_one, Real.norm_eq_abs]

theorem rho_nonneg (x : Space) : 0 ≤ rho x := norm_nonneg _

theorem rho_eq (x : Space) : rho x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [← rho_sq, Real.sqrt_sq (rho_nonneg _)]

theorem rho_continuous : Continuous rho := by
  rw [funext rho_eq]
  fun_prop

def cylinder (R L : ℝ) : Set Space :=
  {x | x 2 ∈ Ioo 0 L ∧ rho x < R}

theorem cylinder_open (R L : ℝ) : IsOpen (cylinder R L) :=
  (isOpen_Ioo.preimage (show Continuous (fun x : Space => x 2) by fun_prop)).inter
    (isOpen_lt rho_continuous continuous_const)

theorem cylinder_eq (R L : ℝ) :
    cylinder R L = splitAt 2 ⁻¹' (Ioo 0 L ×ˢ Metric.ball (0 : Plane) R) := by
  ext x
  change _ ↔ x 2 ∈ Ioo 0 L ∧ xy x ∈ Metric.ball (0 : Plane) R
  simp [cylinder, rho]

theorem cylinder_integral (R : ℝ) (hL : 0 < L) (f : ℝ → ℝ)
    (hi : IntegrableOn (fun p : Plane => f ‖p‖) (Metric.ball 0 R)) :
    IntegrableOn (fun x => f (rho x)) (cylinder R L) ∧
      (∫ x in cylinder R L, f (rho x)) = L * ∫ p : Plane in Metric.ball 0 R, f ‖p‖ := by
  let g := fun y : ℝ × Plane => f ‖y.2‖
  have h := splitAt_volume 2
  have he := (splitAt 2).measurableEmbedding
  rw [cylinder_eq]
  constructor
  · apply (h.integrableOn_comp_preimage he (f := g)).mpr
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hi).comp_snd _)
  · change (∫ x in _, g (splitAt 2 x)) = _
    rw [h.setIntegral_preimage_emb he, Measure.volume_eq_prod, ← Measure.prod_restrict]
    unfold g
    rw [integral_fun_snd (fun p : Plane => f ‖p‖)]
    simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le]

theorem direction_sq {x : Space} (hr : 0 < rho x) : cx x ^ 2 + cy x ^ 2 = 1 := by
  rw [cx, cy, div_pow, div_pow, ← add_div, ← rho_sq, div_self (by positivity)]

theorem field_trace (twist : Bool) (u : ℝ → ℝ) (R : ℝ) :
    (field twist u R).tr = (field twist u R).n := rfl

def direction (twist : Bool) (x : Space) : Coord :=
  if twist then ![-cy x, cx x, 0] else ![cx x, cy x, 0]

theorem field_axis (twist : Bool) (u : ℝ → ℝ) (R : ℝ) {x : Space} (hr : rho x = 0) :
    (field twist u R).n x = axial 1 := by
  ext i
  fin_cases i <;> simp [Director.n, field, cylFrame, liftFrame, Frame.axis, hr, axial]

theorem field_off (twist : Bool) (u : ℝ → ℝ) (R : ℝ) {x : Space} (hr : 0 < rho x) :
    (field twist u R).n x =
      ![Real.sin (tilt u R x) * direction twist x 0,
        Real.sin (tilt u R x) * direction twist x 1, Real.cos (tilt u R x)] := by
  ext i
  cases twist <;> fin_cases i <;>
    simp [Director.n, field, cylFrame, liftFrame, Frame.axis, hr, frame,
      rotation, turn, direction] <;> ring

theorem Half.strong_wall (h : Half m b twist u) (hR : 0 < R) {x : Space} (hr : rho x = R) :
    (field twist u R).tr x = direction twist x := by
  rw [field_trace, field_off twist u R (hr.symm ▸ hR : 0 < rho x)]
  ext i
  cases twist <;> fin_cases i <;>
    simp [tilt, hr, logRadius_wall hR, h.angles.2.1, direction]

theorem Half.lab (h : Half m b twist u) (hR : 0 < R) {x : Space} (hr : rho x ∈ Ioc 0 R) :
    (field twist u R).G x =
      turn x * gradient twist (rho x) (Real.sin (tilt u R x)) (Real.cos (tilt u R x))
        (deriv (angle u) (logRadius R (rho x))) * (turn x).transpose := by
  have hs := logRadius_nonpos hR hr
  have hx := h.range hs
  let s := logRadius R (rho x)
  have he : deriv (angle u) s = angleSpeed (u s) (deriv u s) :=
    (angle_deriv hx (h.ode s hs).differentiableAt.hasDerivAt).deriv
  have hv : Real.sin (tilt u R x) = Real.sqrt (1-u s^2) := Real.sin_arccos _
  have hc : Real.cos (tilt u R x) = u s := Real.cos_arccos hx.1.le hx.2.le
  let e := frame twist (Real.sin (tilt u R x)) (Real.cos (tilt u R x))
    (Real.sin_sq_add_cos_sq _)
  have ho : ((field twist u R).frame x).O = turn x * e.O := by
    change (liftFrame x e).O = _
    simp [liftFrame, hr.1]
  rw [Director.G, Frame.lab, ho, Matrix.transpose_mul]
  have hj : (field twist u R).jet x = axisJet twist (rho x) (Real.sin (tilt u R x))
      (Real.cos (tilt u R x)) (deriv (angle u) s) := by
    rw [hv, hc, he]
    rfl
  rw [hj, ← lab_axisJet _ _ _ _ _ (Real.sin_sq_add_cos_sq _)]
  simp only [Frame.lab, e, s, Matrix.mul_assoc]

theorem field_axial_invariance (twist : Bool) (u : ℝ → ℝ) (R : ℝ) {x y : Space}
    (hx : x 0 = y 0) (hy : x 1 = y 1) :
    (field twist u R).n x = (field twist u R).n y ∧
    (field twist u R).jet x = (field twist u R).jet y := by
  have hr : rho x = rho y := by rw [rho_eq, rho_eq y, hx, hy]
  refine ⟨?_, congrArg (radialJet twist u R) hr⟩
  rcases (rho_nonneg x).eq_or_lt with hz | hp
  · rw [field_axis twist u R hz.symm, field_axis twist u R (hr.symm.trans hz.symm)]
  rw [field_off twist u R hp, field_off twist u R (hp.trans_eq hr)]
  simp [tilt, direction, cx, cy, hx, hy, hr]

/-- Exact three-dimensional energy on D_R × (0,L). The bulk integral is
independent of how the boundary measure and normal are specified. -/
theorem cylinder_attains (K₁ K₂ b q R L : ℝ) (twist : Bool)
    (h₁ : 0 < K₁) (h₂ : 0 < K₂) (hb : 0 < b) (hR : 0 < R) (hL : 0 < L)
    (hchoice : (if twist then K₂ else K₁) = min K₁ K₂) :
    ∃ u, Half (min K₁ K₂) b twist u ∧
      (∀ x, rho x = R → (field twist u R).tr x = direction twist x) ∧
      (∀ x, rho x = 0 → (field twist u R).n x = axial 1) ∧
      ∀ D : Body, D.region = cylinder R L →
        Integrable (fun x => ((field twist u R).jet x).grad) D.μ ∧
        Integrable (fun x => ((field twist u R).jet x).energy K₁ K₂ b q) D.μ ∧
        (field twist u R).elastic D K₁ K₂ b q =
          L * (2 * π * keff (min K₁ K₂) b + π * (min K₁ K₂ - q)) := by
  obtain ⟨u, h, _, hg, hi, he⟩ := disk_attains K₁ K₂ b q R twist h₁ h₂ hb hR hchoice
  refine ⟨u, h, fun _ => h.strong_wall hR, fun _ => field_axis twist u R, ?_⟩
  intro D hD
  have hgr := cylinder_integral R hL (fun r => (radialJet twist u R r).grad) hg
  have hen := cylinder_integral R hL (fun r => (radialJet twist u R r).energy K₁ K₂ b q) hi
  unfold Director.elastic Body.μ
  rw [hD]
  exact ⟨hgr.1, hen.1, hen.2.trans (congrArg (L * ·) he)⟩

end Nematic.Escape
