-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.AxialCore
public import Nematic.EscapeCylinder

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology Matrix

namespace Nematic.Axial

open Cylinder RelativeDegree Escape

variable {m b R L : ℝ} {twist : Bool} {u : ℝ → ℝ}

theorem rho_embed (z : ℝ) (y : Cylinder.Plane) : rho (embed (z,y)) = ‖y‖ := by
  have he : xy (embed (z,y)) = y := by
    ext i
    fin_cases i <;> rfl
  rw [rho, he]

theorem field_periodic (twist : Bool) (u : ℝ → ℝ) (R L : ℝ) :
    Periodic R L (field twist u R) := by
  filter_upwards with y
  rw [field_trace]
  exact (field_axial_invariance twist u R (x := embed (0,y)) (y := embed (L,y)) rfl rfl).1

/-- The wall value is pointwise on the entire rim and independent of height. -/
theorem field_wall_point (h : Half m b twist u) (hR : 0 < R) (z : ℝ)
    (p : RelativeDegree.Circle) :
    (field twist u R).tr (wallPoint R z p) =
      latitude 0 (if twist then 0 else 1) (if twist then 1 else 0) p := by
  have hr : rho (wallPoint R z p) = R := (rho_embed z _).trans (rim_norm hR p)
  have hx : cx (wallPoint R z p) = p.val 0 := by
    rw [cx, hr]
    change R * p.val 0 / R = _
    field_simp
  have hy : cy (wallPoint R z p) = p.val 1 := by
    rw [cy, hr]
    change R * p.val 1 / R = _
    field_simp
  rw [h.strong_wall hR hr]
  cases twist <;> simp [direction, hx, hy, latitude]

theorem field_wall (h : Half m b twist u) (hR : 0 < R) (L : ℝ) :
    WallTrace R L 0 (if twist then 0 else 1) (if twist then 1 else 0) (field twist u R) :=
  ae_of_all _ fun z => ae_of_all _ (field_wall_point h hR z)

theorem field_wall_radial (h : Half m b false u) (hR : 0 < R) (L : ℝ) :
    WallTrace R L 0 1 0 (field false u R) :=
  field_wall h hR L

theorem field_wall_circular (h : Half m b true u) (hR : 0 < R) (L : ℝ) :
    WallTrace R L 0 0 1 (field true u R) :=
  field_wall h hR L

/-- The physical jet is measurable for every continuous profile. Its entries
include the derivative of the profile, which is Borel measurable. -/
theorem field_finiteJet {μ : Measure Space} (hu : Continuous u)
    (hg : Integrable (fun x => ((field twist u R).jet x).grad) μ) :
    FiniteJet μ (field twist u R).jet := by
  have hr := rho_continuous.measurable
  have hm := hu.measurable
  have hd := measurable_deriv u
  apply finiteJet hg
  all_goals
    apply Measurable.aestronglyMeasurable
    cases twist <;>
      simp only [field, radialJet, jet, axisJet, Bool.false_eq_true, ↓reduceIte, logRadius] <;>
      fun_prop

/-- The two lab gradients agree off the axis, where the polar derivative
formula applies, and their axial column is zero. -/
theorem field_lab (h : Half m b twist u) (hR : 0 < R)
    (z : ℝ) {y : Cylinder.Plane} (hy : ‖y‖ ∈ Ioc 0 R) :
    (field twist u R).G (embed (z,y)) = (field twist u R).G (embed (0,y)) ∧
    ∀ i, (field twist u R).G (embed (z,y)) i 2 = 0 := by
  have hr (t : ℝ) : rho (embed (t,y)) ∈ Ioc 0 R := by rwa [rho_embed]
  have ht : turn (embed (z,y)) = turn (embed (0,y)) := by
    simp only [turn, cx, cy, rho_embed]
    rfl
  rw [h.lab hR (hr z), h.lab hR (hr 0)]
  constructor
  · simp only [tilt, rho_embed, ht]
  · intro i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
    cases twist <;> fin_cases i <;> simp [turn, Escape.gradient]

theorem field_noCharge (h : Half m b twist u) (hR : 0 < R) (hL : 0 < L) :
    NoCharge R L (field twist u R) := by
  apply noCharge hL (fun y => (field twist u R).n (embed (0,y)))
    (fun y => (field twist u R).G (embed (0,y)))
  have hne : ∀ᵐ y ∂area R, y ≠ 0 := by
    unfold area
    apply ae_restrict_of_ae
    simp [ae_iff]
  filter_upwards with z
  filter_upwards [hne, ae_restrict_mem (μ := (volume : Measure Cylinder.Plane))
    (s := disk R) measurableSet_ball] with y hy hd
  exact ⟨(field_axial_invariance twist u R (x := embed (z,y)) (y := embed (0,y)) rfl rfl).1,
    field_lab h hR z ⟨norm_pos_iff.mpr hy, (mem_ball_zero_iff.mp hd).le⟩⟩

/-- All four properties for the same half-profile and its actual jet. -/
theorem field_properties (h : Half m b twist u) (hR : 0 < R) (hL : 0 < L)
    (hg : Integrable (fun x => ((field twist u R).jet x).grad) (body R L).μ) :
    FiniteJet (body R L).μ (field twist u R).jet ∧
    NoCharge R L (field twist u R) ∧ Periodic R L (field twist u R) ∧
    WallTrace R L 0 (if twist then 0 else 1) (if twist then 1 else 0) (field twist u R) :=
  ⟨field_finiteJet h.continuous hg, field_noCharge h hR hL, field_periodic twist u R L,
    field_wall h hR L⟩

theorem body_region (R L : ℝ) : (body R L).region = Escape.cylinder R L := by
  ext x
  have he : xy x = (!₂[x 0, x 1] : Cylinder.Plane) := by
    ext i
    fin_cases i <;> rfl
  change (x 2 ∈ Ioo 0 L ∧ (!₂[x 0, x 1] : Cylinder.Plane) ∈ disk R) ↔
    (x 2 ∈ Ioo 0 L ∧ rho x < R)
  simp [rho, he, disk]

/-- Apply the four properties to the very witness in the energy formula.
The choice of the softer mode permits either trace in case of a tie. -/
theorem field_attains (K₁ K₂ b q R L : ℝ) (twist : Bool)
    (h₁ : 0 < K₁) (h₂ : 0 < K₂) (hb : 0 < b) (hR : 0 < R) (hL : 0 < L)
    (hchoice : (if twist then K₂ else K₁) = min K₁ K₂) :
    ∃ u, Half (min K₁ K₂) b twist u ∧
      FiniteJet (body R L).μ (field twist u R).jet ∧
      NoCharge R L (field twist u R) ∧ Periodic R L (field twist u R) ∧
      WallTrace R L 0 (if twist then 0 else 1) (if twist then 1 else 0) (field twist u R) ∧
      (field twist u R).elastic (body R L) K₁ K₂ b q =
        L * (2 * π * keff (min K₁ K₂) b + π * (min K₁ K₂ - q)) := by
  obtain ⟨u, h, _, _, hc⟩ := cylinder_attains K₁ K₂ b q R L twist h₁ h₂ hb hR hL hchoice
  obtain ⟨hg, _, he⟩ := hc (body R L) (body_region R L)
  obtain ⟨hj, hn, hp, hw⟩ := field_properties h hR hL hg
  exact ⟨u, h, hj, hn, hp, hw, he⟩

end Nematic.Axial
