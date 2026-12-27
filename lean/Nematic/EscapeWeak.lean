-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapeRegular
public import Nematic.EscapeSlices

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.Escape

variable {m b R L : ℝ} {twist : Bool} {u : ℝ → ℝ}

theorem cylinder_finite (R : ℝ) (hL : 0 < L) :
    IsFiniteMeasure (volume.restrict (cylinder R L)) := by
  have hi : IntegrableOn (fun _ : Plane => (1:ℝ)) (Metric.ball 0 R) :=
    integrableOn_const measure_ball_lt_top.ne
  have hj := (cylinder_integral R hL (fun _ => (1:ℝ)) hi).1
  rw [isFiniteMeasure_restrict, ← lt_top_iff_ne_top]
  simpa using hj

/-- The cylindrical region, finiteness of the surface measure and the flux
identities for continuous tests. These identities constrain the product of
the normal and the surface measure without specifying each separately. -/
structure CylinderSurface (R L : ℝ) (D : Body) : Prop where
  region : D.region = cylinder R L
  finite : IsFiniteMeasure D.σ
  flux : ∀ (j : Fin 3) (f : Space → ℝ), Continuous f →
    (∫ x, f x * D.ν x j ∂D.σ) = sliceFlux R L j f

/-- Weak differentiation including both face terms, before identifying the
projected flux with the integral over the surface. -/
theorem Half.green (h : Half m b twist u) (hR : 0 < R) (hL : 0 < L)
    (hg : IntegrableOn (fun x => ((field twist u R).jet x).grad) (cylinder R L))
    (i j : Fin 3) (φ : Space → ℝ) (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x in cylinder R L,
        (field twist u R).n x i * fderiv ℝ φ x (EuclideanSpace.single j 1) +
        (field twist u R).G x i j * φ x) =
      sliceFlux R L j (fun x => (field twist u R).n x i * φ x) := by
  let μ := volume.restrict (cylinder R L)
  let v : Space := EuclideanSpace.single j 1
  let : IsFiniteMeasure μ := cylinder_finite R hL
  have hf : MemLp φ 2 μ := hc.continuous.memLp_of_hasCompactSupport hk
  have hd : MemLp (fun x => fderiv ℝ φ x v) 2 μ :=
    ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hk.fderiv_apply ℝ v)
  apply chord_ftc hR hL
  · exact (memLp_one_iff_integrable.mp ((h.memLp_n hR μ i).mul hd)).add
      (memLp_one_iff_integrable.mp ((h.memLp_G hg i j).mul hf))
  · intro y hy hw t ht
    have hn := h.cartesian hR i j (p := line j y) (t := t)
      ⟨line_pos j hy t, line_closed hw ht hR⟩ (coord_deriv j 0 y t) (coord_deriv j 1 y t)
    have hp := ((hc.differentiable (by simp)) (line j y t)).hasFDerivAt.comp_hasDerivAt t
      (line_deriv j y t)
    rw [add_comm]
    exact hn.mul hp

/-- The trace and the weak derivatives in the project's ambient-test definition. -/
theorem Half.H1 (h : Half m b twist u) (hR : 0 < R) (hL : 0 < L)
    {D : Body} (hD : CylinderSurface R L D)
    (hg : Integrable (fun x => ((field twist u R).jet x).grad) D.μ) :
    (field twist u R).H1 D := by
  let := hD.finite
  let : IsFiniteMeasure D.μ := by
    rw [Body.μ, hD.region]
    exact cylinder_finite R hL
  constructor
  · intro i
    refine ⟨h.memLp_n hR D.μ i, h.memLp_n hR D.σ i, h.memLp_G hg i, ?_⟩
    intro φ hc hk j
    have hflux := hD.flux j (fun x => (field twist u R).n x i * φ x)
      (((continuous_pi_iff.mp (h.continuous_field hR)) i).mul hc.continuous)
    rw [Body.μ, hD.region] at hg ⊢
    exact (h.green hR hL hg i j φ hc hk).trans hflux.symm
  · exact Eventually.of_forall fun x => ((field twist u R).frame x).unit

end Nematic.Escape
