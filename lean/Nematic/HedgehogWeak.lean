-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SharpnessBody
public import Nematic.ColloidWitness
public import Nematic.SurfaceTraceScalar

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.Hedgehog
open Sharpness SurfaceTrace

private theorem radial_lp (μ : Measure Space) [IsFiniteMeasure μ] (i : Fin 3) :
    MemLp (fun x => Colloid.hedgehog x i) 2 μ := by
  have hm : Measurable (fun x => Colloid.hedgehog x i) :=
    measurable_norm.inv.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  by_cases hx : x = 0
  · simp [hx, Colloid.hedgehog, Colloid.scaledPosition]
  exact (PiLp.norm_apply_le (WithLp.toLp 2 (Colloid.hedgehog x) : Space) i).trans_eq
    (Colloid.hedgehog_unit hx)

private theorem radial_smooth (i : Fin 3) {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => Colloid.hedgehog y i) x := by
  have hid : ContDiffAt ℝ ∞ (fun y : Space => y) x := contDiffAt_id
  exact ((hid.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).mul ((contDiffAt_piLp 2).mp hid i)

/-- Cut the test into a part supported inside the ball and a remainder
vanishing near the singularity. Only the latter contributes to the trace. -/
private theorem green_off_origin {D : Body} {R : ℝ} (hD : Genuine D) (hr : 0 < R)
    (hB : D.region = Metric.ball (0 : Space) R) {f : Space → ℝ}
    (hf : Interior D.region f (fun j => diff j f))
    (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x)
    {φ : Space → ℝ} (hφ : Test φ) (j : Fin 3) :
    (∫ x in D.region, f x * diff j φ x + diff j f x * φ x) =
      ∫ x, f x * φ x * D.ν x j ∂D.σ := by
  let χ : ContDiffBump (0 : Space) := ⟨R/4, R/2, by positivity, by linarith⟩
  let ψ : Space → ℝ := (χ : Space → ℝ) * φ
  have hψ : Test ψ := ⟨χ.contDiff.mul hφ.smooth, χ.hasCompactSupport.mul_right⟩
  have hsub : tsupport ψ ⊆ D.region := by
    apply tsupport_mul_subset_left.trans
    rw [χ.tsupport_eq, hB]
    exact Metric.closedBall_subset_ball (half_lt_self hr)
  have hrest : ContDiff ℝ ∞ (φ - ψ) := hφ.smooth.sub hψ.smooth
  have hprod : ContDiff ℝ ∞ (f * (φ - ψ)) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [χ.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self χ.rIn_pos)] with y hy
      simp [ψ, hy]
    exact (hs x hx).mul hrest.contDiffAt
  let w := fun (u : Space → ℝ) (x : Space) => f x * diff j u x + diff j f x * u x
  have hi {u : Space → ℝ} (hu : Test u) : IntegrableOn (w u) D.region :=
    (hf.value.integrable_mul ((hu.partial j).lp D.region)).add
      ((hf.grad j).integrable_mul (hu.lp D.region))
  have hz : (∫ x in D.region, w ψ x) = 0 := hf.weak ψ hψ hsub j
  calc
    (∫ x in D.region, w φ x) = ∫ x in D.region, w φ x - w ψ x := by
      rw [integral_sub (hi hφ) (hi hψ), hz, sub_zero]
    _ = ∫ x in D.region, diff j (f * (φ - ψ)) x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae ((countable_singleton (0 : Space)).ae_notMem volume)]
        with x hx
      simp [w, diff, fderiv_mul ((hs x hx).differentiableAt (by simp))
        (hrest.differentiable (by simp) x), fderiv_sub (hφ.smooth.differentiable (by simp) x)
          (hψ.smooth.differentiable (by simp) x)]
      ring
    _ = ∫ x, (f * (φ - ψ)) x * D.ν x j ∂D.σ := hD.outward _ (hprod.of_le (by simp)) j
    _ = _ := by
      apply integral_congr_ae
      have ha : ∀ᵐ x ∂D.σ, x ∈ frontier D.region := by
        rw [hD.area]
        exact area_ae_frontier _
      filter_upwards [ha] with x hx
      rw [hD.isOpen.frontier_eq] at hx
      have he : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hsub h))
      simp [he]

/-- The radial hedgehog has its pointwise boundary values as the weak trace.
The square integrability of its classical gradient is supplied separately. -/
theorem radial_h1 {D : Body} {R : ℝ} (hD : Genuine D) (hr : 0 < R)
    (hB : D.region = Metric.ball (0 : Space) R) (i : Fin 3)
    (hgrad : ∀ j, MemLp (fun x => Colloid.derivativeMatrix Colloid.hedgehog x i j) 2 D.μ) :
    (Scalar.mk (fun x => Colloid.hedgehog x i)
      (fun x => Colloid.derivativeMatrix Colloid.hedgehog x i)
      (fun x => Colloid.hedgehog x i)).H1 D := by
  have : IsFiniteMeasure D.μ := isFiniteMeasure_restrict.mpr hD.bounded.measure_lt_top.ne
  have : IsFiniteMeasure D.σ := hD.finite
  let f := fun x => Colloid.hedgehog x i
  have hf : Interior D.region f (fun j => diff j f) :=
    interior_of_smooth_off hD.isOpen (countable_singleton (0 : Space)) (radial_lp D.μ i)
      hgrad (fun x hx => (radial_smooth i hx.2).differentiableAt (by simp))
      (fun _ _ _ => rfl)
  refine ⟨hf.value, radial_lp D.σ i, hgrad, ?_⟩
  intro φ hφ hcomp j
  exact green_off_origin hD hr hB hf (fun _ hx => radial_smooth i hx) ⟨hφ, hcomp⟩ j

end Nematic.Hedgehog
