-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.RelativeDegreeData

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Real Topology Matrix

namespace Nematic.RelativeDegree

open Cylinder Flux

/-- Splitting a point into its height and horizontal coordinates inverts
the cylinder parametrization. -/
def split (x : Space) : ℝ × Plane := (x 2, !₂[x 0, x 1])

theorem split_embed (p : ℝ × Plane) : split (embed p) = p := by
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;> rfl

theorem embed_split (x : Space) : embed (split x) = x := by
  ext i
  fin_cases i <;> rfl

/-- Putting the Euclidean product norm on the parameter space makes the
coordinate permutation an isometry. -/
def coordinateIsometry : WithLp 2 (ℝ × Plane) ≃ₗᵢ[ℝ] Space where
  toFun := fun p => embed p.ofLp
  invFun := fun x => WithLp.toLp 2 (split x)
  left_inv := fun p => congrArg (WithLp.toLp 2) (split_embed p.ofLp)
  right_inv := fun x => embed_split x
  map_add' := by
    intro p q
    ext i
    fin_cases i <;> rfl
  map_smul' := by
    intro a p
    ext i
    fin_cases i <;> rfl
  norm_map' := by
    intro p
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖embed p.ofLp‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two,
      Real.norm_eq_abs, embed]
    ring

theorem embed_preserving :
    MeasurePreserving embed ((volume : Measure ℝ).prod (volume : Measure Plane)) volume :=
  coordinateIsometry.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ Plane)

theorem embed_preimage (R L : ℝ) :
    embed ⁻¹' (body R L).region = Ioo 0 L ×ˢ disk R := by
  ext p
  change split (embed p) ∈ Ioo 0 L ×ˢ disk R ↔ _
  rw [split_embed]

/-- Euclidean volume on the open cylinder equals the sliced measure for
all radii and lengths. -/
theorem body_volume (R L : ℝ) : (body R L).μ = cyl R L := by
  have he : MeasurableEmbedding embed :=
    ((MeasurableEquiv.toLp 2 (ℝ × Plane)).trans
      coordinateIsometry.toMeasurableEquiv).measurableEmbedding
  rw [Body.μ, ← embed_preserving.map_eq, he.restrict_map, embed_preimage,
    cyl, dz, area, Measure.prod_restrict]

theorem arc_univ : arc.real univ = 2 * π := by
  rw [Measure.toSphere_real_apply_univ]
  simp [Plane, Measure.real, ENNReal.toReal_ofReal Real.pi_pos.le]

end Nematic.RelativeDegree
