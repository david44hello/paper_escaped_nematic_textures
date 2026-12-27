-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.NoSlip
public import Nematic.IdealTubeCore

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Stationary

open scoped Matrix

/-- Theorem 4(b), wall observation. At a no-slip wall point with
horizontal normal and axial director, the axial strain vanishes. -/
theorem wall_strain {wall : Set Space} {x : Space} {ν n : Coord}
    (hwall : RegularWallAt wall x ν) (hν : ν 2 = 0) (hn : n = axial 1)
    (u : Space → Coord) (hu : DifferentiableAt ℝ u x)
    (hzero : ∀ y ∈ wall, u y = 0) :
    n ⬝ᵥ ((symPart (IdealTube.gradient u x)) *ᵥ n) = 0 := by
  let z : Space := EuclideanSpace.single 2 1
  have htan : ν ⬝ᵥ z.ofLp = 0 := by
    simp [z, dotProduct, EuclideanSpace.single, hν]
  obtain ⟨γ, hx, hγ, hw⟩ := hwall.2 z htan
  have hdiff : DifferentiableAt ℝ (fun y => u y 2) (γ 0) := by
    rw [hx]
    exact (differentiableAt_pi.mp hu) 2
  have h := hdiff.hasFDerivAt.comp_hasDerivAt 0 hγ
  have heq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] (fun t => u (γ t) 2) := by
    filter_upwards [hw] with t ht
    rw [hzero _ ht]
    rfl
  have hz : fderiv ℝ (fun y => u y 2) x z = 0 := by
    rw [← hx]
    exact h.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heq.symm)
  change IdealTube.gradient u x 2 2 = 0 at hz
  simp [hn, axial, Matrix.mulVec, dotProduct, Fin.sum_univ_three, symPart, hz]

end Stationary

end Nematic
