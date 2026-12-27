-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.CylinderMixed
public import Nematic.DiskProduct

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder
open RelativeDegree SurfaceTrace

/-- Smooth density for real H¹ scalars on cylinders, with the
continuous L² trace. The sequence may be cut off outside the cylinder. -/
def SmoothDensity : Prop :=
  ∀ R L : ℝ, 0 < R → 0 < L → ∀ f : Scalar, f.H1 (body R L) →
    ∃ u : ℕ → Space → ℝ, (∀ n, Test (u n)) ∧
      L2Limit (body R L).μ u f.val ∧
      (∀ i, L2Limit (body R L).μ (fun n => diff i (u n)) (fun x => f.g x i)) ∧
      L2Limit (body R L).σ u f.tr

end Cylinder

end Nematic
