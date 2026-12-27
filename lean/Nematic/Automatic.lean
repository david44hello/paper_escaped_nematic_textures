-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.DensityAssembly
public import Nematic.ContinuousFlux

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder
open RelativeDegree

/-- In Theorem 2(a), continuity up to the side of the cylinder ensures
that extension by the prescribed wall trace carries no charge. -/
theorem automatic_A2 {R L w c s : ℝ} {d : Director}
    (hr : 0 < R) (hl : 0 < L) (hd : d.H1 (body R L))
    (ht : WallTrace R L w c s d) (hn : ContinuousOn d.n (Extension.withWall R L)) :
    Extension.PhysicalA2 R L w c s d :=
  Extension.physical_of_continuous_wall hr hd ht (smoothDensity.chain hr hl) hn

end Cylinder

end Nematic
