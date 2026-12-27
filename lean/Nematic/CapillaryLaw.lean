-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapeMinimum
public import Nematic.Extension

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder
open RelativeDegree

/-- The explicitly extended, defect-free class. The azimuthal rotation
(c,b) is (1,0) at a perpendicular wall and (0,1) at a circular wall. -/
structure Fixed (R L m k q c b : ℝ) (d : Director) : Prop extends RegularField R L d where
  wall : WallTrace R L 0 c b d
  noDefects : Extension.PhysicalA2 R L 0 c b d
  ends : Ends R L m k q c b d

theorem Fixed.strong {R L m k q c b : ℝ} {d : Director} (h : Fixed R L m k q c b d)
    (hr : 0 < R) : Strong R L m k q c b d :=
  ⟨h.toRegularField,h.wall,Extension.noCharge_of_physical hr h.sobolev h.noDefects,h.ends⟩

end Cylinder

end Nematic
