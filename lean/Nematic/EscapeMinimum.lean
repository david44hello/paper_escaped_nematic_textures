-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Escape
public import Nematic.Axial
public import Nematic.Cylinder

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder
open RelativeDegree

/-- An actual escaped field in the three-dimensional comparison class, including
its weak derivatives, wall and axis values and the no-charge equation. -/
theorem escaped_witness (R L s t k q : ℝ) (twist : Bool) (hr : 0 < R) (hl : 0 < L)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (horder : (if twist then t else s) = min s t) :
    ∃ u, Escape.Physical s t k q R L twist u ∧
      Strong R L (min s t) k q (if twist then 0 else 1) (if twist then 1 else 0)
        (Escape.field twist u R) ∧
      lineEnergy R L s t k q (Escape.field twist u R) =
        2*π*keff (min s t) k + π*(min s t-q) := by
  obtain ⟨u, hu⟩ := Escape.physical_attains s t k q R L twist hs ht hk hr hl horder
  obtain ⟨hj,hn,hp,hw⟩ := Axial.field_properties hu.profile hr hl hu.grad
  refine ⟨u, hu, ⟨⟨hu.h1, hj⟩, hw, hn, Or.inl hp⟩, ?_⟩
  rw [lineEnergy, hu.energy, mul_div_cancel_left₀ _ hl.ne']

end Cylinder

end Nematic
