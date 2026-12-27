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

/-- Theorem 2(a). Equality for the escaped profile and comparison with
all defect-free three-dimensional competitors, including the matched end case. -/
theorem minimum (R L s t k q : ℝ) (twist : Bool) (calcD : Calculus R L)
    (bcl : Extension.ContinuousBCL) (hr : 0 < R) (hl : 0 < L) (hs : 0 < s)
    (ht : 0 < t) (hk : 0 < k) (horder : (if twist then t else s) = min s t) :
    let c : ℝ := if twist then 0 else 1
    let b : ℝ := if twist then 1 else 0
    let m := min s t
    let competitors := {d | Fixed R L m k q c b d}
    IsLeast (lineEnergy R L s t k q '' competitors) (2*π*keff m k + π*(m-q)) ∧
    ∃ u, Escape.Physical s t k q R L twist u ∧ Escape.field twist u R ∈ competitors ∧
      IsMinOn (lineEnergy R L s t k q) competitors (Escape.field twist u R) := by
  intro c b m competitors
  obtain ⟨u, hu, ha, he⟩ := escaped_witness R L s t k q twist hr hl hs ht hk horder
  have hcb : c^2+b^2=1 := by unfold c b; cases twist <;> norm_num
  have hf (d : Director) (hd : d ∈ competitors) :=
    strong_bound calcD hr hl hs ht hk hcb (Fixed.strong hd hr)
  have hm : Escape.field twist u R ∈ competitors :=
    Fixed.mk ha.toRegularField ha.wall
      (Extension.physical_of_continuous bcl hr hu.h1 hu.wall calcD.chain hu.continuous.continuousOn)
      ha.ends
  refine ⟨⟨⟨_,hm,he⟩,?_⟩,u,hu,hm,?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact hf d hd
  · intro d hd
    exact he.trans_le (hf d hd)

/-- A fixed meridional tilt. Strict comparison with the axial texture
is only asserted when the tilt parameter is less than one. -/
theorem weak_anchoring (R L s t k q w W : ℝ) (calcD : Calculus R L)
    (hr : 0 < R) (hl : 0 < L) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hq : q ∈ Icc 0 (2*min s t)) (hw : w ∈ Icc (0:ℝ) 1)
    (d : Director) (hd : d.H1 (body R L)) (hf : FiniteJet (body R L).μ d.jet)
    (htr : WallTrace R L w 1 0 d) (hp : Periodic R L d)
    (ha : Extension.PhysicalA2 R L w 1 0 d) :
    let E := perLength R L s t k q W d
    let m := min s t
    wallCost m k q (R*W) w ≤ E ∧
    (∃ u, IsLeast (wallCost m k q (R*W) '' Icc 0 1) u ∧ u ≤ E) ∧
    sInf (gap m k q '' Ico 0 1) = 2*m-q ∧
    (R*W < 2*m-q → w < 1 → perLength R L s t k q W vertical < E) :=
  weak_bound calcD hr hl hs ht hk hq hw
    ⟨⟨hd,hf⟩,htr,Extension.noCharge_of_physical hr hd ha,hp⟩

end Cylinder

end Nematic
