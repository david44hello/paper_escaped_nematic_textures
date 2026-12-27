-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Escape
public import Nematic.Axial
public import Nematic.Uniform

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder
open RelativeDegree

def strongEnergies (R L s t k q c b : ℝ) :=
  lineEnergy R L s t k q '' {d | Strong R L (min s t) k q c b d}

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

/-- Theorem 2(a), sharp lower bound and minimization for the specified
elastic orderings. The competitors may depend on all three coordinates,
with periodic ends or matching fluxes for both signs. -/
theorem escape_minimum (R L s t k q : ℝ) (twist : Bool) (calcD : Calculus R L)
    (hr : 0 < R) (hl : 0 < L) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (horder : (if twist then t else s) = min s t) :
    let c : ℝ := if twist then 0 else 1
    let b : ℝ := if twist then 1 else 0
    let m := min s t
    IsLeast (strongEnergies R L s t k q c b) (2*π*keff m k + π*(m-q)) ∧
    ∃ u, Escape.Physical s t k q R L twist u ∧
      Strong R L m k q c b (Escape.field twist u R) ∧
      ∀ d, Strong R L m k q c b d →
      lineEnergy R L s t k q (Escape.field twist u R) ≤ lineEnergy R L s t k q d := by
  intro c b m
  obtain ⟨u, hu, ha, he⟩ := escaped_witness R L s t k q twist hr hl hs ht hk horder
  have hcb : c^2+b^2=1 := by unfold c b; cases twist <;> norm_num
  have hf (d : Director) (hd : Strong R L m k q c b d) :=
    strong_bound calcD hr hl hs ht hk hcb hd
  refine ⟨⟨⟨_,ha,he⟩,?_⟩, u, hu, ha, fun d h => he.trans_le (hf d h)⟩
  rintro _ ⟨d, hd, rfl⟩
  exact hf d hd

/-- Both orderings are admitted, including a tie. -/
theorem two_regimes (R L s t k q : ℝ) (calcD : Calculus R L)
    (hr : 0 < R) (hl : 0 < L) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    let value := 2*π*keff (min s t) k + π*(min s t-q)
    (s ≤ t → IsLeast (strongEnergies R L s t k q 1 0) value) ∧
    (t ≤ s → IsLeast (strongEnergies R L s t k q 0 1) value) := by
  exact ⟨fun h => (escape_minimum R L s t k q false calcD hr hl hs ht hk
      (min_eq_left h).symm).1,
    fun h => (escape_minimum R L s t k q true calcD hr hl hs ht hk
      (min_eq_right h).symm).1⟩

end Cylinder

end Nematic
