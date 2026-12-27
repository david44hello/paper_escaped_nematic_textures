-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Global
public import Nematic.CompactWeighted

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Global

/-- The bounded-domain form of Theorem 1(a,c). The field d denotes the
constant extension. The distributional equation tests on the whole space
so it also controls charges on the boundary. The gradient vanishes on constant level sets, so no
boundary measure condition is needed. -/
theorem bounded_extension {d : Director} {D : Body}
    {v : Coord} {c : Charges} (hd : LocalSobolev d) (hD : Bornology.IsBounded D.region)
    (hv : ∀ᵐ x, x ∉ D.region → d.n x = v)
    (hc : Distributional d c) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, d.elastic D s t k q = d.elastic D s t k r) ∧
    4*π*keff (min s t) k*‖c.moment‖ ≤ d.elastic D s t k q ∧
    4*π*min (min s t) (√(min s t*k))*c.length ≤ d.elastic D s t k q := by
  have hK := hD.isCompact_closure
  have he : ∀ᵐ x, x ∉ closure D.region → d.n x = v :=
    hv.mono fun _ hx he => hx (mt (@subset_closure _ _ D.region _) he)
  have hg := CompactSystem.gradient_zero_of_eq compactComposition (hd.global hK he) hK he
  have hz : ∀ᵐ x, x ∉ D.region → d.G x = 0 := by
    filter_upwards [hg,hv] with x h h' hx
    exact h (h' hx)
  simp_rw [energy_restrict (D := D) hz (Subset.refl _) s t k]
  exact point_defects_local hd hK he hc s t k q hs ht hk

end Global

end Nematic
