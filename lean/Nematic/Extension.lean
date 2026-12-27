-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.ExtensionGlue

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology ContDiff Matrix InnerProductSpace

namespace Nematic.Extension

open Cylinder Flux RelativeDegree

/-! The full no-defect condition in Theorem 2(a).

* `A2` uses the explicit weak gradient. The implication `noCharge` only
  needs positivity of the radius and the original director's H¹ data.
* `PhysicalA2` quantifies over the extension and its distributional
  derivatives up to a.e. equality. The corresponding implication is
  `noCharge_of_physical`.
-/

variable {R L w c s : ℝ} {d : Director}

theorem physical_to_a2 (hr : 0 < R) (hd : d.H1 (body R L))
    (ha : PhysicalA2 R L w c s d) : A2 R L w c s d := by
  obtain ⟨u,G,hu,he,h⟩ := ha
  have hrep : ∀ᵐ x ∂volume.restrict (slab L), u x = value R w c s d x ∧ G x = G x :=
    he.mono fun _ hx => ⟨hx,rfl⟩
  have hi : EqOn (value R w c s d) d.n (body R L).region :=
    fun x hx => by simp [value, ((mem_body x).mp hx).2]
  have ho : ∀ x ∈ slab L, R < radius x → value R w c s d x = radial w c s x :=
    fun x _ hx => by simp [value, hx.not_gt]
  exact (divFree_congr (identify_gradient hr hd (hu.congr hrep) hi ho)).mp
    ((divFree_congr hrep).mp h)

/-- Theorem 2(a), the input bridge to the separated no-charge identity.
Neither a separate trace rule nor any frame integrability assumption is
required when the physical distributional equation is given. -/
theorem noCharge_of_physical (hr : 0 < R) (hd : d.H1 (body R L))
    (ha : PhysicalA2 R L w c s d) : NoCharge R L d :=
  noCharge hr hd (physical_to_a2 hr hd ha)

theorem physical_iff_a2 (hr : 0 < R) (hd : d.H1 (body R L))
    (ht : WallTrace R L w c s d) (hc : ChainTrace (body R L)) :
    PhysicalA2 R L w c s d ↔ A2 R L w c s d :=
  ⟨physical_to_a2 hr hd, fun ha => ⟨_, _, weak_gradient hr hd ht hc, EventuallyEq.rfl, ha⟩⟩

end Nematic.Extension
