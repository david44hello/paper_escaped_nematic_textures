-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.ExtensionTrace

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
* For the continuous case the only inputs are the existing scalar chain
  rule with trace and the general continuous-map BCL theorem below.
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

/-- General analytic input for automatic (A2) only. On any open subset
of three-space the Brezis–Coron–Lieb current of a continuous, locally H¹,
sphere-valued map has zero distributional divergence. The statement
contains no geometry, boundary data or extension construction. -/
def ContinuousBCL : Prop :=
  ∀ U : Set Space, IsOpen U → ∀ (u : Space → Coord) (G : Space → Mat),
    WeakGradient U u G → ContinuousOn u U → (∀ x ∈ U, u x ⬝ᵥ u x = 1) →
    ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, fderiv ℝ φ x (top u G x)) = 0

/-- With continuous anchoring, sphere-valuedness on the exterior follows
from that of the original director, without extra parameter restrictions. -/
theorem value_unit (hr : 0 < R) (hd : d.H1 (body R L)) (ht : WallTrace R L w c s d)
    (hc : ChainTrace (body R L)) (hn : ContinuousOn d.n (withWall R L))
    (x : Space) (hx : x ∈ slab L) :
    value R w c s d x ⬝ᵥ value R w c s d x = 1 := by
  by_cases h : radius x < R
  · simpa only [value, ite_eq_left h] using Pullback.unit_dot d x
  obtain ⟨a,ha⟩ := radial_projection w c s (hr.trans_le (le_of_not_gt h))
  have hm := wall_match hr hd ht hc hn (x := wallPoint R (x 2) a) hx (radius_wall hr _ _)
  have hv : value R w c s d x = d.n (wallPoint R (x 2) a) := by
    simp only [value, ite_eq_right h, hm, ha, radial_wall hr]
  rw [hv, Pullback.unit_dot]

/-- Automatic (A2) for a director continuous up to the lateral boundary.
The caps need no extra regularity since the test support avoids them. -/
theorem a2_of_continuous (bcl : ContinuousBCL) (hr : 0 < R) (hd : d.H1 (body R L))
    (ht : WallTrace R L w c s d) (hc : ChainTrace (body R L))
    (hn : ContinuousOn d.n (withWall R L)) : A2 R L w c s d :=
  bcl _ (slab_open L) _ _ (weak_gradient hr hd ht hc) (continuous_value hr hd ht hc hn)
    (value_unit hr hd ht hc hn)

theorem physical_of_continuous (bcl : ContinuousBCL) (hr : 0 < R) (hd : d.H1 (body R L))
    (ht : WallTrace R L w c s d) (hc : ChainTrace (body R L))
    (hn : ContinuousOn d.n (withWall R L)) : PhysicalA2 R L w c s d :=
  (physical_iff_a2 hr hd ht hc).mpr (a2_of_continuous bcl hr hd ht hc hn)

theorem noCharge_of_continuous (bcl : ContinuousBCL) (hr : 0 < R) (hd : d.H1 (body R L))
    (ht : WallTrace R L w c s d) (hc : ChainTrace (body R L))
    (hn : ContinuousOn d.n (withWall R L)) : NoCharge R L d :=
  noCharge hr hd (a2_of_continuous bcl hr hd ht hc hn)

end Nematic.Extension
