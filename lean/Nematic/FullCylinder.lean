-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.AxialTests

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder
open RelativeDegree Global

/-- The physical comparison class. A1 is prescribed by the wall rotation,
A2 on the radially extended field, and A3 by either alternative in Ends. -/
structure Admissible (R L m k q c b : ℝ) (d : Director) : Prop where
  h1 : d.H1 (body R L)
  wall : WallTrace R L 0 c b d
  defect : Extension.PhysicalA2 R L 0 c b d
  ends : Ends R L m k q c b d

variable {R L m k q c b s t w W : ℝ} {d : Director}

theorem reframe_a2 (ha : Extension.PhysicalA2 R L w c b d) :
    Extension.PhysicalA2 R L w c b (reframe d) := by
  have he : Extension.value R w c b (reframe d) = Extension.value R w c b d := by
    funext x
    simp only [Extension.value, reframe_n]
  unfold Extension.PhysicalA2
  rw [he]
  exact ha

theorem reframe_elastic (d : Director) (D : Body) (s t k q : ℝ) :
    (reframe d).elastic D s t k q = d.elastic D s t k q := by
  simp only [Director.elastic, reframe_energy]

theorem reframe_face {z : ℝ} {v : RelativeDegree.Circle → Coord} {e : EndTrace}
    (h : Face R z d v e) : Face R z (reframe d) v e :=
  ⟨h.value,h.disk,h.unit⟩

theorem reframe_ends (he : Ends R L m k q c b d) : Ends R L m k q c b (reframe d) := by
  rcases he with hp | ⟨lo,hi,hl,hh,hm⟩
  · exact Or.inl hp
  · exact Or.inr ⟨lo,hi,reframe_face hl,reframe_face hh,hm⟩

theorem Admissible.bound (h : Admissible R L (min s t) k q c b d)
    (calcD : Calculus R L) (hr : 0 < R) (hl : 0 < L) (hs : 0 < s) (ht : 0 < t)
    (hk : 0 < k) (hcb : c^2 + b^2 = 1) :
    2*π*keff (min s t) k + π*(min s t-q) ≤ lineEnergy R L s t k q d := by
  have hf : Fixed R L (min s t) k q c b (reframe d) :=
    ⟨⟨reframe_H1 h.h1, reframe_finite h.h1⟩, h.wall, reframe_a2 h.defect, reframe_ends h.ends⟩
  rw [lineEnergy, ← reframe_elastic d]
  exact strong_bound calcD hr hl hs ht hk hcb (hf.strong hr)

/-- Theorem 2(a) for arbitrary H¹ competitors. For either choice of wall
the bound holds in both elastic orderings. In the stated ordering it is
attained by the actual half-profile in the same three-dimensional class. -/
theorem escaped_capillary (R L s t k q : ℝ) (twist : Bool) (calcD : Calculus R L)
    (hr : 0 < R) (hl : 0 < L) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    let c : ℝ := if twist then 0 else 1
    let b : ℝ := if twist then 1 else 0
    let m := min s t
    let A := {d | Admissible R L m k q c b d}
    let E := lineEnergy R L s t k q
    let B := 2*π*keff m k + π*(m-q)
    (∀ d ∈ A, B ≤ E d) ∧
    ((if twist then t else s) = m → IsLeast (E '' A) B ∧
      ∃ u, Escape.Physical s t k q R L twist u ∧ Escape.field twist u R ∈ A ∧
        E (Escape.field twist u R) = B ∧ IsMinOn E A (Escape.field twist u R)) := by
  intro c b m A E B
  have hcb : c^2+b^2=1 := by unfold c b; cases twist <;> norm_num
  have lower (d : Director) (hd : d ∈ A) : B ≤ E d :=
    Admissible.bound hd calcD hr hl hs ht hk hcb
  refine ⟨lower, fun horder => ?_⟩
  obtain ⟨u, hu, h, he⟩ := escaped_witness R L s t k q twist hr hl hs ht hk horder
  have ha : Extension.PhysicalA2 R L 0 c b (Escape.field twist u R) :=
    (Extension.physical_iff_a2 hr hu.h1 hu.wall calcD.chain).mpr
      (Axial.field_A2 hu.profile hr hl hu.h1 0 c b)
  have hm : Escape.field twist u R ∈ A := Admissible.mk hu.h1 h.wall ha h.ends
  refine ⟨⟨⟨_,hm,he⟩,?_⟩,u,hu,hm,he,?_⟩
  · rintro _ ⟨d,hd,rfl⟩
    exact lower d hd
  · intro d hd
    exact he.trans_le (lower d hd)

/-- Weak homeotropic anchoring at fixed nonnegative tilt. The moving
frame needs no separate integrability or continuity assumption. -/
theorem weak_wall (R L s t k q w W : ℝ) (calcD : Calculus R L)
    (hr : 0 < R) (hl : 0 < L) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hq : q ∈ Icc 0 (2*min s t)) (hw : w ∈ Icc (0:ℝ) 1)
    (d : Director) (hd : d.H1 (body R L))
    (htr : WallTrace R L w 1 0 d) (hp : Periodic R L d)
    (ha : Extension.PhysicalA2 R L w 1 0 d) :
    let E := perLength R L s t k q W d
    let m := min s t
    wallCost m k q (R*W) w ≤ E ∧
    (∃ u, IsLeast (wallCost m k q (R*W) '' Icc 0 1) u ∧ u ≤ E) ∧
    sInf (gap m k q '' Ico 0 1) = 2*m-q ∧
    perLength R L s t k q W vertical = π*R*W ∧
    (R*W < 2*m-q → w < 1 → π*R*W < E) := by
  have h := weak_anchoring R L s t k q w W calcD hr hl hs ht hk hq hw (reframe d)
    (reframe_H1 hd) (reframe_finite hd) htr hp (reframe_a2 ha)
  have he : perLength R L s t k q W (reframe d) = perLength R L s t k q W d := by
    unfold perLength
    rw [reframe_elastic]
    rfl
  have hv := axial_value hl R s t k q W
  dsimp only at h
  rw [he,hv] at h
  exact ⟨h.1,h.2.1,h.2.2.1,hv,h.2.2.2⟩

end Cylinder

end Nematic
