-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EndGreen

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder
open RelativeDegree

/-- Scalar background results on a cylinder. No coefficient or energy occurs here. -/
structure Calculus (R L : ℝ) : Prop where
  slicing : TraceSlicing
  gluing : GluedDegree
  chain : ChainTrace (body R L)
  periodic : PeriodicIBP R L
  caps : CapIBP R L
  planar : DiskIBP R

/-- The alternative (A3) on nonperiodic fields includes the in-plane weak
derivatives of both traces and equality of both signed fluxes. -/
def Ends (R L m k q c s : ℝ) (d : Director) :=
  Periodic R L d ∨ ∃ lo hi, Face R 0 d (latitude 0 c s) lo ∧
    Face R L d (latitude 0 c s) hi ∧ matchEnds R m k q lo hi

/-- The director and its square-integrable gradient in an orthonormal frame. -/
structure RegularField (R L : ℝ) (d : Director) : Prop where
  sobolev : d.H1 (body R L)
  finite : FiniteJet (body R L).μ d.jet

structure Strong (R L m k q c s : ℝ) (d : Director) : Prop extends RegularField R L d where
  wall : WallTrace R L 0 c s d
  bulk : NoCharge R L d
  ends : Ends R L m k q c s d

variable {R L w s t k q c b W : ℝ} {d : Director}

/-- Theorem 2(a). Taking (c,b)=(1,0) gives the homeotropic trace and
(0,1) gives the circular tangential trace. Any fixed rotation works in the lower bound. -/
theorem strong_bound (calcD : Calculus R L) (hr : 0 < R) (hl : 0 < L)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hcb : c^2+b^2=1)
    (h : Strong R L (min s t) k q c b d) :
    2*π*keff (min s t) k + π*(min s t-q) ≤ d.elastic (body R L) s t k q / L := by
  have deg := slice_degree calcD.slicing calcD.gluing hr hl le_rfl zero_lt_one hcb
    h.sobolev h.wall
  apply strong_capillary (body_volume R L) h.sobolev h.finite hr hl hs ht hk deg h.bulk
  rcases h.ends with hp|⟨lo,hi,hlo,hhi,he⟩
  · exact Or.inl (periodic_green h.sobolev (body_volume R L) hp h.wall calcD.chain calcD.periodic)
  · exact Or.inr ⟨lo,hi,end_green h.sobolev h.wall (by constructor <;> norm_num)
      hlo hhi calcD.chain calcD.caps calcD.planar,he⟩

end Cylinder

end Nematic
