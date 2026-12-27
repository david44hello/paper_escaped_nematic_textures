-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EndGreen
public import Nematic.Minimizers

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

structure Tilted (R L w : ℝ) (d : Director) : Prop extends RegularField R L d where
  wall : WallTrace R L w 1 0 d
  bulk : NoCharge R L d
  periodic : Periodic R L d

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

theorem surface_value (hl : 0 < L) (hw : w ∈ Icc (0:ℝ) 1) (ht : WallTrace R L w 1 0 d) :
    surface R L W d = π*R*W*w^2*L := by
  have hsq : 0 ≤ 1-w^2 := by nlinarith [hw.1,hw.2]
  unfold surface
  have h : (∫ z, ∫ p : RelativeDegree.Circle, R*(1-((d.tr (wallPoint R z p) 0)*p.val 0 +
        (d.tr (wallPoint R z p) 1)*p.val 1)^2) ∂arc ∂dz L) =
      ∫ _ : ℝ, ∫ _ : RelativeDegree.Circle, R*w^2 ∂arc ∂dz L := by
    apply integral_congr_ae
    filter_upwards [ht] with z hz
    apply integral_congr_ae
    filter_upwards [hz] with p hp
    have hp2 : p.val 0 ^ 2 + p.val 1 ^ 2 = 1 := by
      have hnorm : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
      have hpow : ‖p.val‖^2 = (1:ℝ) := by rw [hnorm]; norm_num
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hpow
      simpa using hpow
    rw [hp]
    simp only [latitude, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      sub_zero, zero_add]
    rw [show √(1-w^2) * p.val 0 * p.val 0 + √(1-w^2) * p.val 1 * p.val 1 = √(1-w^2) by
      linear_combination √(1-w^2)*hp2, Real.sq_sqrt hsq]
    ring
  rw [h, integral_dz _ _ hl, integral_const, arc_univ, smul_eq_mul]
  ring

theorem axial_value (hl : 0 < L) (R s t k q W : ℝ) :
    perLength R L s t k q W vertical = π*R*W := by
  have ht : WallTrace R L 1 1 0 vertical := by
    filter_upwards with z
    filter_upwards with p
    simp [vertical, latitude, axial]
  have he : vertical.elastic (body R L) s t k q = 0 := by
    simp [Director.elastic, vertical, Jet.energy, Jet.det]
  rw [perLength, he, surface_value hl ⟨zero_le_one,le_rfl⟩ ht]
  field_simp
  simp

/-- The weak law includes the endpoint w=1 and gives a strict comparison
with the actual axial director for each smaller constant tilt. -/
theorem weak_bound (calcD : Calculus R L) (hr : 0 < R) (hl : 0 < L)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hq : q ∈ Icc 0 (2*min s t))
    (hw : w ∈ Icc (0:ℝ) 1) (h : Tilted R L w d) :
    let E := perLength R L s t k q W d
    let m := min s t
    wallCost m k q (R*W) w ≤ E ∧
    (∃ u, IsLeast (wallCost m k q (R*W) '' Icc 0 1) u ∧ u ≤ E) ∧
    sInf (gap m k q '' Ico 0 1) = 2*m-q ∧
    (R*W < 2*m-q → w < 1 → perLength R L s t k q W vertical < E) := by
  intro E m
  have h0 : wallCost m k q (R*W) w ≤ E := by
    unfold E perLength wallCost
    rw [surface_value hl hw h.wall, add_div, mul_div_cancel_right₀ _ hl.ne']
    have hp : 2*π*cap m k w + π*(m-q)*(1-w^2) ≤ d.elastic (body R L) s t k q / L := by
      rcases hw.2.eq_or_lt with he|he
      · rw [he]
        simpa [cap] using div_nonneg (positive_of_ericksen h.finite hk hq) hl.le
      · have hdeg := slice_degree calcD.slicing calcD.gluing hr hl hw.1 he
          (by norm_num : (1:ℝ)^2+0^2=1) h.sobolev h.wall
        have hg := periodic_green h.sobolev (body_volume R L) h.periodic h.wall
          calcD.chain calcD.periodic
        exact capillary_lower (body_volume R L) h.sobolev h.finite hr hl hs ht hk hw hdeg
          h.bulk (Or.inl hg)
    linarith
  obtain ⟨a,_,ha⟩ := wall_minimum m k q (R*W)
  refine ⟨h0, ⟨_,ha,(ha.2 ⟨w, hw, rfl⟩).trans h0⟩,
    (weak_threshold m k q (lt_min hs ht) hk).2, fun hw' hlt => ?_⟩
  rw [axial_value hl, mul_assoc π R W]
  exact (wall_strict _ _ _ _ _ (lt_min hs ht) hk hw' ⟨hw.1,hlt⟩).trans_le h0

end Cylinder

end Nematic
