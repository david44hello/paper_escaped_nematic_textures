-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Uniform
public import Nematic.Extension
public import Nematic.SignedTiltBound
public import Nematic.EscapeLaw

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology

namespace Nematic.SignedTilt

open Cylinder RelativeDegree

variable {R L w s t k q W : ℝ} {d : Director}

private theorem physical_of_zero_jet (hr : 0 < R) (hc : ChainTrace (body R L))
    (hd : d.H1 (body R L)) (ht : WallTrace R L w 1 0 d) (hj : d.jet = vertical.jet) :
    Extension.PhysicalA2 R L w 1 0 d := by
  apply (Extension.physical_iff_a2 hr hd ht hc).mpr
  intro φ _ _ _
  rw [Extension.integral_eq_body hr]
  have hz (x : Space) : Flux.current d x = 0 := by
    apply norm_eq_zero.mp
    rw [Flux.norm_current, hj]
    simp [vertical, Jet.mass, Jet.dx, Jet.dy, Jet.det]
  simp [hz]

/-- The constant axial director has zero current even for tests crossing the wall. -/
theorem axial_physical (hr : 0 < R) (hc : ChainTrace (body R L)) :
    Extension.PhysicalA2 R L 1 1 0 vertical := by
  have hv := Cylinder.axial_admissible hc
  exact physical_of_zero_jet hr hc hv.sobolev hv.wall rfl

theorem axial_admissible (hr : 0 < R) (hc : ChainTrace (body R L)) :
    Admissible R L 1 vertical := by
  have hv := Cylinder.axial_admissible hc
  exact ⟨hv.sobolev, hv.wall, hv.periodic, axial_physical hr hc⟩

/-- Work in a measurable adapted frame. The trace is unchanged by definition,
and the field in the physical extension only uses the director itself. -/
theorem Admissible.reframe (h : Admissible R L w d) (hr : 0 < R) :
    Tilted R L w (Global.reframe d) := by
  have hd := Global.reframe_H1 h.sobolev
  refine ⟨⟨hd, Global.reframe_finite h.sobolev⟩, h.wall, ?_, h.periodic⟩
  apply Extension.noCharge_of_physical (w := w) (c := 1) (s := 0) hr hd
  have he : Extension.value R w 1 0 (Global.reframe d) = Extension.value R w 1 0 d := by
    funext x
    simp only [Extension.value, Global.reframe_n]
  simpa only [Extension.PhysicalA2, he] using h.noDefects

/-- Separate elastic and surface contributions on the physical class. -/
theorem Admissible.costs (h : Admissible R L w d) (calcD : Calculus R L)
    (hr : 0 < R) (hl : 0 < L) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hq : q ∈ Icc 0 (2*min s t)) (hw : w ∈ Icc (-1:ℝ) 1) (W : ℝ) :
    let m := min s t
    2*π*cap m k |w| + π*(m-q)*(1-w^2) ≤ d.elastic (body R L) s t k q / L ∧
    surface R L W d = π*R*W*w^2*L := by
  refine ⟨?_, SignedTilt.surface_value hl hw h.wall⟩
  simpa only [Director.elastic, Global.reframe_energy] using
    SignedTilt.elastic_lower calcD hr hl hs ht hk hq hw (h.reframe hr)

/-- Physical fixed-height comparison with no frame integrability hypothesis. -/
theorem Admissible.lower (h : Admissible R L w d) (calcD : Calculus R L)
    (hr : 0 < R) (hl : 0 < L) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hq : q ∈ Icc 0 (2*min s t)) (hw : w ∈ Icc (-1:ℝ) 1) :
    wallCost (min s t) k q (R*W) |w| ≤ perLength R L s t k q W d := by
  have hb := SignedTilt.weak_bound (W := W) calcD hr hl hs ht hk hq hw (h.reframe hr)
  simp only [perLength, Director.elastic, Global.reframe_energy] at hb
  exact hb

/-- Theorem 2(a), weak anchoring for signed constant meridional wall heights.
The magnitude parametrizes the scalar comparison, while all admissibility
conditions refer to the original signed trace. -/
theorem weak_anchoring (R L s t k q w W : ℝ) (calcD : Calculus R L)
    (hr : 0 < R) (hl : 0 < L) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hq : q ∈ Icc 0 (2*min s t)) (hw : w ∈ Icc (-1:ℝ) 1)
    (d : Director) (hd : d.H1 (body R L)) (htr : WallTrace R L w 1 0 d)
    (hp : Periodic R L d) (ha : Extension.PhysicalA2 R L w 1 0 d) :
    let E := perLength R L s t k q W d
    let m := min s t
    wallCost m k q (R*W) |w| ≤ E ∧
    (∃ u, IsLeast (wallCost m k q (R*W) '' Icc 0 1) u ∧ u ≤ E) ∧
    sInf (gap m k q '' Ico 0 1) = 2*m-q ∧
    (R*W < 2*m-q → |w| < 1 → perLength R L s t k q W vertical < E) := by
  intro E m
  have h : Admissible R L w d := ⟨hd, htr, hp, ha⟩
  have hb := h.lower (W := W) calcD hr hl hs ht hk hq hw
  have hw' : |w| ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg w, abs_le.mpr hw⟩
  obtain ⟨u, _, hu⟩ := wall_minimum m k q (R*W)
  refine ⟨hb, ⟨_, hu, (hu.2 ⟨|w|, hw', rfl⟩).trans hb⟩,
    (weak_threshold m k q (lt_min hs ht) hk).2, fun hW hlt => ?_⟩
  rw [axial_value hl, mul_assoc π R W]
  exact (wall_strict _ _ _ _ _ (lt_min hs ht) hk hW ⟨hw'.1, hlt⟩).trans_le hb

/-- For positive bend the scalar gap is strictly above its infimum at
each nonpolar height. In particular, the strict comparison survives at
the calibrated threshold itself. -/
theorem cap_cost_strict {m u : ℝ} (hm : 0 < m) (hk : 0 < k) (hu : u ∈ Ico (0:ℝ) 1) :
    m*(1-u^2) < 2*cap m k u := by
  have hdec : StrictAntiOn (fun x => 2*cap m k x + m*x^2) (Icc (0:ℝ) 1) := by
    have hc := cap_continuous m k
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1) (by fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    have hsq : (m*x)^2 < m*(k+(m-k)*x^2) := by
      have h : 0 < 1-x^2 := by nlinarith [hx.1, hx.2]
      linarith only [mul_pos (mul_pos hm hk) h]
    have hlt : m*x < weightW m k x := by
      simpa only [weightW, Real.sqrt_sq (mul_nonneg hm.le hx.1.le)] using
        Real.sqrt_lt_sqrt (sq_nonneg (m*x)) hsq
    have hd := ((cap_deriv m k x).const_mul 2).add (((hasDerivAt_id' x).pow 2).const_mul m)
    refine hd.deriv.trans_lt ?_
    norm_num
    linarith
  have h := hdec (show u ∈ Icc (0:ℝ) 1 from ⟨hu.1, hu.2.le⟩) ⟨zero_le_one, le_rfl⟩ hu.2
  simp only [show cap m k 1 = 0 by simp [cap]] at h
  linarith

theorem wall_strict_of_le {m a u : ℝ} (hm : 0 < m) (hk : 0 < k)
    (ha : a ≤ 2*m-q) (hu : u ∈ Ico (0:ℝ) 1) :
    π*a < wallCost m k q a u := by
  have hs : 0 < 1-u^2 := by nlinarith [hu.1, hu.2]
  have h : 0 < 2*cap m k u + (m-q-a)*(1-u^2) := by
    linarith only [cap_cost_strict hm hk hu, mul_nonneg (sub_nonneg.mpr ha) hs.le]
  unfold wallCost
  linarith only [mul_pos Real.pi_pos h]

/-- Actual minimum on a fixed class of H¹ directors, independent of the
elastic and anchoring coefficients. The strict conclusion excludes both
polar heights. -/
theorem axial_minimum (calcD : Calculus R L) (hr : 0 < R) (hl : 0 < L)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hq : q ∈ Icc 0 (2*min s t))
    (hW : R*W ≤ 2*min s t-q) :
    Admissible R L 1 vertical ∧ vertical ∈ competitors R L ∧
    IsLeast (perLength R L s t k q W '' competitors R L) (π*R*W) ∧
    IsMinOn (perLength R L s t k q W) (competitors R L) vertical ∧
    ∀ (w : ℝ) (d : Director), |w| < 1 → Admissible R L w d →
      π*R*W < perLength R L s t k q W d := by
  have hv := SignedTilt.axial_admissible hr calcD.chain
  have hmem : vertical ∈ competitors R L := ⟨1, by constructor <;> norm_num, hv⟩
  have he := axial_value hl R s t k q W
  have hlt (w : ℝ) (d : Director) (hw : |w| < 1) (had : Admissible R L w d) :
      π*R*W < perLength R L s t k q W d := by
    rw [mul_assoc π R W]
    exact (wall_strict_of_le (lt_min hs ht) hk hW ⟨abs_nonneg w, hw⟩).trans_le
      (had.lower calcD hr hl hs ht hk hq (abs_le.mp hw.le))
  have hmin (d : Director) (hd : d ∈ competitors R L) : π*R*W ≤ perLength R L s t k q W d := by
    obtain ⟨w, hw, had⟩ := hd
    rcases (abs_le.mpr hw).eq_or_lt with heq | h
    · have hb := had.lower (W := W) calcD hr hl hs ht hk hq hw
      rwa [heq, wall_uniform, ← mul_assoc] at hb
    · exact (hlt w d h had).le
  refine ⟨hv, hmem, ⟨⟨_, hmem, he⟩, ?_⟩, fun d hd => he.trans_le (hmin d hd), hlt⟩
  rintro _ ⟨d, hd, rfl⟩
  exact hmin d hd

/-- The other axial texture. A half turn gives a positively oriented frame. -/
def south : Director :=
  ⟨fun _ => tiltFrame π, vertical.jet, fun _ => axial (-1)⟩

theorem south_uniform (D : Body) : south.uniform D (-1) := by
  constructor
  · filter_upwards with x
    refine ⟨?_, by simp [south, vertical, Jet.grad]⟩
    funext i
    fin_cases i <;> simp [south, Director.n, Frame.axis, tiltFrame, axial]
  · exact Eventually.of_forall fun _ => rfl

theorem south_admissible (hr : 0 < R) (hc : ChainTrace (body R L)) :
    Admissible R L (-1) south := by
  have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hneg : (Scalar.mk (fun _ => -1) (fun _ _ => 0) (fun _ => -1)).H1 (body R L) := by
    have hcst : Chain (fun _ => -1) (fun _ => 0) :=
      ⟨continuousOn_const, fun u _ => hasDerivAt_const u (-1)⟩
    simpa [compose] using hc _ (zero_scalar _) (Eventually.of_forall fun _ => h0)
      (Eventually.of_forall fun _ => h0) _ _ hcst
  have hd : south.H1 (body R L) := by
    constructor
    · intro i
      fin_cases i <;>
        simp [Director.component, south, vertical, tiltFrame, Director.n, Frame.axis,
          Director.G, Frame.lab, Jet.matrix, axial, Matrix.mul_apply, Fin.sum_univ_succ] <;>
        first | exact zero_scalar _ | exact hneg
    · filter_upwards with x
      simp [south, axial]
  have ht : WallTrace R L (-1) 1 0 south := by
    filter_upwards with z
    filter_upwards with p
    simp [south, latitude, axial]
  exact ⟨hd, ht, Eventually.of_forall (fun _ => rfl), physical_of_zero_jet hr hc hd ht rfl⟩

/-- Both axial directions have the same energy for every anchoring strength. -/
theorem south_value (hl : 0 < L) (R s t k q W : ℝ) :
    perLength R L s t k q W south = π*R*W :=
  axial_value hl R s t k q W

/-- Both axial orientations minimize at and below the threshold. -/
theorem south_minimum (calcD : Calculus R L) (hr : 0 < R) (hl : 0 < L)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hq : q ∈ Icc 0 (2*min s t))
    (hW : R*W ≤ 2*min s t-q) :
    south ∈ competitors R L ∧ IsMinOn (perLength R L s t k q W) (competitors R L) south := by
  have hmem : south ∈ competitors R L :=
    ⟨-1, by constructor <;> norm_num, south_admissible hr calcD.chain⟩
  have hmin := (SignedTilt.axial_minimum calcD hr hl hs ht hk hq hW).2.2.1
  exact ⟨hmem, fun d hd => (south_value hl R s t k q W).trans_le (hmin.2 ⟨d, hd, rfl⟩)⟩

/-- Signed meridional wall law with the boundary identities obtained
from scalar approximation and the ordinary disk calculus. -/
theorem signed_law (R L s t k q w W : ℝ) (h : Background)
    (hr : 0 < R) (hl : 0 < L) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hq : q ∈ Icc 0 (2*min s t)) (hw : w ∈ Icc (-1:ℝ) 1)
    (d : Director) (hd : d.H1 (body R L)) (htr : WallTrace R L w 1 0 d)
    (hp : Periodic R L d) (ha : Extension.PhysicalA2 R L w 1 0 d) :
    let E := perLength R L s t k q W d
    let m := min s t
    wallCost m k q (R*W) |w| ≤ E ∧
    (∃ u, IsLeast (wallCost m k q (R*W) '' Icc 0 1) u ∧ u ≤ E) ∧
    sInf (gap m k q '' Ico 0 1) = 2*m-q ∧
    (R*W < 2*m-q → |w| < 1 → perLength R L s t k q W vertical < E) :=
  weak_anchoring R L s t k q w W (h.calculus hr hl) hr hl hs ht hk hq hw d hd htr hp ha

/-- The uniform axial state minimizes within the full class of signed
constant wall tilts. Strict comparison excludes the two polar heights. -/
theorem uniform_law (h : Background) (hr : 0 < R) (hl : 0 < L)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hq : q ∈ Icc 0 (2*min s t))
    (hW : R*W ≤ 2*min s t-q) :
    Admissible R L 1 vertical ∧ vertical ∈ competitors R L ∧
    IsLeast (perLength R L s t k q W '' competitors R L) (π*R*W) ∧
    IsMinOn (perLength R L s t k q W) (competitors R L) vertical ∧
    ∀ (w : ℝ) (d : Director), |w| < 1 → Admissible R L w d →
      π*R*W < perLength R L s t k q W d :=
  axial_minimum (h.calculus hr hl) hr hl hs ht hk hq hW

end Nematic.SignedTilt
