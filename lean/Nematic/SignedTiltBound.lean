-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SignedTiltDegree
public import Nematic.Cylinder

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology

namespace Nematic.SignedTilt

open Cylinder RelativeDegree Flux

/-- Evenness of the weight makes the opposite cap complementary. -/
theorem cap_neg (m k w : ℝ) : cap m k (-w) = 2*keff m k - cap m k w := by
  have he : (∫ t in w..1, weightW m k t) = ∫ t in (-1:ℝ)..(-w), weightW m k t := by
    calc
      _ = ∫ t in w..1, weightW m k (-t) := by simp only [weight_even]
      _ = _ := by rw [intervalIntegral.integral_comp_neg]
  have hc := weight_continuous m k
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-1) (-w)) (hc.intervalIntegrable (-w) 1)
  unfold cap
  linarith only [keff_half m k, hi, he]

/-- For a southern latitude, changing the reference cap sends the degree
integer n to -1-n and reverses the calibration sign. -/
theorem select_sign (m k w : ℝ) (hw : w ∈ Icc (-1:ℝ) 1) (n : ℤ) :
    ∃ ε : ℝ, (ε=1 ∨ ε= -1) ∧ cap m k |w| ≤ ε*(cap m k w + 2*n*keff m k) := by
  rcases le_or_gt 0 w with hp | hn
  · rw [abs_of_nonneg hp]
    exact Cylinder.select_sign m k w ⟨hp, hw.2⟩ n
  rw [abs_of_neg hn]
  have hneg : -w ∈ Icc (0:ℝ) 1 := ⟨neg_nonneg.mpr hn.le, by linarith [hw.1]⟩
  obtain ⟨ε, he, hε⟩ := Cylinder.select_sign m k (-w) hneg (-1-n)
  refine ⟨-ε, ?_, ?_⟩
  · rcases he with rfl | rfl <;> simp
  · refine hε.trans_eq ?_
    rw [cap_neg]
    push_cast
    ring

/-- No charge gives a single degree integer, hence one sign for the whole cylinder. -/
theorem axial_bound (d : Director) (R L w m k q : ℝ) (hr : 0 < R) (hl : 0 < L)
    (hw : w ∈ Icc (-1:ℝ) 1) (hdeg : SliceDegree R L w d)
    (hn : NoCharge R L d) (hc : WeakConstancy L)
    (hf : Integrable (d.ax zAxis) (cyl R L)) :
    ∃ ε : ℝ, (ε=1 ∨ ε= -1) ∧
    (Integrable (fun x => density m k q ε (d.u zAxis x)*d.ax zAxis x) (cyl R L) →
      L*(2*π*cap m k |w| + π*(m-q)*(1-w^2)) ≤
      ∫ x, density m k q ε (d.u zAxis x)*d.ax zAxis x ∂cyl R L) := by
  obtain ⟨n, hd⟩ := same_cover hl hdeg (flux_constant hr d hn hf hc)
  obtain ⟨ε, he, hε⟩ := SignedTilt.select_sign m k w hw n
  refine ⟨ε, he, fun hi => ?_⟩
  rw [slicing R L _ hi]
  change _ ≤ ∫ z, sliceFlux R d (density m k q ε) z ∂dz L
  rw [integral_congr_ae (hd.mono (fun z hz => axial_slice hz m k q ε)), integral_dz L _ hl]
  have hp := mul_le_mul_of_nonneg_left hε (show 0 ≤ 2*π by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith only [hp]) hl.le

variable {D : Body} {d : Director} {R L s t k q w W : ℝ}

/-- Elastic estimate at a signed latitude, also allowing matched end fluxes. -/
theorem capillary_lower (hD : D.μ = cyl R L) (hd : d.H1 D)
    (hj : FiniteJet D.μ d.jet) (hr : 0 < R) (hl : 0 < L)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hw : w ∈ Icc (-1:ℝ) 1)
    (hdeg : SliceDegree R L w d) (hn : NoCharge R L d)
    (hg : PeriodicGreen R L d ∨ ∃ lo hi, EndGreen R L d lo hi ∧ matchEnds R (min s t) k q lo hi) :
    2*π*cap (min s t) k |w| + π*(min s t-q)*(1-w^2) ≤ d.elastic D s t k q / L := by
  have hf := control_axis hd hj
  obtain ⟨ε, he, hε⟩ := SignedTilt.axial_bound d R L w (min s t) k q hr hl hw hdeg hn
    (weak_constancy L hl) (hD ▸ hf)
  have hi := axial_integrable hd hf _ (density_cont (min s t) k q ε)
  obtain ⟨hT,h0⟩ := transverse_zero (lt_min hs ht) hk he hg
  rw [← hD] at hT h0 hε
  have h := integrate_calibration D d zAxis zAxis_unit s t k q ε hs ht hk he hj hT hi
  rw [h0, zero_add] at h
  exact (le_div_iff₀' hl).mpr ((hε hi).trans h)

/-- The lateral energy depends only on the square of the signed height. -/
theorem surface_value (hl : 0 < L) (hw : w ∈ Icc (-1:ℝ) 1) (ht : WallTrace R L w 1 0 d) :
    surface R L W d = π*R*W*w^2*L := by
  -- Only the two horizontal trace components occur in the surface integral.
  let a : Director := {d with tr := fun x => ![d.tr x 0, d.tr x 1, |d.tr x 2|]}
  have ht' : WallTrace R L |w| 1 0 a := by
    filter_upwards [ht] with z hz
    filter_upwards [hz] with p hp
    simp [a, hp, latitude, sq_abs]
  have he := Cylinder.surface_value (W := W) hl ⟨abs_nonneg w, abs_le.mpr hw⟩ ht'
  rw [sq_abs] at he
  exact he

/-- The physical elastic lower bound. At either pole the right comparison
is nonnegativity by the Ericksen inequalities, without a cap construction. -/
theorem elastic_lower (calcD : Calculus R L) (hr : 0 < R) (hl : 0 < L)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hq : q ∈ Icc 0 (2*min s t))
    (hw : w ∈ Icc (-1:ℝ) 1) (h : Tilted R L w d) :
    2*π*cap (min s t) k |w| + π*(min s t-q)*(1-w^2) ≤
      d.elastic (body R L) s t k q / L := by
  rcases (abs_le.mpr hw).eq_or_lt with he | he
  · rw [← sq_abs w, he]
    simpa [cap] using div_nonneg (positive_of_ericksen h.finite hk hq) hl.le
  · have hdeg := SignedTilt.slice_degree calcD.slicing calcD.gluing hr hl
      (abs_lt.mp he).1 (abs_lt.mp he).2 (by norm_num : (1:ℝ)^2+0^2=1) h.sobolev h.wall
    have hg := periodic_green h.sobolev (body_volume R L) h.periodic h.wall
      calcD.chain calcD.periodic
    exact SignedTilt.capillary_lower (body_volume R L) h.sobolev h.finite hr hl hs ht hk hw hdeg
      h.bulk (Or.inl hg)

/-- Fixed-height estimate with the Rapini–Papoular surface term. -/
theorem weak_bound (calcD : Calculus R L) (hr : 0 < R) (hl : 0 < L)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hq : q ∈ Icc 0 (2*min s t))
    (hw : w ∈ Icc (-1:ℝ) 1) (h : Tilted R L w d) :
    wallCost (min s t) k q (R*W) |w| ≤ perLength R L s t k q W d := by
  unfold perLength wallCost
  rw [SignedTilt.surface_value hl hw h.wall, add_div, mul_div_cancel_right₀ _ hl.ne', sq_abs,
    ← mul_assoc π R W]
  exact add_le_add_left (elastic_lower calcD hr hl hs ht hk hq hw h) _

end Nematic.SignedTilt
