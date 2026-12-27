-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.RelativeDegree

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Real Topology Matrix

namespace Nematic.SignedTilt

open Cylinder Flux RelativeDegree

/-! The northern equal-area disk extends past the equator. The exact
condition for positive gain on the closed disk is 0 < a R² < 2 when
R > 0. We keep the original orientation and the original signed trace
for the gluing formula, including when the north cap exceeds a hemisphere. -/

private theorem cap_gain_pos {R a : ℝ} (ha : 0 < a) (hb : a * R^2 < 2)
    {p : Plane} (hp : p ∈ Metric.closedBall 0 R) : 0 < gain a p := by
  have h : a * radiusSq p < 2 := by
    rw [radiusSq_eq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (mem_closedBall_zero_iff.mp hp) 2) ha.le).trans_lt hb
  exact Real.sqrt_pos.mpr (mul_pos ha (sub_pos.mpr h))

private theorem cap_gain_sq {R a : ℝ} (ha : 0 < a) (hb : a * R^2 < 2)
    {p : Plane} (hp : p ∈ Metric.closedBall 0 R) :
    gain a p ^ 2 = a * (2 - a * radiusSq p) :=
  Real.sq_sqrt (Real.sqrt_pos.mp (cap_gain_pos ha hb hp)).le

private theorem cap_regular {R a : ℝ} (ha : 0 < a) (hb : a * R^2 < 2)
    (c s : ℝ) (i : Fin 3) :
    Regular R (fun p => (north R a c s).n p i)
      (fun p => (north R a c s).dx p i) (fun p => (north R a c s).dy p i) := by
  have hc : ContinuousOn (slopeFactor a) (Metric.closedBall 0 R) :=
    continuousOn_const.div (gain_cont a).continuousOn (fun _ hp => (cap_gain_pos ha hb hp).ne')
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [north, spin] <;> fun_prop
  · fin_cases i <;> simp [north, spin] <;> fun_prop
  · fin_cases i <;> simp [north, spin] <;> fun_prop
  intro p hp v
  have hg := gain_deriv p v (cap_gain_pos ha hb (Metric.ball_subset_closedBall hp))
  have hx := hg.mul (line_deriv p v 0)
  have hy := hg.mul (line_deriv p v 1)
  simp only [line_zero] at hx hy
  fin_cases i
  · simp [north, spin]
    convert! (hx.const_mul c).sub (hy.const_mul s) using 1
    ring
  · simp [north, spin]
    convert! (hx.const_mul s).add (hy.const_mul c) using 1
    ring
  · simp [north, spin]
    convert! ((radiusSq_deriv p v).const_mul a).const_sub 1 using 1
    ring

private theorem cap_unit {R a c s : ℝ} (ha : 0 < a) (hb : a * R^2 < 2)
    (hcs : c^2 + s^2 = 1) {p : Plane} (hp : p ∈ Metric.closedBall 0 R) :
    (north R a c s).n p 0 ^ 2 + (north R a c s).n p 1 ^ 2 +
      (north R a c s).n p 2 ^ 2 = 1 := by
  simp only [north, spin_sq hcs]
  simp [spin]
  have hg := cap_gain_sq ha hb hp
  unfold radiusSq at *
  linear_combination (p 0^2 + p 1^2) * hg

private theorem cap_sobolev {R a c s : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : a * R^2 < 2)
    (hcs : c^2 + s^2 = 1) : (north R a c s).Sobolev R := by
  refine ⟨fun i => (cap_regular ha hb c s i).h1 hR, ?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) (s := disk R)
    measurableSet_ball] with p hp
  exact cap_unit ha hb hcs (Metric.ball_subset_closedBall hp)

/-- The boundary restriction, pointwise on the entire circle. -/
private theorem cap_trace {R a w : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hw : -1 < w) (h : a * R^2 = 1 - w) (c s : ℝ) :
    (north R a c s).tr = latitude w c s := by
  funext p
  have hr : radiusSq (rim R p) = R^2 := by rw [radiusSq_eq, rim_norm hR]
  have hp : rim R p ∈ Metric.closedBall 0 R := mem_closedBall_zero_iff.mpr (rim_norm hR p).le
  have hb : a * R^2 < 2 := by linarith
  have he : gain a (rim R p) * R = √(1-w^2) := by
    have hsq : (gain a (rim R p) * R)^2 = 1-w^2 := by
      rw [mul_pow, cap_gain_sq ha hb hp, hr, h, mul_right_comm a, h]
      ring
    rw [← hsq, Real.sqrt_sq (mul_nonneg (cap_gain_pos ha hb hp).le hR.le)]
  have hy (i : Fin 2) : gain a (rim R p) * rim R p i = √(1-w^2) * p.val i := by
    change gain a (rim R p) * (R * p.val i) = _
    rw [← mul_assoc, he]
  funext i
  fin_cases i <;> simp [north, latitude, spin, hy, hr, h] <;> ring

/-- Constant positive Jacobian for the equal-area comparison. -/
private theorem cap_jac {R a c s : ℝ} (ha : 0 < a) (hb : a * R^2 < 2)
    (hcs : c^2 + s^2 = 1) {p : Plane} (hp : p ∈ Metric.closedBall 0 R) :
    (north R a c s).jac p = 2*a := by
  have he : gain a p * slopeFactor a p = -(a^2) :=
    mul_div_cancel₀ _ (cap_gain_pos ha hb hp).ne'
  calc
    _ = (1 - a*radiusSq p) * (gain a p ^ 2 + gain a p*slopeFactor a p*radiusSq p) +
        2*a*gain a p ^ 2*radiusSq p := by
      simp only [DiskMap.jac, north, spin_det hcs]
      simp [dotProduct, Fin.sum_univ_three, cross_apply, radiusSq]
      ring
    _ = _ := by rw [he, cap_gain_sq ha hb hp]; ring

private theorem cap_pull {R a w c s : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hb : a * R^2 < 2) (h : a * R^2 = 1 - w) (hcs : c^2 + s^2 = 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (north R a c s).pull R (fun n => f (n 2)) = 2 * π * ∫ t in w..1, f t := by
  rw [← quadratic_integral hR h hf]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) (s := disk R)
    measurableSet_ball] with p hp
  rw [cap_jac ha hb hcs (Metric.ball_subset_closedBall hp), ← radiusSq_eq]
  rfl

/-- Subtract a northern cap with exactly the given trace. The closed degree
k is fixed before choosing the continuous test, so every weight gives the
same signed multiplicities k+1 and k. -/
theorem disk_degree (hd : GluedDegree) {R w c s : ℝ} (hR : 0 < R)
    (hw : -1 < w) (hw' : w < 1) (hcs : c^2 + s^2 = 1)
    {u : DiskMap} (hu : u.Sobolev R) (ht : u.tr =ᵐ[arc] latitude w c s) :
    ∃ k : ℤ, ∀ f : ℝ → ℝ, Continuous f →
      u.pull R (fun n => f (n 2)) =
        2*π*(((k+1 : ℤ) : ℝ)*(∫ t in w..1, f t) + (k:ℝ)*(∫ t in (-1:ℝ)..w, f t)) := by
  let a := (1-w) / R^2
  have ha : 0 < a := div_pos (sub_pos.mpr hw') (by positivity)
  have h : a * R^2 = 1 - w := div_mul_cancel₀ _ (by positivity)
  have hb : a * R^2 < 2 := by linarith
  have he : u.tr =ᵐ[arc] (north R a c s).tr := by
    rw [cap_trace hR ha hw h]
    exact ht
  obtain ⟨k, hk⟩ := hd R hR u (north R a c s) hu (cap_sobolev hR ha hb hcs) he
  refine ⟨k, fun f hf => ?_⟩
  have H := hk (fun n => f (n 2)) (hf.comp (continuous_apply 2))
  have harea : (∫ p : Sphere.Point, f (p.val.ofLp 2) ∂Sphere.area) =
      2 * π * ∫ t in (-1:ℝ)..1, f t := height_area hf
  rw [cap_pull hR ha hb h hcs hf, harea,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) w)
      (hf.intervalIntegrable w 1)] at H
  push_cast
  linarith only [H]

/-- Slice degree at any nonpolar signed latitude and fixed azimuthal phase. -/
theorem slice_degree (hs : TraceSlicing) (hg : GluedDegree)
    {R L w c s : ℝ} {d : Director} (hR : 0 < R) (hL : 0 < L)
    (hw : -1 < w) (hw' : w < 1) (hcs : c^2 + s^2 = 1)
    (hd : d.H1 (body R L)) (ht : WallTrace R L w c s d) : SliceDegree R L w d := by
  filter_upwards [slice_sobolev hs hR hL hd, ht] with z hz htr
  obtain ⟨k, hk⟩ := SignedTilt.disk_degree hg hR hw hw' hcs hz htr
  refine ⟨k+1, k, by omega, fun f hf => ?_⟩
  rw [← slice_pull]
  exact hk f hf

end Nematic.SignedTilt
