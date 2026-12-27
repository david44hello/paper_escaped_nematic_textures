-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Minimizers

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff Interval

namespace Nematic.Sharpness.Slab

/-! The one-dimensional transverse problem in Step 3.1, per unit plate
area. Absolute continuity and a square-integrable derivative describe H¹
on the finite interval. Both plate values are included in the Robin cost. -/

def mode (d k x : ℝ) := Real.cos (k * (x - d/2))

private def logSlope (d k x : ℝ) := -k * Real.tan (k * (x - d/2))

variable {d k : ℝ} {u : ℝ → ℝ}

private theorem phase_deriv (d k x : ℝ) :
    HasDerivAt (fun t => k * (t - d/2)) k x := by
  simpa using ((hasDerivAt_id' x).sub_const (d/2)).const_mul k

theorem mode_deriv (d k x : ℝ) :
    deriv (mode d k) x = -Real.sin (k * (x - d/2)) * k :=
  (phase_deriv d k x).cos.deriv

theorem mode_ode (d k x : ℝ) :
    HasDerivAt (deriv (mode d k)) (-(k^2) * mode d k x) x := by
  simp only [funext (mode_deriv d k)]
  convert ((phase_deriv d k x).sin.neg.mul_const k) using 1
  unfold mode
  ring

theorem mode_H1 (d k : ℝ) : H1 d (mode d k) := by
  constructor
  · apply ContDiffOn.absolutelyContinuousOnInterval
    unfold mode
    fun_prop
  · apply Continuous.intervalIntegrable
    simp only [mode_deriv]
    fun_prop

theorem mode_mass (hd : 0 < d) (k : ℝ) : 0 < mass d (mode d k) := by
  apply intervalIntegral.integral_pos hd
  · unfold mode
    fun_prop
  · exact fun _ _ => sq_nonneg _
  · exact ⟨d/2, ⟨by linarith, by linarith⟩, by simp [mode]⟩

/-- Exact flux identity for the ground-state trial. -/
theorem mode_flux (d k : ℝ) :
    cost d (mode d k) - k^2 * mass d (mode d k) =
    deriv (mode d k) d * mode d k d - deriv (mode d k) 0 * mode d k 0 := by
  let v := mode d k
  have hv : ∀ x, HasDerivAt (fun t => deriv v t * v t)
      (deriv v x ^ 2 - k ^ 2 * v x ^ 2) x := by
    intro x
    have h := (phase_deriv d k x).cos
    have h' : HasDerivAt v (deriv v x) x := by rw [show v = mode d k from rfl, mode_deriv]; exact h
    convert (mode_ode d k x).mul h' using 1
    dsimp [v]
    ring
  have hi := (mode_H1 d k).2
  have hm : IntervalIntegrable (fun x => k^2 * v x ^ 2) volume 0 d := by
    apply Continuous.intervalIntegrable
    unfold v mode
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hv x) (hi.sub hm)
  rw [intervalIntegral.integral_sub hi hm, intervalIntegral.integral_const_mul] at he
  exact he

private theorem phase_cos (hd : 0 < d) (hk : 0 < k) (hkd : k < π/d)
    {x : ℝ} (hx : x ∈ uIcc 0 d) : Real.cos (k * (x - d/2)) ≠ 0 := by
  rw [uIcc_of_le hd.le] at hx
  have hp := (lt_div_iff₀ hd).mp hkd
  exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩).ne'

private theorem slope_deriv (hd : 0 < d) (hk : 0 < k) (hkd : k < π/d)
    {x : ℝ} (hx : x ∈ uIcc 0 d) :
    HasDerivAt (logSlope d k) (-(k^2) - logSlope d k x ^ 2) x := by
  have h := phase_cos hd hk hkd hx
  convert ((Real.hasDerivAt_tan h).comp x (phase_deriv d k x)).const_mul (-k) using 1
  · rfl
  unfold logSlope
  rw [one_div, ← Real.inv_one_add_tan_sq h, inv_inv]
  ring

/-- Complete the square against the logarithmic derivative of a positive
cosine. Keeping k strictly below π/d avoids singular boundary terms. -/
theorem ground_bound (hd : 0 < d) (hk : 0 < k) (hkd : k < π/d) (hu : H1 d u) :
    k^2 * mass d u ≤ cost d u + k * Real.tan (k*d/2) * plates u d := by
  let q := logSlope d k
  have hq : AbsolutelyContinuousOnInterval q 0 d := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    intro x hx
    have ht : ContDiffAt ℝ 1 Real.tan (k * (x - d/2)) :=
      Real.contDiffAt_tan.mpr (phase_cos hd hk hkd hx)
    have hh : ContDiffAt ℝ 1 (fun t => k * (t - d/2)) x := by fun_prop
    exact ((contDiffAt_const (c := -k)).mul (ht.comp x hh)).contDiffWithinAt
  let g := fun x => q x * (u x * u x)
  have hg : AbsolutelyContinuousOnInterval g 0 d := hq.mul (hu.1.mul hu.1)
  have hm : IntervalIntegrable (fun x => k^2 * u x ^ 2) volume 0 d :=
    (continuousOn_const.mul (hu.1.continuousOn.pow 2)).intervalIntegrable
  have he : (∫ x in (0:ℝ)..d, deriv g x) ≤
      ∫ x in (0:ℝ)..d, deriv u x ^ 2 - k^2 * u x ^ 2 := by
    apply intervalIntegral.integral_mono_ae_restrict hd.le hg.intervalIntegrable_deriv (hu.2.sub hm)
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hu.1.ae_differentiableAt]
      with x hx hux
    have hx' : x ∈ uIcc 0 d := by rwa [uIcc_of_le hd.le]
    have hf := (hux hx').hasDerivAt
    have hq' : HasDerivAt q (-(k^2) - q x ^ 2) x := slope_deriv hd hk hkd hx'
    have hder : deriv g x = (-(k^2) - q x ^ 2) * (u x * u x) +
        q x * (deriv u x * u x + u x * deriv u x) :=
      (hq'.mul (hf.mul hf)).deriv
    simp only [hder]
    nlinarith only [sq_nonneg (deriv u x - q x * u x)]
  rw [hg.integral_deriv_eq_sub, intervalIntegral.integral_sub hu.2 hm,
    intervalIntegral.integral_const_mul] at he
  have h0 : q 0 = k * Real.tan (k*d/2) := by
    simp [q, logSlope, mul_div_assoc]
  have h1 : q d = -k * Real.tan (k*d/2) := by
    simp [q, logSlope, show k * (d - d/2) = k*d/2 by ring]
  dsimp only [g] at he
  rw [h0, h1] at he
  unfold mass cost plates
  linarith

theorem dirichlet_bound (hd : 0 < d) (hu : H1 d u) (h0 : u 0 = 0) (h1 : u d = 0) :
    (π/d)^2 * mass d u ≤ cost d u := by
  have hp : 0 < π/d := div_pos Real.pi_pos hd
  have hc : Continuous (fun k : ℝ => k^2 * mass d u) := by fun_prop
  have ht : Tendsto (fun k : ℝ => k^2 * mass d u) (𝓝[<] (π/d)) (𝓝 ((π/d)^2 * mass d u)) :=
    hc.continuousWithinAt
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hp)] with k hkd hk
  simpa [plates, h0, h1] using ground_bound hd hk hkd hu

theorem dirichlet_ground (hd : 0 < d) : IsLeast (dirichlet d) (π^2 / d^2) := by
  rw [← div_pow]
  let v := mode d (π/d)
  have h0 : v 0 = 0 := by
    rw [show v = mode d (π/d) from rfl, mode,
      show π/d * (0 - d/2) = -(π/2) by field_simp; ring, Real.cos_neg, Real.cos_pi_div_two]
  have h1 : v d = 0 := by
    rw [show v = mode d (π/d) from rfl, mode,
      show π/d * (d - d/2) = π/2 by field_simp; ring, Real.cos_pi_div_two]
  constructor
  · have he : cost d v - (π/d)^2 * mass d v = deriv v d * v d - deriv v 0 * v 0 :=
      mode_flux _ _
    rw [h0, h1, mul_zero, mul_zero, sub_zero] at he
    exact ⟨v, mode_H1 _ _, mode_mass hd _, h0, h1,
      (eq_div_iff (mode_mass hd _).ne').mpr (sub_eq_zero.mp he).symm⟩
  · rintro _ ⟨u, hu, hm, h0, h1, rfl⟩
    exact (le_div_iff₀ hm).mpr (dirichlet_bound hd hu h0 h1)

theorem robin_ground {α β : ℝ} (hd : 0 < d) (ha : α ∈ Ioo 0 (π/2))
    (he : α * Real.tan α = β*d/2) : IsLeast (robin d β) (4*α^2 / d^2) := by
  let k := 2*α/d
  have hk : 0 < k := div_pos (mul_pos (by norm_num) ha.1) hd
  have hkd : k < π/d := (div_lt_div_iff_of_pos_right hd).mpr (by linarith [ha.2])
  have hka : k*d/2 = α := by unfold k; field_simp
  have hβ : k * Real.tan α = β := by
    apply mul_right_cancel₀ hd.ne'
    unfold k
    field_simp
    linarith
  have hcos : Real.cos α ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩).ne'
  have hsin : Real.sin α * k = β * Real.cos α := by
    rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_eq_iff hcos] at hβ
    rwa [mul_comm]
  rw [show 4*α^2/d^2 = k^2 by unfold k; ring]
  constructor
  · have hf := mode_flux d k
    have h0 : k * (0 - d/2) = -α := by linarith
    have h1 : k * (d - d/2) = α := by linarith
    simp only [mode_deriv, mode, h0, h1, Real.sin_neg, Real.cos_neg, neg_neg] at hf
    refine ⟨mode d k, mode_H1 d k, mode_mass hd k, (eq_div_iff (mode_mass hd k).ne').mpr ?_⟩
    simp only [plates, mode, h0, h1, Real.cos_neg]
    linear_combination -hf + 2 * Real.cos α * hsin
  · rintro _ ⟨u, hu, hm, rfl⟩
    apply (le_div_iff₀ hm).mpr
    have h := ground_bound hd hk hkd hu
    rwa [hka, hβ] at h

/-- Use the continuous equation after multiplication by cos α, so no
endpoint value of tan at π/2 enters the existence argument. -/
theorem robin_root {t : ℝ} (ht : 0 < t) :
    ∃! α, α ∈ Ioo 0 (π/2) ∧ α * Real.tan α = t := by
  let F := fun x => x * Real.sin x - t * Real.cos x
  have hf : Continuous F := by unfold F; fun_prop
  have hz : 0 ∈ Ioo (F 0) (F (π/2)) := by
    simp [F, ht, Real.pi_pos]
  obtain ⟨α, ha, he⟩ := intermediate_value_Ioo (by positivity : (0:ℝ) ≤ π/2)
    hf.continuousOn hz
  have hcos : Real.cos α ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩).ne'
  have he' : α * Real.tan α = t := by
    rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_eq_iff hcos]
    exact sub_eq_zero.mp he
  refine ⟨α, ⟨ha, he'⟩, ?_⟩
  rintro b ⟨hb, hb'⟩
  have hm : StrictMonoOn (fun x => x * Real.tan x) (Ioo 0 (π/2)) := by
    intro x hx y hy hxy
    have ht' := Real.strictMonoOn_tan ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
      ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩ hxy
    exact (mul_lt_mul_of_pos_right hxy (Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2)).trans
      (mul_lt_mul_of_pos_left ht' hy.1)
  exact hm.injOn hb ha (hb'.trans he'.symm)

/-- Step 3.1 for the transverse interval of width d. This computes the
two infima with attainment, without postulating an eigenfunction on an
infinite three-dimensional slab. -/
theorem slab_spectrum {K W : ℝ} (hd : 0 < d) (hk : 0 < K) (hw : 0 < W) :
    sInf (dirichlet d) = π^2 / d^2 ∧
    ∃ α ∈ Ioo 0 (π/2), α * Real.tan α = W*d/(2*K) ∧
      sInf (robin d (W/K)) = 4*α^2 / d^2 := by
  obtain ⟨α, ⟨ha, he⟩, _⟩ := robin_root (by positivity : 0 < W*d/(2*K))
  refine ⟨(dirichlet_ground hd).csInf_eq, α, ha, he, ?_⟩
  have he' : α * Real.tan α = (W/K)*d/2 := by rw [he]; ring
  exact (robin_ground hd ha he').csInf_eq

end Nematic.Sharpness.Slab
