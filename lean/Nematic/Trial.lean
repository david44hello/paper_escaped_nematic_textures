-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Definitions

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

theorem sine_mass_limit {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf : AEStronglyMeasurable f μ) (h2 : Integrable (fun x => (f x)^2) μ) :
    Tendsto (fun t : ℝ => (∫ x, Real.sin (t*f x)^2 ∂μ) / t^2) (𝓝[>] 0)
      (𝓝 (∫ x, (f x)^2 ∂μ)) := by
  simp_rw [← MeasureTheory.integral_div]
  have h_meas : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x => Real.sin (t * f x) ^ 2 / t ^ 2) μ := by
    refine Eventually.of_forall fun t => ?_
    have h1 : Continuous (fun y : ℝ => t * y) :=
      Continuous.mul continuous_const continuous_id
    have hsin : Continuous (fun y : ℝ => Real.sin (t * y)) :=
      Real.continuous_sin.comp h1
    have hsq : Continuous (fun y : ℝ => Real.sin (t * y) * Real.sin (t * y)) :=
      Continuous.mul hsin hsin
    have hdiv : Continuous (fun y : ℝ => Real.sin (t * y) * Real.sin (t * y) * (t * t)⁻¹) :=
      Continuous.mul hsq continuous_const
    have h2c : Continuous (fun y : ℝ => Real.sin (t * y) ^ 2 / t ^ 2) := by
      simp only [sq, div_eq_mul_inv]
      exact hdiv
    exact h2c.comp_aestronglyMeasurable hf
  have h_bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ,
      ‖Real.sin (t * f x) ^ 2 / t ^ 2‖ ≤ (f x) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have hsin : |Real.sin (t * f x)| ≤ |t * f x| := Real.abs_sin_le_abs
    have hsq : |Real.sin (t * f x)| ^ 2 ≤ |t * f x| ^ 2 := by
      nlinarith [abs_nonneg (Real.sin (t * f x))]
    rw [sq_abs, sq_abs] at hsq
    calc Real.sin (t * f x) ^ 2 ≤ (t * f x) ^ 2 := hsq
      _ = (f x) ^ 2 * t ^ 2 := by ring
  have hpos : ∀ c : ℝ, 0 < c →
      Tendsto (fun t : ℝ => Real.sin (t * c) / t) (𝓝[>] 0) (𝓝 c) := by
    intro c hc
    have hlow : Tendsto (fun t : ℝ => c - t ^ 2 * (c ^ 3 / 6)) (𝓝[>] 0) (𝓝 c) := by
      have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hc1 : Tendsto (fun _ : ℝ => c) (𝓝[>] (0 : ℝ)) (𝓝 c) := tendsto_const_nhds
      have hc2 : Tendsto (fun _ : ℝ => c ^ 3 / 6) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ 3 / 6)) :=
        tendsto_const_nhds
      have h : Tendsto (fun t : ℝ => c - t ^ 2 * (c ^ 3 / 6)) (𝓝[>] 0)
          (𝓝 (c - 0 ^ 2 * (c ^ 3 / 6))) :=
        (hc1.sub ((ht0.pow 2).mul hc2)).congr fun t => by simp
      simpa using h
    have hhigh : Tendsto (fun _ : ℝ => c) (𝓝[>] 0) (𝓝 c) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht1
      have ht : 0 < t := ht1
      have htc_pos : 0 < t * c := mul_pos ht hc
      have hgt : t * c - (t * c) ^ 3 / 6 < Real.sin (t * c) :=
        Real.sin_gt_sub_cube htc_pos
      have halg : (c - t ^ 2 * (c ^ 3 / 6)) * t = t * c - (t * c) ^ 3 / 6 := by ring
      rw [le_div_iff₀ ht]
      linarith
    · filter_upwards [self_mem_nhdsWithin] with t ht1
      have ht : 0 < t := ht1
      have htc_pos : 0 < t * c := mul_pos ht hc
      have habs : |Real.sin (t * c)| ≤ |t * c| := Real.abs_sin_le_abs
      rw [abs_of_pos htc_pos] at habs
      have hle : Real.sin (t * c) ≤ t * c := (le_abs_self _).trans habs
      rw [div_le_iff₀ ht]
      calc Real.sin (t * c) ≤ t * c := hle
        _ = c * t := mul_comm t c
  have h_lim : ∀ᵐ x ∂μ,
      Tendsto (fun t : ℝ => Real.sin (t * f x) ^ 2 / t ^ 2) (𝓝[>] 0) (𝓝 ((f x) ^ 2)) := by
    refine Eventually.of_forall fun x => ?_
    have h1 : Tendsto (fun t : ℝ => Real.sin (t * f x) / t) (𝓝[>] 0) (𝓝 (f x)) := by
      rcases lt_trichotomy (f x) 0 with hlt | heq | hgt
      · have hneg : Tendsto (fun t : ℝ => Real.sin (t * f x) / t) (𝓝[>] 0) (𝓝 (-(-f x))) :=
          (hpos (-f x) (neg_pos.mpr hlt)).neg.congr fun t => by
            simp [mul_neg, Real.sin_neg, neg_div]
        simpa using hneg
      · simp only [heq, mul_zero, Real.sin_zero, zero_div]
        exact tendsto_const_nhds
      · exact hpos (f x) hgt
    exact (h1.pow 2).congr fun t => div_pow (Real.sin (t * f x)) t 2
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x => (f x) ^ 2)
  all_goals assumption

end Nematic
