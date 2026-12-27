-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Dipole

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

theorem cap_average_limit (m b : ℝ) (hm : 0 < m) :
    Tendsto (fun u => 2 * cap m b u / (1-u^2)) (𝓝[<] 1) (𝓝 m) := by
  have hcont_w : Continuous (weightW m b) := by
    unfold weightW
    exact Real.continuous_sqrt.comp
      (continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_pow 2))))
  have hw1 : weightW m b 1 = m := by
    unfold weightW
    have h : m * (b + (m - b) * (1 : ℝ) ^ 2) = m ^ 2 := by ring
    rw [h, Real.sqrt_sq hm.le]
  have hcap1 : cap m b 1 = 0 := intervalIntegral.integral_same
  have hderiv : HasDerivAt (cap m b) (-m) 1 := by
    have h : HasDerivAt (fun u => ∫ t in u..1, weightW m b t) (-weightW m b 1) 1 :=
      intervalIntegral.integral_hasDerivAt_left
        hcont_w.continuousOn.intervalIntegrable
        (by
          apply StronglyMeasurable.stronglyMeasurableAtFilter
          exact hcont_w.stronglyMeasurable)
        hcont_w.continuousAt
    rw [hw1] at h
    exact h
  have hslope : Tendsto (slope (cap m b) 1) (𝓝[<] 1) (𝓝 (-m)) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono (1 : ℝ) (fun _ hu => ne_of_lt hu))
  have hfac : Tendsto (fun u : ℝ => (-2 : ℝ) / (1 + u)) (𝓝[<] 1) (𝓝 (-1 : ℝ)) := by
    have hcont : ContinuousAt (fun u : ℝ => (-2 : ℝ) / (1 + u)) 1 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (by change (1 : ℝ) + 1 ≠ 0; norm_num)
    have hval : (-2 : ℝ) / (1 + (1 : ℝ)) = -1 := by norm_num
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun u => ((-2 : ℝ) / (1 + u)) * slope (cap m b) 1 u) (𝓝[<] 1) (𝓝 m) := by
    have h := hfac.mul hslope
    have hmul : (-1 : ℝ) * (-m) = m := by ring
    rwa [hmul] at h
  have hev : ∀ᶠ u in 𝓝[<] (1 : ℝ),
      ((-2 : ℝ) / (1 + u)) * slope (cap m b) 1 u = 2 * cap m b u / (1 - u ^ 2) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      self_mem_nhdsWithin] with u hu0 hu1
    have hu0' : (0 : ℝ) < u := hu0
    have hu1' : u < 1 := hu1
    have hsub : u - 1 ≠ 0 := by linarith
    have hadd : 1 + u ≠ 0 := by linarith
    have h1u : 1 - u ^ 2 ≠ 0 := by
      have hfac1 : 1 - u ^ 2 = -(1 + u) * (u - 1) := by ring
      rw [hfac1]
      exact mul_ne_zero (neg_ne_zero.mpr hadd) hsub
    rw [slope_def_field, hcap1, sub_zero, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hadd hsub) h1u]
    ring
  exact hprod.congr' hev

theorem cap_cost_lower (m b u : ℝ) (hm : 0 < m) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) :
    m * (1-u^2) ≤ 2 * cap m b u := by
  have hcont_w : Continuous (weightW m b) := by
    unfold weightW
    exact Real.continuous_sqrt.comp
      (continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_pow 2))))
  have hmono : ∫ t in u..1, m * t ≤ ∫ t in u..1, weightW m b t := by
    refine intervalIntegral.integral_mono_on hu.2
      (continuous_const.mul continuous_id).continuousOn.intervalIntegrable
      hcont_w.continuousOn.intervalIntegrable ?_
    intro t ht
    have ht0 : 0 ≤ t := le_trans hu.1 ht.1
    have ht1 : t ≤ 1 := ht.2
    have hsq : (m * t) ^ 2 ≤ m * (b + (m - b) * t ^ 2) := by
      have h1 : 0 ≤ 1 - t ^ 2 := by
        have hfac1 : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
        rw [hfac1]
        exact mul_nonneg (by linarith) (by linarith)
      have hdiff : m * (b + (m - b) * t ^ 2) - (m * t) ^ 2 = (m * b) * (1 - t ^ 2) := by ring
      have hprod : 0 ≤ (m * b) * (1 - t ^ 2) := mul_nonneg (mul_nonneg hm.le hb.le) h1
      linarith
    calc m * t = Real.sqrt ((m * t) ^ 2) := (Real.sqrt_sq (mul_nonneg hm.le ht0)).symm
      _ ≤ weightW m b t := Real.sqrt_le_sqrt hsq
  have hint : ∫ t in u..1, m * t = m * (1 - u ^ 2) / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  unfold cap
  linarith

end Nematic
