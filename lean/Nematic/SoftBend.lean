-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Definitions

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

private lemma continuous_weightW (m b : ℝ) : Continuous (weightW m b) := by
  unfold weightW
  exact Real.continuous_sqrt.comp
    (continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_pow 2))))

private lemma weightW_neg (m b u : ℝ) : weightW m b (-u) = weightW m b u := by
  unfold weightW
  rw [neg_sq]

private lemma integral_linear (m c : ℝ) :
    ∫ u in (0:ℝ)..1, (m * u + c) = m / 2 + c := by
  have hderiv : ∀ x ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun u : ℝ => (m / 2) * (u * u) + c * u) (m * x + c) x := by
    intro x _
    have hsq : HasDerivAt (fun u : ℝ => (m / 2) * (u * u)) ((m / 2) * (1 * x + x * 1)) x :=
      ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (m / 2)
    have hlin : HasDerivAt (fun u : ℝ => c * u) (c * 1) x :=
      (hasDerivAt_id x).const_mul c
    convert hsq.add hlin using 1
    ring
  have hint : IntervalIntegrable (fun u : ℝ => m * u + c) volume 0 1 :=
    ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma weightW_ge_mul {m b u : ℝ} (hm : 0 ≤ m) (hb : 0 ≤ b) (hu : u ∈ Icc (0:ℝ) 1) :
    m * u ≤ weightW m b u := by
  unfold weightW
  have hmu : 0 ≤ m * u := mul_nonneg hm hu.1
  have hu1 : 0 ≤ 1 - u ^ 2 := by
    have hfac : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
    rw [hfac]
    exact mul_nonneg (by linarith [hu.2]) (by linarith [hu.1])
  have hsq : (m * u) ^ 2 ≤ m * (b + (m - b) * u ^ 2) := by
    have hdiff : m * (b + (m - b) * u ^ 2) - (m * u) ^ 2 = m * b * (1 - u ^ 2) := by ring
    have hnonneg : 0 ≤ m * b * (1 - u ^ 2) := mul_nonneg (mul_nonneg hm hb) hu1
    linarith
  calc m * u
      = Real.sqrt ((m * u) ^ 2) := (Real.sqrt_sq hmu).symm
    _ ≤ Real.sqrt (m * (b + (m - b) * u ^ 2)) := Real.sqrt_le_sqrt hsq

private lemma weightW_le_mul_add_sqrt {m b u : ℝ} (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hu : u ∈ Icc (0:ℝ) 1) :
    weightW m b u ≤ m * u + Real.sqrt (m * b) := by
  unfold weightW
  have hmb : 0 ≤ m * b := mul_nonneg hm hb
  have hmu : 0 ≤ m * u := mul_nonneg hm hu.1
  have hR : 0 ≤ m * u + Real.sqrt (m * b) := add_nonneg hmu (Real.sqrt_nonneg (m * b))
  have hsq : m * (b + (m - b) * u ^ 2) ≤ (m * u + Real.sqrt (m * b)) ^ 2 := by
    have h1 : (m * u + Real.sqrt (m * b)) ^ 2 =
        (m * u) ^ 2 + 2 * (m * u) * Real.sqrt (m * b) + Real.sqrt (m * b) ^ 2 := by ring
    rw [h1, Real.sq_sqrt hmb]
    have h2 : (m * u) ^ 2 + 2 * (m * u) * Real.sqrt (m * b) + m * b -
        m * (b + (m - b) * u ^ 2) =
        2 * (m * u) * Real.sqrt (m * b) + (m * b) * u ^ 2 := by ring
    have h3 : 0 ≤ 2 * (m * u) * Real.sqrt (m * b) :=
      mul_nonneg (mul_nonneg (by norm_num) hmu) (Real.sqrt_nonneg (m * b))
    have h4 : 0 ≤ (m * b) * u ^ 2 := mul_nonneg hmb (sq_nonneg u)
    linarith
  calc Real.sqrt (m * (b + (m - b) * u ^ 2))
      ≤ Real.sqrt ((m * u + Real.sqrt (m * b)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = m * u + Real.sqrt (m * b) := Real.sqrt_sq hR

private lemma keff_ge_half (m b : ℝ) (hm : 0 ≤ m) (hb : 0 ≤ b) :
    m / 2 ≤ keff m b := by
  unfold keff
  have hlin : ∫ u in (0:ℝ)..1, (m * u + 0) = m / 2 + 0 := integral_linear m 0
  rw [add_zero] at hlin
  rw [← hlin]
  refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_
  · exact ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable 0 1
  · exact (continuous_weightW m b).intervalIntegrable 0 1
  · intro u hu
    rw [add_zero]
    exact weightW_ge_mul hm hb hu

private lemma keff_le_half_add_sqrt (m b : ℝ) (hm : 0 ≤ m) (hb : 0 ≤ b) :
    keff m b ≤ m / 2 + Real.sqrt (m * b) := by
  unfold keff
  rw [← integral_linear m (Real.sqrt (m * b))]
  refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_
  · exact (continuous_weightW m b).intervalIntegrable 0 1
  · exact ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable 0 1
  · intro u hu
    exact weightW_le_mul_add_sqrt hm hb hu

theorem keff_soft (m : ℝ) (hm : 0 < m) :
    Tendsto (keff m) (𝓝[>] 0) (𝓝 (m/2)) := by
  have hlo : (fun _ : ℝ => m / 2) ≤ᶠ[𝓝[>] 0] keff m :=
    eventually_of_mem self_mem_nhdsWithin fun b hb =>
      keff_ge_half m b hm.le (mem_Ioi.mp hb).le
  have hhi : keff m ≤ᶠ[𝓝[>] 0] (fun b : ℝ => m / 2 + Real.sqrt (m * b)) :=
    eventually_of_mem self_mem_nhdsWithin fun b hb =>
      keff_le_half_add_sqrt m b hm.le (mem_Ioi.mp hb).le
  have hupper : Tendsto (fun b : ℝ => m / 2 + Real.sqrt (m * b)) (𝓝[>] 0) (𝓝 (m / 2)) := by
    have hc : Continuous (fun b : ℝ => m / 2 + Real.sqrt (m * b)) :=
      continuous_const.add (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
    have hc0 : ContinuousAt (fun b : ℝ => m / 2 + Real.sqrt (m * b)) 0 := hc.continuousAt
    have ht : Tendsto (fun b : ℝ => m / 2 + Real.sqrt (m * b)) (𝓝[>] 0)
        (𝓝 (m / 2 + Real.sqrt (m * 0))) :=
      hc0.tendsto.mono_left nhdsWithin_le_nhds
    rw [mul_zero, Real.sqrt_zero, add_zero] at ht
    exact ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hlo hhi

theorem keff_half (m b : ℝ) :
    keff m b = (1/2) * ∫ u in (-1:ℝ)..1, weightW m b u := by
  unfold keff
  have hsplit : (∫ u in (-1:ℝ)..0, weightW m b u) + (∫ u in (0:ℝ)..1, weightW m b u) =
      ∫ u in (-1:ℝ)..1, weightW m b u :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_weightW m b).intervalIntegrable (-1) 0)
      ((continuous_weightW m b).intervalIntegrable 0 1)
  have hneg : (∫ u in (-1:ℝ)..0, weightW m b u) = ∫ u in (0:ℝ)..1, weightW m b u := by
    have h1 : (∫ u in (0:ℝ)..1, weightW m b (-u)) = ∫ u in (-1:ℝ)..0, weightW m b u := by
      rw [intervalIntegral.integral_comp_neg, neg_zero]
    simp_rw [weightW_neg] at h1
    exact h1.symm
  linarith

end Nematic
