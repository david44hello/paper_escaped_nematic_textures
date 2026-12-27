-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Geometry

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

def lower (δ : ℝ) := 7/8 * δ^2
def upper (δ : ℝ) := 9/8 * δ
def width (δ : ℝ) := -Real.log δ
def shell (L δ : ℝ) := ∫ r in lower δ..upper δ,
  (2*π*L*r + 4*π*r^2)/(r^2*|Real.log (δ^2)|^2)

variable {L δ : ℝ}

lemma radii (h : 0 < δ) (h' : δ < 1) :
    0 < lower δ ∧ lower δ ≤ upper δ ∧ 0 < width δ := by
  unfold lower upper width
  exact ⟨by positivity, by nlinarith, neg_pos.mpr (Real.log_neg h h')⟩

lemma width_eq (h : 0 < δ) : Real.log (δ / δ^2) = width δ := by
  rw [Real.log_div h.ne' (by positivity), Real.log_pow]
  unfold width
  norm_num
  ring

/-- Exact Steiner shell integral, with ε = δ². -/
theorem shell_eq (L : ℝ) (h : 0 < δ) (h' : δ < 1) :
    shell L δ = (2*π*L*(Real.log (9/7) + width δ) + 4*π*(upper δ - lower δ)) /
      (4 * width δ ^ 2) := by
  obtain ⟨ha, hab, _⟩ := radii h h'
  have hz : 0 ∉ uIcc (lower δ) (upper δ) := by
    rw [uIcc_of_le hab]
    exact fun hx => ha.not_ge hx.1
  have hi : IntervalIntegrable (fun r : ℝ => r⁻¹) volume (lower δ) (upper δ) :=
    (continuousOn_id.inv₀ (fun _ hx he => hz (he ▸ hx))).intervalIntegrable
  have he : Real.log (upper δ / lower δ) = Real.log (9/7) + width δ := by
    rw [show upper δ / lower δ = 9/7 * (δ / δ^2) by unfold upper lower; ring,
      Real.log_mul (by norm_num) (by positivity), width_eq h]
  unfold shell
  calc
    _ = ∫ r in lower δ..upper δ, (2*π*L*r⁻¹ + 4*π) / |Real.log (δ^2)|^2 := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hn : r ≠ 0 := fun e => hz (e ▸ hr)
      dsimp
      rw [← div_div, show (2*π*L*r + 4*π*r^2)/r^2 = 2*π*L*r⁻¹+4*π by
        field_simp]
    _ = _ := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_inv hz, he, intervalIntegral.integral_const,
        smul_eq_mul, sq_abs, Real.log_pow]
      unfold width
      push_cast
      ring

theorem shell_bound (hL : 0 ≤ L) (h : 0 < δ) (h' : δ < 1/4) :
    shell L δ ≤ π*L/width δ + (9*π/8)*δ/width δ^2 := by
  have hu : δ < 1 := by linarith
  have hw := (radii h hu).2.2
  have hc : Real.log (9/7) ≤ width δ := by
    rw [← width_eq h]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [shell_eq L h hu]
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*π*L by positivity)
  unfold upper lower
  field_simp
  nlinarith [show 0 ≤ π * δ^2 by positivity]

theorem width_tendsto : Tendsto width (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

theorem shell_tendsto (L : ℝ) : Tendsto (shell L) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hw := width_tendsto
  have hw2 := hw.atTop_mul_atTop₀ hw
  have hs : Tendsto (fun δ => (2*π*L*Real.log (9/7) + 4*π*(upper δ - lower δ))/4)
      (𝓝[>] 0) (𝓝 ((2*π*L*Real.log (9/7) + 4*π*(upper 0 - lower 0))/4)) := by
    unfold upper lower
    exact (show Continuous (fun δ : ℝ => (2*π*L*Real.log (9/7) +
      4*π*(9/8*δ - 7/8*δ^2))/4) by fun_prop).continuousAt.mono_left nhdsWithin_le_nhds
  have he := (hw.const_div_atTop (π*L/2)).add (hs.div_atTop hw2)
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds zero_lt_one)] with δ hd hu
  have hp := (radii hd hu).2.2
  rw [shell_eq L hd hu]
  field_simp
  ring
end Nematic.Tubes
