-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapeWeak

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.Escape

variable {m b R L : ℝ} {twist : Bool} {u : ℝ → ℝ}

open Real

/-- Half-length of a transverse chord. -/
def spanR (R t : ℝ) := √(R^2-t^2)

theorem spanR_wall (R θ : ℝ) : spanR R (R*sin θ) = |R*cos θ| := by
  have he : R^2-(R*sin θ)^2 = (R*cos θ)^2 := by
    linear_combination -R^2 * sin_sq_add_cos_sq θ
  rw [spanR, he, sqrt_sq_eq_abs]

private theorem cos_period (R : ℝ) (f : ℝ → ℝ → ℝ) :
    Function.Periodic (fun θ => f (R*cos θ) (R*sin θ) * (R*cos θ)) (2*π) := by
  intro θ
  simp

/-- Project the two semicircles onto the y-axis, retaining the orientation. -/
theorem circle_cos (hR : 0 < R) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    (∫ θ in (0:ℝ)..2*π, f (R*cos θ) (R*sin θ) * (R*cos θ)) =
      ∫ t in -R..R, f (spanR R t) t - f (-spanR R t) t := by
  let a := -(π/2)
  let b := π/2
  let c := π + π/2
  let p := fun θ => R * sin θ
  let v := fun θ => R * cos θ
  let g := fun θ => f (v θ) (p θ) * v θ
  have hp (θ) : HasDerivAt p (v θ) θ := (hasDerivAt_sin θ).const_mul R
  have hv : Continuous v := by unfold v; fun_prop
  have hc : Continuous g := (hf.comp (hv.prodMk (show Continuous p by unfold p; fun_prop))).mul hv
  have hw : Continuous (spanR R) := by unfold spanR; fun_prop
  have hplus : Continuous (fun t => f (spanR R t) t) := hf.comp (hw.prodMk continuous_id)
  have hminus : Continuous (fun t => f (-spanR R t) t) := hf.comp (hw.neg.prodMk continuous_id)
  have ht := (cos_period R f).intervalIntegral_add_eq 0 a
  rw [zero_add, show a + 2*π = c by unfold a c; ring] at ht
  change (∫ θ in (0:ℝ)..2*π, g θ) = ∫ θ in a..c, g θ at ht
  have ha : p a = -R := by simp [p, a]
  have hb : p b = R := by simp [p, b]
  have hc' : p c = -R := by simp [p, c, sin_add]
  have hp1 : (∫ θ in a..b, g θ) = ∫ t in -R..R, f (spanR R t) t := by
    have hh := intervalIntegral.integral_comp_mul_deriv (a := a) (b := b)
      (fun θ _ => hp θ) hv.continuousOn hplus
    rw [ha, hb] at hh
    rw [← hh]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (show a ≤ b by unfold a b; linarith [pi_pos])] at hθ
    have hpos := mul_nonneg hR.le (cos_nonneg_of_mem_Icc hθ)
    simp [g, p, v, spanR_wall, abs_of_nonneg hpos]
  have hp2 : (∫ θ in b..c, g θ) = ∫ t in R..-R, f (-spanR R t) t := by
    have hh := intervalIntegral.integral_comp_mul_deriv (a := b) (b := c)
      (fun θ _ => hp θ) hv.continuousOn hminus
    rw [hb, hc'] at hh
    rw [← hh]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (show b ≤ c by unfold b c; linarith [pi_pos])] at hθ
    have hneg := mul_nonpos_of_nonneg_of_nonpos hR.le
      (cos_nonpos_of_pi_div_two_le_of_le hθ.1 hθ.2)
    simp [g, p, v, spanR_wall, abs_of_nonpos hneg]
  change (∫ θ in (0:ℝ)..2*π, g θ) = _
  rw [ht, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a b)
    (hc.intervalIntegrable b c), hp1, hp2, intervalIntegral.integral_symm (-R) R,
    intervalIntegral.integral_sub (hplus.intervalIntegrable _ _) (hminus.intervalIntegrable _ _)]
  ring

theorem circle_sin (hR : 0 < R) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    (∫ θ in (0:ℝ)..2*π, f (R*cos θ) (R*sin θ) * (R*sin θ)) =
      ∫ t in -R..R, f t (spanR R t) - f t (-spanR R t) := by
  let g := fun a b => f b a
  let G := fun θ => g (R*cos θ) (R*sin θ) * (R*cos θ)
  have he : (fun θ => f (R*cos θ) (R*sin θ) * (R*sin θ)) = fun θ => G (π/2 - θ) := by
    ext θ
    simp [G, g, cos_sub, sin_sub]
  have hp := (cos_period R g).intervalIntegral_add_eq (π/2 - 2*π) 0
  rw [sub_add_cancel, zero_add] at hp
  change (∫ θ in π/2 - 2*π..π/2, G θ) = ∫ θ in 0..2*π, G θ at hp
  rw [he, intervalIntegral.integral_comp_sub_left, sub_zero, hp]
  exact circle_cos hR g (hf.comp continuous_swap)

end Nematic.Escape
