-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Definitions

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

theorem square_ratio {X : Type} [MeasurableSpace X] (μ : Measure X) (x y : X → ℝ)
    (hx : Integrable x μ) (hy : Integrable y μ)
    (rot : X → X) (hr : MeasurePreserving rot μ μ)
    (hrx : ∀ a, x (rot a) = (x a + y a) / √2)
    (hry : ∀ a, y (rot a) = (y a - x a) / √2)
    (hn : 0 < ∫ a, |x a| ∂μ) :
    (∫ a, min |x a| |y a| ∂μ) / (∫ a, |x a| ∂μ) = 2 - √2 := by
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_ne : √2 ≠ 0 := ne_of_gt hsqrt2_pos
  have hrot2 : ∀ a, x (rot (rot a)) = y a := by
    intro a
    rw [hrx (rot a), hrx a, hry a, ← add_div, div_div,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hadd : ∀ a, |x a + y a| = √2 * |x (rot a)| := by
    intro a
    have h1 : x a + y a = √2 * x (rot a) := by
      have h := (eq_div_iff hsqrt2_ne).mp (hrx a)
      rw [mul_comm] at h
      exact h.symm
    rw [h1, abs_mul, abs_of_pos hsqrt2_pos]
  have hsub : ∀ a, |y a - x a| = √2 * |y (rot a)| := by
    intro a
    have h1 : y a - x a = √2 * y (rot a) := by
      have h := (eq_div_iff hsqrt2_ne).mp (hry a)
      rw [mul_comm] at h
      exact h.symm
    rw [h1, abs_mul, abs_of_pos hsqrt2_pos]
  have abs_add_abs_sub_nonneg : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → |u + v| + |v - u| = 2 * max u v := by
    intro u v hu hv
    rw [abs_of_nonneg (add_nonneg hu hv)]
    rcases le_total u v with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right h]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left h]
      ring
  have two_mul_min_abs : ∀ u v : ℝ,
      2 * min |u| |v| = 2 * |u| + 2 * |v| - |u + v| - |v - u| := by
    intro u v
    have hsum : |u + v| + |v - u| = 2 * max |u| |v| := by
      rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
      · rw [abs_of_nonneg hu, abs_of_nonneg hv]
        exact abs_add_abs_sub_nonneg hu hv
      · have hv' : 0 ≤ -v := neg_nonneg.mpr hv
        have h1 : |u + v| = |-v - u| := by
          rw [← abs_neg (u + v)]; congr 1; ring
        have h2 : |v - u| = |u + -v| := by
          rw [← abs_neg (v - u)]; congr 1; ring
        rw [abs_of_nonneg hu, abs_of_nonpos hv, h1, h2, add_comm |-v - u| |u + -v|]
        exact abs_add_abs_sub_nonneg hu hv'
      · have hu' : 0 ≤ -u := neg_nonneg.mpr hu
        have h1 : |u + v| = |v - -u| := by congr 1; ring
        have h2 : |v - u| = |-u + v| := by congr 1; ring
        rw [abs_of_nonpos hu, abs_of_nonneg hv, h1, h2, add_comm |v - -u| |-u + v|]
        exact abs_add_abs_sub_nonneg hu' hv
      · have hu' : 0 ≤ -u := neg_nonneg.mpr hu
        have hv' : 0 ≤ -v := neg_nonneg.mpr hv
        have h1 : |u + v| = |-u + -v| := by
          rw [← abs_neg (u + v)]; congr 1; ring
        have h2 : |v - u| = |-v - -u| := by
          rw [← abs_neg (v - u)]; congr 1; ring
        rw [abs_of_nonpos hu, abs_of_nonpos hv, h1, h2]
        exact abs_add_abs_sub_nonneg hu' hv'
    have hmm : min |u| |v| + max |u| |v| = |u| + |v| := by
      rcases le_total |u| |v| with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, add_comm]
    linarith
  have integral_comp_mp : ∀ {f : X → X}, MeasurePreserving f μ μ →
      ∀ {g : X → ℝ}, Integrable g μ → ∫ a, g (f a) ∂μ = ∫ a, g a ∂μ := by
    intro f hf g hg
    have h1 : ∫ a, g a ∂(Measure.map f μ) = ∫ a, g (f a) ∂μ :=
      MeasureTheory.integral_map hf.measurable.aemeasurable
        (by rw [hf.map_eq]; exact hg.aestronglyMeasurable)
    rw [hf.map_eq] at h1
    exact h1.symm
  have hx_abs : Integrable (fun a => |x a|) μ := by
    simpa only [Real.norm_eq_abs] using hx.norm
  have hy_abs : Integrable (fun a => |y a|) μ := by
    simpa only [Real.norm_eq_abs] using hy.norm
  have hxy_add : Integrable (fun a => |x a + y a|) μ := by
    have h : Integrable (fun a => ‖x a + y a‖) μ := (hx.add hy).norm
    simpa only [Real.norm_eq_abs] using h
  have hxy_sub : Integrable (fun a => |y a - x a|) μ := by
    have h : Integrable (fun a => ‖y a - x a‖) μ := (hy.sub hx).norm
    simpa only [Real.norm_eq_abs] using h
  have h2x : Integrable (fun a => 2 * |x a|) μ := hx_abs.const_mul 2
  have h2y : Integrable (fun a => 2 * |y a|) μ := hy_abs.const_mul 2
  have h2xy : Integrable (fun a => 2 * |x a| + 2 * |y a|) μ := h2x.add h2y
  have h2xy_sub1 : Integrable (fun a => 2 * |x a| + 2 * |y a| - |x a + y a|) μ :=
    h2xy.sub hxy_add
  have hIy : ∫ a, |y a| ∂μ = ∫ a, |x a| ∂μ := by
    calc
      ∫ a, |y a| ∂μ = ∫ a, |x ((rot ∘ rot) a)| ∂μ := by
        congr 1; funext a; exact congrArg abs (hrot2 a).symm
      _ = ∫ a, |x a| ∂μ := integral_comp_mp (hr.comp hr) hx_abs
  have hIadd : ∫ a, |x a + y a| ∂μ = √2 * ∫ a, |x a| ∂μ := by
    calc
      ∫ a, |x a + y a| ∂μ = ∫ a, √2 * |x (rot a)| ∂μ := by
        congr 1; funext a; exact hadd a
      _ = √2 * ∫ a, |x (rot a)| ∂μ := by rw [integral_const_mul]
      _ = √2 * ∫ a, |x a| ∂μ := by rw [integral_comp_mp hr hx_abs]
  have hIsub : ∫ a, |y a - x a| ∂μ = √2 * ∫ a, |x a| ∂μ := by
    calc
      ∫ a, |y a - x a| ∂μ = ∫ a, √2 * |y (rot a)| ∂μ := by
        congr 1; funext a; exact hsub a
      _ = √2 * ∫ a, |y (rot a)| ∂μ := by rw [integral_const_mul]
      _ = √2 * ∫ a, |y a| ∂μ := by rw [integral_comp_mp hr hy_abs]
      _ = √2 * ∫ a, |x a| ∂μ := by rw [hIy]
  have h2min : 2 * ∫ a, min |x a| |y a| ∂μ =
      2 * (∫ a, |x a| ∂μ) + 2 * (∫ a, |y a| ∂μ) -
      (∫ a, |x a + y a| ∂μ) - ∫ a, |y a - x a| ∂μ := by
    calc
      2 * ∫ a, min |x a| |y a| ∂μ
          = ∫ a, 2 * min |x a| |y a| ∂μ := by rw [integral_const_mul]
      _ = ∫ a, (2 * |x a| + 2 * |y a| - |x a + y a| - |y a - x a|) ∂μ := by
            congr 1; funext a; exact two_mul_min_abs (x a) (y a)
      _ = (∫ a, (2 * |x a| + 2 * |y a| - |x a + y a|) ∂μ) - ∫ a, |y a - x a| ∂μ :=
            integral_sub h2xy_sub1 hxy_sub
      _ = (∫ a, (2 * |x a| + 2 * |y a|) ∂μ) - (∫ a, |x a + y a| ∂μ) - ∫ a, |y a - x a| ∂μ := by
            rw [integral_sub h2xy hxy_add]
      _ = (∫ a, 2 * |x a| ∂μ) + (∫ a, 2 * |y a| ∂μ) -
            (∫ a, |x a + y a| ∂μ) - ∫ a, |y a - x a| ∂μ := by
            rw [integral_add h2x h2y]
      _ = 2 * (∫ a, |x a| ∂μ) + 2 * (∫ a, |y a| ∂μ) -
            (∫ a, |x a + y a| ∂μ) - ∫ a, |y a - x a| ∂μ := by
            rw [integral_const_mul, integral_const_mul]
  rw [div_eq_iff (ne_of_gt hn)]
  rw [hIy, hIadd, hIsub] at h2min
  have hring : 2 * ((2 - √2) * ∫ a, |x a| ∂μ) =
      2 * (∫ a, |x a| ∂μ) + 2 * (∫ a, |x a| ∂μ) -
      √2 * (∫ a, |x a| ∂μ) - √2 * (∫ a, |x a| ∂μ) := by ring
  linarith

end Nematic
