-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Dipole

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

theorem keff_of_gt (m b : ℝ) (hm : 0 < m) (hb : m < b) :
    keff m b = 1/2 * √m * (√m + b / √(b-m) * Real.arcsin (√((b-m)/b))) := by
  have hb_pos : 0 < b := by linarith
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hbm_pos : 0 < b - m := by linarith
  have hsqrt_b_pos : 0 < √b := Real.sqrt_pos.mpr hb_pos
  have hsqrt_b_ne : √b ≠ 0 := hsqrt_b_pos.ne'
  have hsqrt_bm_pos : 0 < √(b - m) := Real.sqrt_pos.mpr hbm_pos
  have hsqrt_bm_ne : √(b - m) ≠ 0 := hsqrt_bm_pos.ne'
  have hfrac_nonneg : 0 ≤ (b - m) / b := div_nonneg hbm_pos.le hb_pos.le
  have hfrac_lt_one : (b - m) / b < 1 := (div_lt_one hb_pos).mpr (by linarith)
  have hk_nonneg : 0 ≤ √((b - m) / b) := Real.sqrt_nonneg _
  have hk_lt_one : √((b - m) / b) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hfrac_nonneg hfrac_lt_one
  have hk_eq : √((b - m) / b) = √(b - m) / √b := Real.sqrt_div hbm_pos.le b
  let F : ℝ → ℝ := fun x =>
    √m / 2 * (x * √(b + (m - b) * x ^ 2) + b / √(b - m) * Real.arcsin (√((b - m) / b) * x))
  have hF_deriv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (weightW m b x) x := by
    intro x hx
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hx_sq_le : x ^ 2 ≤ 1 := by nlinarith
    have hgx_pos : 0 < b + (m - b) * x ^ 2 := by
      have h1 : 0 ≤ (b - m) * (1 - x ^ 2) := mul_nonneg hbm_pos.le (sub_nonneg.mpr hx_sq_le)
      have h2 : b + (m - b) * x ^ 2 = m + (b - m) * (1 - x ^ 2) := by ring
      linarith
    have hsqrt_gx_pos : 0 < √(b + (m - b) * x ^ 2) := Real.sqrt_pos.mpr hgx_pos
    have hsqrt_gx_ne : √(b + (m - b) * x ^ 2) ≠ 0 := hsqrt_gx_pos.ne'
    have hkx_nonneg : 0 ≤ √((b - m) / b) * x := mul_nonneg hk_nonneg hx0
    have hkx_lt_one : √((b - m) / b) * x < 1 := by
      have h1 : √((b - m) / b) * x ≤ √((b - m) / b) * 1 :=
        mul_le_mul_of_nonneg_left hx1 hk_nonneg
      linarith
    have hkx_ne_neg1 : √((b - m) / b) * x ≠ -1 := by intro h; linarith
    have hkx_ne_1 : √((b - m) / b) * x ≠ 1 := by intro h; linarith
    have h1_sub : 1 - (√((b - m) / b) * x) ^ 2 = (b + (m - b) * x ^ 2) / b := by
      rw [mul_pow, Real.sq_sqrt hfrac_nonneg]
      first | field_simp; done | (field_simp; ring)
    have hsqrt_1_sub : √(1 - (√((b - m) / b) * x) ^ 2) = √(b + (m - b) * x ^ 2) / √b := by
      rw [h1_sub, Real.sqrt_div hgx_pos.le b]
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hg : HasDerivAt (fun t : ℝ => b + (m - b) * t ^ 2) ((m - b) * (2 * x)) x :=
      (hpow.const_mul (m - b)).const_add b
    have hsqrt_g : HasDerivAt (fun t : ℝ => √(b + (m - b) * t ^ 2))
        ((m - b) * x / √(b + (m - b) * x ^ 2)) x := by
      refine (hg.sqrt hgx_pos.ne').congr_deriv ?_
      first | field_simp; done | (field_simp; ring)
    have hterm1 : HasDerivAt (fun t : ℝ => t * √(b + (m - b) * t ^ 2))
        (√(b + (m - b) * x ^ 2) + (m - b) * x ^ 2 / √(b + (m - b) * x ^ 2)) x := by
      refine ((hasDerivAt_id x).mul hsqrt_g).congr_deriv ?_
      simp only [id_eq]
      ring
    have hlin : HasDerivAt (fun t : ℝ => √((b - m) / b) * t) (√((b - m) / b)) x := by
      simpa using (hasDerivAt_id x).const_mul (√((b - m) / b))
    have harcsin : HasDerivAt (fun t : ℝ => Real.arcsin (√((b - m) / b) * t))
        (√(b - m) / √(b + (m - b) * x ^ 2)) x := by
      refine ((Real.hasDerivAt_arcsin hkx_ne_neg1 hkx_ne_1).comp x hlin).congr_deriv ?_
      rw [hsqrt_1_sub, hk_eq]
      simp only [one_div, inv_div]
      first | field_simp; done | (field_simp; ring)
    have hterm2 : HasDerivAt (fun t : ℝ => b / √(b - m) * Real.arcsin (√((b - m) / b) * t))
        (b / √(b + (m - b) * x ^ 2)) x := by
      refine (harcsin.const_mul (b / √(b - m))).congr_deriv ?_
      first | field_simp; done | (field_simp; ring)
    refine ((hterm1.add hterm2).const_mul (√m / 2)).congr_deriv ?_
    unfold weightW
    rw [Real.sqrt_mul hm.le]
    have hsum : (m - b) * x ^ 2 / √(b + (m - b) * x ^ 2) + b / √(b + (m - b) * x ^ 2) =
        √(b + (m - b) * x ^ 2) := by
      rw [← add_div, div_eq_iff hsqrt_gx_ne]
      have hsq : √(b + (m - b) * x ^ 2) * √(b + (m - b) * x ^ 2) = b + (m - b) * x ^ 2 :=
        Real.mul_self_sqrt hgx_pos.le
      linarith
    rw [add_assoc, hsum]
    ring
  have hcont : Continuous (weightW m b) :=
    Real.continuous_sqrt.comp
      (continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_pow 2))))
  unfold keff
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable 0 1)]
  dsimp only [F]
  have h1 : b + (m - b) * (1 : ℝ) ^ 2 = m := by ring
  rw [h1]
  simp only [one_mul, mul_one, zero_mul, mul_zero, Real.arcsin_zero, add_zero, sub_zero]
  ring

end Nematic
