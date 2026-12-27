-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Dipole

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

theorem keff_of_lt (m b : ℝ) (hb : 0 < b) (hm : b < m) :
    keff m b = 1/2 * √m * (√m + b / √(m-b) * Real.arsinh (√((m-b)/b))) := by
  have hmb : 0 < m - b := sub_pos.mpr hm
  have hm0 : 0 < m := hb.trans hm
  let F : ℝ → ℝ := fun x =>
    √m / 2 * (x * √(b + (m - b) * x ^ 2) + b / √(m - b) * Real.arsinh (√((m - b) / b) * x))
  have hF : ∀ x : ℝ, HasDerivAt F (weightW m b x) x := by
    intro x
    have hq : 0 < b + (m - b) * x ^ 2 := by positivity
    have hsq : √(b + (m - b) * x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    have hsq2 : √(b + (m - b) * x ^ 2) ^ 2 = b + (m - b) * x ^ 2 := Real.sq_sqrt hq.le
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun y : ℝ => b + (m - b) * y ^ 2) ((m - b) * (2 * x)) x :=
      (h1.const_mul (m - b)).const_add b
    have h3 : HasDerivAt (fun y : ℝ => √(b + (m - b) * y ^ 2))
        ((m - b) * x / √(b + (m - b) * x ^ 2)) x := by
      refine (h2.sqrt hq.ne').congr_deriv ?_
      field_simp <;> ring
    have hA : HasDerivAt (fun y : ℝ => y * √(b + (m - b) * y ^ 2))
        ((b + 2 * (m - b) * x ^ 2) / √(b + (m - b) * x ^ 2)) x := by
      refine ((hasDerivAt_id' x).mul h3).congr_deriv ?_
      rw [eq_div_iff hsq]
      trans √(b + (m - b) * x ^ 2) ^ 2 +
          (m - b) * x ^ 2 * (√(b + (m - b) * x ^ 2) / √(b + (m - b) * x ^ 2))
      · ring
      · rw [hsq2, div_self hsq]
        ring
    have hsqrt_arsinh : √(1 + (√((m - b) / b) * x) ^ 2) = √(b + (m - b) * x ^ 2) / √b := by
      have harg : 1 + (√((m - b) / b) * x) ^ 2 = (b + (m - b) * x ^ 2) / b := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hmb.le hb.le)]
        field_simp <;> ring
      rw [harg, Real.sqrt_div hq.le b]
    have hcx : HasDerivAt (fun y : ℝ => √((m - b) / b) * y) (√((m - b) / b) * 1) x :=
      (hasDerivAt_id' x).const_mul (√((m - b) / b))
    have hB : HasDerivAt (fun y : ℝ => b / √(m - b) * Real.arsinh (√((m - b) / b) * y))
        (b / √(b + (m - b) * x ^ 2)) x := by
      refine (((Real.hasDerivAt_arsinh (√((m - b) / b) * x)).comp x hcx).const_mul
        (b / √(m - b))).congr_deriv ?_
      have hsb : 0 < √b := Real.sqrt_pos.mpr hb
      have hsmb : 0 < √(m - b) := Real.sqrt_pos.mpr hmb
      rw [hsqrt_arsinh, Real.sqrt_div hmb.le b]
      field_simp <;> ring
    refine ((hA.add hB).const_mul (√m / 2)).congr_deriv ?_
    change _ = √(m * (b + (m - b) * x ^ 2))
    rw [Real.sqrt_mul hm0.le (b + (m - b) * x ^ 2)]
    have hsum : (b + 2 * (m - b) * x ^ 2) / √(b + (m - b) * x ^ 2) +
        b / √(b + (m - b) * x ^ 2) = 2 * √(b + (m - b) * x ^ 2) := by
      rw [← add_div, div_eq_iff hsq]
      calc
        b + 2 * (m - b) * x ^ 2 + b = 2 * (b + (m - b) * x ^ 2) := by ring
        _ = 2 * √(b + (m - b) * x ^ 2) ^ 2 := by rw [hsq2]
        _ = 2 * √(b + (m - b) * x ^ 2) * √(b + (m - b) * x ^ 2) := by ring
    rw [hsum]
    ring
  have hcont : Continuous (weightW m b) := by
    change Continuous (fun u : ℝ => √(m * (b + (m - b) * u ^ 2)))
    exact Real.continuous_sqrt.comp (continuous_const.mul
      (continuous_const.add (continuous_const.mul (continuous_pow 2))))
  have hint : IntervalIntegrable (weightW m b) volume 0 1 := hcont.intervalIntegrable 0 1
  have hftc : keff m b = F 1 - F 0 := by
    change ∫ u in (0 : ℝ)..1, weightW m b u = F 1 - F 0
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hint
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [zero_mul, mul_zero, Real.arsinh_zero]
    ring
  have hF1 : F 1 = 1 / 2 * √m * (√m + b / √(m - b) * Real.arsinh (√((m - b) / b))) := by
    dsimp only [F]
    have h1 : b + (m - b) * (1 : ℝ) ^ 2 = m := by ring
    rw [h1, one_mul, mul_one]
    ring
  rw [hftc, hF1, hF0, sub_zero]

end Nematic
