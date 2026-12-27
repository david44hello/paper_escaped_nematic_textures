-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SphereMeasure
public import Nematic.Anchoring

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology RealInnerProductSpace

namespace Nematic.Sphere

/-! Section 8. The alternating square and the cost of choosing a matching
separately in each fiber. Here m = K_min and b = K₃. -/

theorem matchings (σ : Matching) : σ = Equiv.refl Bool ∨ σ = Equiv.boolNot := by
  have hne : σ false ≠ σ true := σ.injective.ne (by decide)
  cases h₀ : σ false <;> cases h₁ : σ true
  · exact (hne (h₀.trans h₁.symm)).elim
  · left; ext i; cases i <;> assumption
  · right; ext i; cases i <;> assumption
  · exact (hne (h₀.trans h₁.symm)).elim

theorem horizontal (c : Space → ℝ) (hc : ∀ v, c (-v) = c v) :
    cost c (Equiv.refl Bool) = 2 * c (axis 0) := by
  rw [cost, Fintype.sum_bool]
  change c (axis 1 - (axis 0 + axis 1)) + c (axis 0 - 0) = _
  rw [show axis 1 - (axis 0 + axis 1) = -axis 0 by abel, hc, sub_zero, two_mul]

theorem vertical (c : Space → ℝ) (hc : ∀ v, c (-v) = c v) :
    cost c Equiv.boolNot = 2 * c (axis 1) := by
  rw [cost, Fintype.sum_bool]
  change c (axis 0 - (axis 0 + axis 1)) + c (axis 1 - 0) = _
  rw [show axis 0 - (axis 0 + axis 1) = -axis 1 by abel, hc, sub_zero, two_mul]

theorem minimum (c : Space → ℝ) (hc : ∀ v, c (-v) = c v) :
    (⨅ σ : Matching, cost c σ) = 2 * min (c (axis 0)) (c (axis 1)) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), ← horizontal c hc, ← vertical c hc]
  have hb : BddBelow (range (cost c)) := (finite_range _).bddBelow
  refine le_antisymm (le_min (ciInf_le hb _) (ciInf_le hb _)) (le_ciInf fun σ => ?_)
  rcases matchings σ with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem length_eq (σ : Matching) : cost (fun v => ‖v‖) σ = 2 := by
  rcases matchings σ with rfl | rfl
  · rw [horizontal _ norm_neg]; simp [axis]
  · rw [vertical _ norm_neg]; simp [axis]

theorem Lmin_eq : Lmin = 2 := by simp [Lmin, length_eq]

theorem gamma_neg (m b : ℝ) (p : Point) (v : Space) :
    gamma m b p (-v) = gamma m b p v := by simp [gamma, inner_neg_right]

theorem gamma_axis (m b : ℝ) (p : Point) (i : Fin 3) :
    gamma m b p (axis i) = weightW m b (coord i p) := by
  simp [gamma, axis, EuclideanSpace.inner_single_right, weightW, coord]
  congr 1
  ring

theorem horizontal_cost (m b : ℝ) (p : Point) :
    cost (gamma m b p) (Equiv.refl Bool) = 2 * weightW m b (coord 0 p) := by
  rw [horizontal _ (gamma_neg m b p), gamma_axis]

theorem vertical_cost (m b : ℝ) (p : Point) :
    cost (gamma m b p) Equiv.boolNot = 2 * weightW m b (coord 1 p) := by
  rw [vertical _ (gamma_neg m b p), gamma_axis]

def fiberMin (m b : ℝ) (p : Point) := ⨅ σ : Matching, cost (gamma m b p) σ

theorem fiberMin_eq (m b : ℝ) (p : Point) :
    fiberMin m b p = 2 * min (weightW m b (coord 0 p)) (weightW m b (coord 1 p)) := by
  rw [fiberMin, minimum _ (gamma_neg m b p), gamma_axis, gamma_axis]

/-- Archimedes' integration formula gives the fixed-axis cost with the same
normalization as the paper's effective constant. -/
theorem integral_weight (m b : ℝ) :
    (∫ p, weightW m b (coord 0 p) ∂area) = 4 * π * keff m b := by
  rw [integral_coord (weight_continuous _ _), keff_half]
  ring

theorem integral_weight_y (m b : ℝ) :
    (∫ p, weightW m b (coord 1 p) ∂area) = ∫ p, weightW m b (coord 0 p) ∂area :=
  integral_act (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.swap (0 : Fin 3) 1)) (f := fun p => weightW m b (coord 0 p))
      ((weight_continuous m b).comp (continuous_coord 0))

theorem cost_integral (m b : ℝ) (σ : Matching) :
    (∫ p, cost (gamma m b p) σ ∂area) = 4 * π * keff m b * Lmin := by
  rw [Lmin_eq]
  rcases matchings σ with rfl | rfl
  · simp_rw [horizontal_cost, integral_const_mul, integral_weight]
    ring
  · simp_rw [vertical_cost, integral_const_mul, integral_weight_y, integral_weight]
    ring

/-- Joint continuity also holds at b = 0. -/
theorem continuous_fiberMin (m : ℝ) : Continuous (fiberMin m).uncurry := by
  change Continuous (fun z : ℝ × Point => fiberMin m z.1 z.2)
  simp only [fiberMin_eq, weightW]
  fun_prop

/-- Dominated convergence on the compact sphere. On each compact b-interval
the continuous integrand has a common constant bound. -/
theorem continuous_integral_fiberMin (m : ℝ) :
    Continuous (fun b => ∫ p, fiberMin m b p ∂area) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := area) (continuous_fiberMin m)
      (isCompact_univ (X := Point))

theorem weight_zero {m : ℝ} (hm : 0 ≤ m) (u : ℝ) : weightW m 0 u = m * |u| := by
  unfold weightW
  rw [show m * (0 + (m - 0) * u^2) = (m * u)^2 by ring,
    Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hm]

theorem keff_zero {m : ℝ} (hm : 0 ≤ m) : keff m 0 = m / 2 := by
  have h : (∫ u in (0:ℝ)..1, weightW m 0 u) = ∫ u in (0:ℝ)..1, m * u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    rw [weight_zero hm, abs_of_nonneg hu.1]
  rw [keff, h, intervalIntegral.integral_const_mul, integral_id]
  ring

theorem integral_abs : (∫ p, |coord 0 p| ∂area) = 2 * π := by
  have h := integral_weight 1 0
  simp_rw [weight_zero zero_le_one, one_mul, keff_zero zero_le_one] at h
  linarith

theorem denominator_pos {m b : ℝ} (hm : 0 < m) (hb : 0 ≤ b) :
    0 < 4 * π * keff m b * Lmin := by
  have hk : 0 < keff m b := by
    rcases hb.eq_or_lt with rfl | h
    · rw [keff_zero hm.le]; positivity
    · exact keff_positive _ _ hm h
  rw [Lmin_eq]
  positivity

theorem integral_fiberMin_zero {m : ℝ} (hm : 0 < m) :
    (∫ p, fiberMin m 0 p ∂area) = (2 - √2) * (4 * π * keff m 0 * Lmin) := by
  have h := (div_eq_iff integral_abs_pos.ne').mp abs_ratio
  rw [integral_abs] at h
  simp_rw [fiberMin_eq, weight_zero hm.le, ← mul_min_of_nonneg _ _ hm.le,
    integral_const_mul, h, keff_zero hm.le, Lmin_eq]
  ring

/-- Section 8, alternating unit square. This compares the integral of the
fiberwise minimum with the fixed-matching value. The energy infimum remains open. -/
theorem ratio_limit (m : ℝ) (hm : 0 < m) :
    Tendsto (fun b => (∫ p, fiberMin m b p ∂area) / (4 * π * keff m b * Lmin))
      (𝓝[>] 0) (𝓝 (2 - √2)) := by
  have hnum : Tendsto (fun b => ∫ p, fiberMin m b p ∂area) (𝓝[>] 0)
      (𝓝 (∫ p, fiberMin m 0 p ∂area)) :=
    (continuous_integral_fiberMin m).continuousWithinAt
  have hden : Tendsto (fun b => 4 * π * keff m b * Lmin) (𝓝[>] 0)
      (𝓝 (4 * π * keff m 0 * Lmin)) := by
    rw [keff_zero hm.le]
    exact (tendsto_const_nhds.mul (keff_soft m hm)).mul tendsto_const_nhds
  have hne := (denominator_pos hm (le_refl 0)).ne'
  have h := hnum.div hden hne
  rw [integral_fiberMin_zero hm, mul_div_cancel_right₀ _ hne] at h
  exact h

/-- The exact loss from minimizing before integration is the integrated
absolute difference of the two unit-edge weights. -/
theorem loss_eq (m b : ℝ) :
    4 * π * keff m b * Lmin - (∫ p, fiberMin m b p ∂area) =
      ∫ p, |weightW m b (coord 0 p) - weightW m b (coord 1 p)| ∂area := by
  let X (p : Point) := weightW m b (coord 0 p)
  let Y (p : Point) := weightW m b (coord 1 p)
  have hx : Continuous X := (weight_continuous m b).comp (continuous_coord 0)
  have hy : Continuous Y := (weight_continuous m b).comp (continuous_coord 1)
  have hxy : (∫ p, Y p ∂area) = ∫ p, X p ∂area := integral_weight_y m b
  have heq (p : Point) : fiberMin m b p = X p + Y p - |X p - Y p| := by
    rw [fiberMin_eq]
    change 2 * min (X p) (Y p) = _
    rcases le_total (X p) (Y p) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [heq]
  rw [integral_sub (integrable (by fun_prop)) (integrable (by fun_prop)),
    integral_add (integrable hx) (integrable hy), hxy, Lmin_eq]
  unfold X Y
  rw [integral_weight]
  ring

/-- For anisotropic constants even one axis witnesses different matching costs.
Continuity makes the integrated loss strictly positive. -/
theorem strict_gap {m b : ℝ} (hm : 0 < m) (hb : 0 ≤ b) (hne : b ≠ m) :
    (∫ p, fiberMin m b p ∂area) < 4 * π * keff m b * Lmin := by
  rw [← sub_pos, loss_eq]
  let p : Point := ⟨axis 0, mem_sphere_zero_iff_norm.mpr (by simp [axis])⟩
  have hx : coord 0 p = 1 := by simp [p, axis, coord]
  have hy : coord 1 p = 0 := by simp [p, axis, coord]
  have hw : weightW m b (coord 0 p) ≠ weightW m b (coord 1 p) := by
    rw [hx, hy, weightW, weightW, one_pow, mul_one, add_sub_cancel, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero, Ne, Real.sqrt_inj (by positivity) (by positivity)]
    exact fun h => hne (mul_left_cancel₀ hm.ne' h.symm)
  have hc := (((weight_continuous m b).comp (continuous_coord 0)).sub
    ((weight_continuous m b).comp (continuous_coord 1))).abs
  exact integral_pos_of_integrable_nonneg_ne_zero hc (integrable hc)
    (fun _ => abs_nonneg _) (x := p) (abs_ne_zero.mpr (sub_ne_zero.mpr hw))

/-- In particular, no single matching minimizes the cost almost everywhere. -/
theorem no_fixed_matching {m b : ℝ} (hm : 0 < m) (hb : 0 ≤ b) (hne : b ≠ m)
    (σ : Matching) : ¬ ∀ᵐ p ∂area, fiberMin m b p = cost (gamma m b p) σ := by
  intro h
  exact (strict_gap hm hb hne).ne ((integral_congr_ae h).trans (cost_integral m b σ))

/-- Choosing a single matching after computing both integrals. -/
theorem min_integral (m b : ℝ) :
    (⨅ σ : Matching, ∫ p, cost (gamma m b p) σ ∂area) = 4 * π * keff m b * Lmin := by
  simp [cost_integral]

/-- The two orders of minimization and integration in the slicing argument. -/
theorem fiber_ratio_limit (m : ℝ) (hm : 0 < m) :
    Tendsto (fun b => (∫ p, ⨅ σ : Matching, cost (gamma m b p) σ ∂area) /
      (⨅ σ : Matching, ∫ p, cost (gamma m b p) σ ∂area)) (𝓝[>] 0) (𝓝 (2 - √2)) := by
  simp_rw [min_integral]
  exact ratio_limit m hm

end Nematic.Sphere
