-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.FacePrimitive

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

/-! ## Scalar calibration functions in the Setting and Step 1.3

Here m is the minimum of the splay and twist constants, and k is the bend constant.
The fixed-interval integral gives the equatorial value without a quotient in u.
For analyticity we remove the powers of u in the integrated ODE by divided differences.
-/

variable {m k u : ℝ}

theorem PhiH_zero (m k : ℝ) : PhiH m k 0 = m := by
  simp [PhiH, shift]

theorem PhiH_odd (m k u : ℝ) : PhiH m k (-u) - m = -(PhiH m k u - m) := by
  simp [PhiH, Cylinder.shift_odd]

theorem PhiStar_even (m k u : ℝ) : PhiStar m k (-u) = PhiStar m k u := by
  simp [PhiStar, PhiMoment, neg_mul, weight_even]

theorem Phi_pStar (m k u : ℝ) : pStar m k u = PhiH m k u + u * PhiStar m k u := by
  unfold pStar PhiH shift PhiStar PhiMoment
  ring

theorem PhiStar_quotient (m k : ℝ) (hu : u ≠ 0) :
    (pStar m k u - PhiH m k u) / u = PhiStar m k u := by
  rw [Phi_pStar, add_sub_cancel_left, mul_div_cancel_left₀ _ hu]

theorem PhiMoment_zero (m k : ℝ) : PhiMoment m k 0 = 1 / 3 / weightW m k 0 := by
  simp only [PhiMoment, zero_mul, intervalIntegral.integral_div, integral_pow]
  norm_num

theorem PhiStar_zero (hm : 0 < m) (hk : 0 < k) :
    PhiStar m k 0 = √(m/k) * (m/3 + 2*k/3) := by
  rw [PhiStar, PhiMoment_zero, Real.sqrt_div hm.le]
  have hw : weightW m k 0 = √m * √k := by simp [weightW, Real.sqrt_mul hm.le]
  rw [hw]
  have h : 0 < √m := by positivity
  have h' : 0 < √k := by positivity
  field_simp
  rw [Real.sq_sqrt hm.le]
  ring

theorem PhiMoment_continuousOn (hm : 0 < m) (hk : 0 < k) :
    ContinuousOn (PhiMoment m k) (Icc (-1) 1) := by
  let C := fun x : ℝ => max (-1:ℝ) (min 1 x)
  have hc : Continuous C := by unfold C; fun_prop
  let F := fun u s : ℝ => s^2 / weightW m k (C (u*s))
  have hf : Continuous (Function.uncurry F) := by
    refine (continuous_snd.pow 2).div
      ((weight_continuous m k).comp (hc.comp (continuous_fst.mul continuous_snd))) ?_
    intro p
    exact (weight_positive hm hk ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩).ne'
  have hi : Continuous (fun u => ∫ s in (0:ℝ)..1, F u s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1
  refine hi.continuousOn.congr ?_
  intro u hu
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le zero_le_one] at hs
  have h1 : -1 ≤ u*s := by nlinarith [hu.1, hs.1, hs.2]
  have h2 : u*s ≤ 1 := by nlinarith [hu.2, hs.1, hs.2]
  simp [F, C, min_eq_right h2, max_eq_right h1]

theorem PhiStar_continuousOn (hm : 0 < m) (hk : 0 < k) :
    ContinuousOn (PhiStar m k) (Icc (-1) 1) :=
  (continuousOn_const.div (weight_continuous m k).continuousOn
    (fun _ hu => (weight_positive hm hk hu).ne')).sub
    (continuousOn_const.mul (PhiMoment_continuousOn hm hk))

theorem PhiH_continuousOn (hm : 0 < m) (hk : 0 < k) :
    ContinuousOn (PhiH m k) (Icc (-1) 1) :=
  continuousOn_const.add (Cylinder.shift_cont m k hm hk)

/-- The derivative is two-sided, also at the equator and at the two poles. -/
theorem PhiH_hasDerivAt (hm : 0 < m) (hk : 0 < k) (hu : u^2 ≤ 1) :
    HasDerivAt (PhiH m k) (2 * PhiStar m k u - rStar m k u) u := by
  suffices hd : HasDerivAt (shift m k) (2 * PhiStar m k u - rStar m k u) u from hd.const_add m
  by_cases hz : u = 0
  · subst u
    have hc : ContinuousAt (PhiMoment m k) 0 :=
      (PhiMoment_continuousOn hm hk).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    have he : 2 * PhiStar m k 0 - rStar m k 0 = 2*m*(m-k)*PhiMoment m k 0 := by
      unfold PhiStar rStar
      rw [PhiMoment_zero]
      ring
    rw [he, hasDerivAt_iff_tendsto_slope]
    have ht := (tendsto_const_nhds (x := 2*m*(m-k))).mul hc.tendsto
    apply (ht.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv' : v ≠ 0 := hv
    simp only [slope_def_field, shift, mul_zero, zero_mul, sub_zero, PhiMoment]
    field_simp
    simp only [mul_comm v]
  · have hd := (Cylinder.weighted_shift_deriv m k u hm hk hu).div (hasDerivAt_id' u) hz
    have he : shift m k = fun t => t * shift m k t / t := by
      funext t
      by_cases ht : t = 0
      · simp [ht, shift]
      field_simp
    rw [he]
    refine hd.congr_deriv ?_
    unfold shift PhiStar PhiMoment rStar
    field_simp
    ring

theorem Phi_two_mul (hm : 0 < m) (hk : 0 < k) (hu : u^2 ≤ 1) :
    2 * PhiStar m k u = deriv (PhiH m k) u + rStar m k u := by
  rw [(PhiH_hasDerivAt hm hk hu).deriv, sub_add_cancel]

theorem PhiH_ode (hm : 0 < m) (hk : 0 < k) (hu : u^2 ≤ 1) :
    HasDerivAt (fun x => x^2 * PhiH m k x)
      (2*u*pStar m k u - u^2*rStar m k u) u := by
  refine ((hasDerivAt_pow 2 u).mul (PhiH_hasDerivAt hm hk hu)).congr_deriv ?_
  rw [Phi_pStar]
  norm_num
  ring

theorem PhiH_ode_weight (hm : 0 < m) (hk : 0 < k) (hu : u^2 ≤ 1) :
    HasDerivAt (fun x => m*x^2 + x*weightW m k x)
      (2*u*pStar m k u - u^2*rStar m k u + m*k / weightW m k u) u := by
  have hd := ((hasDerivAt_pow 2 u).const_mul m).add
    ((hasDerivAt_id' u).mul (hasDerivAt_weightW hm hk hu))
  have ht := transverse_identity m k 0 u
  unfold transverseCoeff at ht
  have hr : m*k / weightW m k u = rStar m k u / 2 := by unfold rStar; ring
  rw [hr]
  refine hd.congr_deriv ?_
  norm_num
  linear_combination u * ht - optimal_calibration_integrand_identity m k u hm hk hu / 2

theorem PhiH_integrated_ode (hm : 0 < m) (hk : 0 < k) (hu : u^2 ≤ 1) :
    u^2 * PhiH m k u = ∫ t in (0:ℝ)..u, 2*t*pStar m k t - t^2*rStar m k t := by
  have h := Cylinder.boundary_primitive m k 0 1 u hm hk (.inl rfl) hu
  simp only [Cylinder.boundaryCoeff, sub_zero, one_mul] at h
  calc
    _ = ∫ t in (0:ℝ)..u, 2*t*transverseCoeff m k 0 t := h
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [transverse_identity]
      ring

theorem PhiH_jump (hm : 0 < m) (hk : 0 < k) :
    PhiH m k 1 - PhiH m k (-1) =
      ∫ t in (-1:ℝ)..1, 2*t*pStar m k t - t^2*rStar m k t := by
  have hd : ∀ t ∈ uIcc (-1:ℝ) 1, HasDerivAt (fun x => x^2 * PhiH m k x)
      (2*t*pStar m k t - t^2*rStar m k t) t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    exact PhiH_ode hm hk (by nlinarith [ht.1, ht.2])
  have hc : ContinuousOn (fun t => 2*t*pStar m k t - t^2*rStar m k t) (uIcc (-1:ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    have ht : ContinuousOn (fun t : ℝ => 2*t) (Icc (-1) 1) :=
      continuousOn_const.mul continuousOn_id
    refine (ht.mul (coeff_cont hm hk 0)).congr ?_
    intro t _
    simp only [Pi.mul_apply, transverse_identity]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num

/-- The reciprocal-weight form in Step 1.3, with the scaled integral at u = 0. -/
theorem PhiStar_sq_mul (hm : 0 < m) (hk : 0 < k) (hu : u^2 ≤ 1) :
    u^2 * PhiStar m k u =
      m*k*((∫ s in (0:ℝ)..1, 1 / weightW m k (u*s)) - (1-u^2) / weightW m k u) := by
  by_cases hz : u = 0
  · simp [hz]
  have h := shift_eq m k u hm hk hu
  have hs := intervalIntegral.smul_integral_comp_mul_left
    (a := (0:ℝ)) (b := 1) (fun t => 1 / weightW m k t) u
  simp only [smul_eq_mul, mul_zero, mul_one] at hs
  rw [← hs] at h
  have he : u * shift m k u =
      weightW m k u - m*k*(∫ s in (0:ℝ)..1, 1 / weightW m k (u*s)) := by
    apply mul_left_cancel₀ hz
    linear_combination h
  have hw : weightW m k u ≠ 0 :=
    (Real.sqrt_pos.mpr (weightW_arg_pos m k u hm hk hu)).ne'
  have hw2 : weightW m k u ^ 2 = m*(k + (m-k)*u^2) :=
    Real.sq_sqrt (weightW_arg_pos m k u hm hk hu).le
  have hw' : u^2 * (m^2 / weightW m k u) - weightW m k u =
      -(m*k*((1-u^2) / weightW m k u)) := by
    field_simp
    linear_combination -hw2
  unfold PhiStar PhiMoment
  unfold shift at he
  linear_combination hw' - he

theorem PhiStar_pos (hm : 0 < m) (hk : 0 < k) (hu : u^2 ≤ 1) :
    0 < PhiStar m k u := by
  have hw : 0 < weightW m k u := Real.sqrt_pos.mpr (weightW_arg_pos m k u hm hk hu)
  rcases le_or_gt m k with hmk | hkm
  · have hi : 0 ≤ PhiMoment m k u := by
      apply intervalIntegral.integral_nonneg zero_le_one
      intro s _
      exact div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hmk)) hi).trans_lt
      (div_pos (by positivity) hw))
  by_cases hz : u = 0
  · rw [hz, PhiStar_zero hm hk]
    positivity
  have hpos : ∀ s ∈ Icc (0:ℝ) 1, 0 < weightW m k (u*s) := by
    intro s _
    have hmk : 0 < m - k := sub_pos.mpr hkm
    unfold weightW
    positivity
  have hc : ContinuousOn (fun s : ℝ => 1 / weightW m k (u*s)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div
      ((weight_continuous m k).comp (continuous_const.mul continuous_id)).continuousOn
      (fun s hs => (hpos s hs).ne')
  have hle : 1 / weightW m k u ≤ ∫ s in (0:ℝ)..1, 1 / weightW m k (u*s) := by
    calc
      _ = ∫ _ in (0:ℝ)..1, 1 / weightW m k u := by simp
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          hc.intervalIntegrable ?_
        intro s hs
        apply one_div_le_one_div_of_le (hpos s hs)
        apply Real.sqrt_le_sqrt
        apply mul_le_mul_of_nonneg_left _ hm.le
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hkm.le)
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [hs.1, hs.2])
  apply pos_of_mul_pos_right _ (sq_nonneg u)
  rw [PhiStar_sq_mul hm hk hu]
  exact mul_pos (mul_pos hm hk) (sub_pos.mpr
    ((div_lt_div_of_pos_right (sub_lt_self _ (sq_pos_of_ne_zero hz)) hw).trans_le hle))

/-- The weights differ by a derivative with a primitive vanishing at the poles
and the equator. This also gives the integral on any spherical cap. -/
theorem PhiStar_primitive (hm : 0 < m) (hk : 0 < k) (hu : u^2 ≤ 1) :
    HasDerivAt (fun x => (1-x^2)*(PhiH m k x - m)/2)
      (PhiStar m k u - weightW m k u) u := by
  have h := optimal_calibration_integrand_identity m k u hm hk hu
  rw [Phi_pStar] at h
  refine ((((hasDerivAt_pow 2 u).const_sub 1).mul
    ((PhiH_hasDerivAt hm hk hu).sub_const m)).div_const 2).congr_deriv ?_
  norm_num
  linarith only [h]

theorem PhiStar_interval {a b : ℝ} (hm : 0 < m) (hk : 0 < k)
    (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1) :
    (∫ t in a..b, PhiStar m k t) = (∫ t in a..b, weightW m k t) +
      (1-b^2)*(PhiH m k b - m)/2 - (1-a^2)*(PhiH m k a - m)/2 := by
  have hs := uIcc_subset_Icc ha hb
  have hi : IntervalIntegrable (PhiStar m k) volume a b :=
    ((PhiStar_continuousOn hm hk).mono hs).intervalIntegrable
  have hw := (weight_continuous m k).intervalIntegrable (μ := volume) a b
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun x => (1-x^2)*(PhiH m k x - m)/2)
      (PhiStar m k t - weightW m k t) t := by
    intro t ht
    obtain ⟨ht₁, ht₂⟩ := hs ht
    exact PhiStar_primitive hm hk (by nlinarith)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.sub hw)
  rw [intervalIntegral.integral_sub hi hw] at h
  linarith only [h]

theorem PhiStar_integral_right (hm : 0 < m) (hk : 0 < k) :
    (∫ t in (0:ℝ)..1, PhiStar m k t) = keff m k := by
  rw [PhiStar_interval hm hk (by norm_num) (by norm_num)]
  simp [PhiH_zero, keff]

theorem PhiStar_integral_left (hm : 0 < m) (hk : 0 < k) :
    (∫ t in (-1:ℝ)..0, PhiStar m k t) = keff m k := by
  have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) (PhiStar m k)
  simp only [neg_zero, PhiStar_even] at h
  exact h.symm.trans (PhiStar_integral_right hm hk)

theorem PhiStar_integral (hm : 0 < m) (hk : 0 < k) :
    (∫ t in (-1:ℝ)..1, PhiStar m k t) = 2 * keff m k := by
  rw [PhiStar_interval hm hk (by norm_num) (by norm_num), keff_half]
  ring

theorem PhiStar_integral_calibration (hm : 0 < m) (hk : 0 < k) :
    (∫ t in (-1:ℝ)..1, PhiStar m k t) =
      1/2 * ∫ t in (-1:ℝ)..1, 2*t*pStar m k t + (1-t^2)*rStar m k t := by
  have he : (∫ t in (-1:ℝ)..1, 2*t*pStar m k t + (1-t^2)*rStar m k t) =
      ∫ t in (-1:ℝ)..1, Cylinder.density m k (-m) 2 t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    simp only [Cylinder.density]
    linarith only [optimal_calibration_integrand_identity m k t hm hk
      (by nlinarith [ht.1, ht.2])]
  rw [he, Cylinder.density_interval, PhiStar_integral hm hk, keff_half]
  ring

/-! ### Analyticity on a neighbourhood of the closed interval -/

/-- Restrict a local holomorphic primitive to the real axis and determine its
additive constant by the value of the integral at the centre. -/
private theorem Phi_analytic_primitive {f : ℝ → ℝ} {g : ℂ → ℂ}
    (hi : IntervalIntegrable f volume 0 u) (hg : AnalyticAt ℂ g (u:ℂ))
    (he : ∀ᶠ t : ℝ in 𝓝 u, (g t).re = f t) :
    AnalyticAt ℝ (fun x => ∫ t in (0:ℝ)..x, f t) u := by
  obtain ⟨r, hr, ha⟩ := hg.exists_ball_analyticOnNhd
  obtain ⟨G, hG⟩ := ha.differentiableOn.isExactOn_ball
  have hGa : AnalyticAt ℂ G (u:ℂ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [Metric.ball_mem_nhds (u:ℂ) hr] with z hz
    exact (hG z hz).differentiableAt
  have hloc : ∀ᶠ t : ℝ in 𝓝 u, (t:ℂ) ∈ Metric.ball (u:ℂ) r :=
    Complex.continuous_ofReal.continuousAt (Metric.ball_mem_nhds _ hr)
  obtain ⟨a, b, hub, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hloc.and he)
  have hA : AnalyticAt ℝ
      (fun x : ℝ => (∫ t in (0:ℝ)..u, f t) + ((G x).re - (G u).re)) u :=
    analyticAt_const.add (hGa.re_ofReal.sub analyticAt_const)
  refine hA.congr ?_
  filter_upwards [Ioo_mem_nhds hub.1 hub.2] with x hx
  have hseg : ∀ t ∈ uIcc u x, (t:ℂ) ∈ Metric.ball (u:ℂ) r ∧ (g t).re = f t :=
    fun _ ht => hs (ordConnected_Ioo.uIcc_subset hub hx ht)
  have hd : ∀ t ∈ uIcc u x, HasDerivAt (fun y : ℝ => (G y).re) (f t) t := by
    intro t ht
    rw [← (hseg t ht).2]
    exact (hG t (hseg t ht).1).real_of_complex
  have hc : ContinuousOn f (uIcc u x) := by
    refine (show ContinuousOn (fun y : ℝ => (g y).re) (uIcc u x) from ?_).congr
      (fun t ht => (hseg t ht).2.symm)
    intro t ht
    exact (Complex.continuous_re.continuousAt.comp
      ((ha t (hseg t ht).1).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hc.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]

private def PhiWeightComplex (m k : ℝ) (z : ℂ) : ℂ :=
  Complex.sqrt ((m:ℂ) * (k + (m-k)*z^2))

private theorem PhiWeightComplex_analytic (hp : 0 < m*(k+(m-k)*u^2)) :
    AnalyticAt ℂ (PhiWeightComplex m k) (u:ℂ) := by
  have ha : AnalyticAt ℂ (fun z : ℂ => (m:ℂ) * (k + (m-k)*z^2)) (u:ℂ) := by fun_prop
  refine ha.cpow analyticAt_const ?_
  simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow]
    using Complex.ofReal_mem_slitPlane.mpr hp

private theorem PhiWeightComplex_real (hp : 0 < m*(k+(m-k)*u^2)) :
    PhiWeightComplex m k u = (weightW m k u : ℂ) := by
  unfold PhiWeightComplex weightW Complex.sqrt
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hp.le]
  push_cast
  ring_nf

theorem Phi_weightW_analyticAt (hm : 0 < m) (hk : 0 < k) (hu : u^2 ≤ 1) :
    AnalyticAt ℝ (weightW m k) u := by
  refine (PhiWeightComplex_analytic (weightW_arg_pos m k u hm hk hu)).re_ofReal.congr ?_
  filter_upwards with t
  unfold PhiWeightComplex weightW
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.re_sqrt_ofReal]

private theorem Phi_analytic_integral (hm : 0 < m) (hk : 0 < k) (hu : u^2 ≤ 1) :
    AnalyticAt ℝ (fun x => ∫ t in (0:ℝ)..x, t^2 / weightW m k t) u := by
  have hp := weightW_arg_pos m k u hm hk hu
  have hne : PhiWeightComplex m k u ≠ 0 := by
    rw [PhiWeightComplex_real hp]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have ha : AnalyticAt ℂ (fun z : ℂ => z^2 / PhiWeightComplex m k z) (u:ℂ) :=
    (analyticAt_id.pow 2).div (PhiWeightComplex_analytic hp) hne
  refine Phi_analytic_primitive (continuousOn_sq_div_weightW hm hk hu).intervalIntegrable ha ?_
  have hc : Continuous (fun t : ℝ => m*(k+(m-k)*t^2)) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with t ht
  rw [PhiWeightComplex_real ht, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Continuity fixes the value of the divided difference at zero. -/
private theorem Phi_analytic_cancel {f : ℝ → ℝ} (hc : ContinuousAt f 0)
    (ha : AnalyticAt ℝ (fun x => x * f x) u) : AnalyticAt ℝ f u := by
  have hd : HasDerivAt (fun x => x * f x) (f 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    simp [slope_def_field, hx']
  have he : dslope (fun x => x * f x) 0 = f := by
    funext x
    by_cases hx : x = 0
    · rw [hx, dslope_same, hd.deriv]
    rw [dslope_of_ne _ hx]
    simp [slope_def_field, hx]
  rw [← he]
  exact ha.dslope 0

theorem PhiH_analyticAt (hm : 0 < m) (hk : 0 < k) (hu : u^2 ≤ 1) :
    AnalyticAt ℝ (PhiH m k) u := by
  have hc : ContinuousAt (shift m k) 0 :=
    (Cylinder.shift_cont m k hm hk).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hs : AnalyticAt ℝ (shift m k) u := by
    apply Phi_analytic_cancel hc
    apply Phi_analytic_cancel (continuousAt_id.mul hc)
    change AnalyticAt ℝ (fun x => x * (x * shift m k x)) u
    have he : (fun x => x * (x * shift m k x)) =
        fun x => 2*m*(m-k)*(∫ t in (0:ℝ)..x, t^2 / weightW m k t) := by
      funext x
      rw [← u_sq_mul_shift_eq, sq, mul_assoc]
    rw [he]
    exact analyticAt_const.mul (Phi_analytic_integral hm hk hu)
  exact analyticAt_const.add hs

theorem PhiStar_analyticAt (hm : 0 < m) (hk : 0 < k) (hu : u^2 ≤ 1) :
    AnalyticAt ℝ (PhiStar m k) u := by
  have hc : ContinuousAt (PhiStar m k) 0 :=
    (PhiStar_continuousOn hm hk).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  apply Phi_analytic_cancel hc
  have he : (fun x => x * PhiStar m k x) = pStar m k - PhiH m k := by
    funext x
    simp [Phi_pStar]
  rw [he]
  have hn : weightW m k u ≠ 0 := (Real.sqrt_pos.mpr (weightW_arg_pos m k u hm hk hu)).ne'
  have hp : AnalyticAt ℝ (pStar m k) u :=
    analyticAt_const.mul (analyticAt_const.add
      ((analyticAt_const.mul analyticAt_id).div (Phi_weightW_analyticAt hm hk hu) hn))
  exact hp.sub (PhiH_analyticAt hm hk hu)

theorem Phi_analyticOnNhd (hm : 0 < m) (hk : 0 < k) :
    AnalyticOnNhd ℝ (weightW m k) (Icc (-1) 1) ∧
    AnalyticOnNhd ℝ (PhiH m k) (Icc (-1) 1) ∧
    AnalyticOnNhd ℝ (PhiStar m k) (Icc (-1) 1) := by
  have hs : ∀ x ∈ Icc (-1:ℝ) 1, x^2 ≤ 1 := fun _ hx => by nlinarith [hx.1, hx.2]
  exact ⟨fun x hx => Phi_weightW_analyticAt hm hk (hs x hx),
    fun x hx => PhiH_analyticAt hm hk (hs x hx),
    fun x hx => PhiStar_analyticAt hm hk (hs x hx)⟩

end Nematic
