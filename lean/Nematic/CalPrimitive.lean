-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Dipole

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

private lemma sq_le_one_of_mem_uIcc {u t : ℝ} (hu : u ^ 2 ≤ 1) (ht : t ∈ Set.uIcc 0 u) :
    t ^ 2 ≤ 1 := by
  rcases le_total 0 u with h0u | hu0
  · rw [Set.uIcc_of_le h0u] at ht
    rcases ht with ⟨h1, h2⟩
    nlinarith
  · rw [Set.uIcc_of_ge hu0] at ht
    rcases ht with ⟨h1, h2⟩
    nlinarith

private lemma weightW_pos {m b t : ℝ} (hm : 0 < m) (hb : 0 < b) (ht : t ^ 2 ≤ 1) :
    0 < weightW m b t :=
  Real.sqrt_pos.mpr (weightW_arg_pos m b t hm hb ht)

private lemma weightW_sq {m b t : ℝ} (hm : 0 < m) (hb : 0 < b) (ht : t ^ 2 ≤ 1) :
    weightW m b t ^ 2 = m * (b + (m - b) * t ^ 2) :=
  Real.sq_sqrt (weightW_arg_pos m b t hm hb ht).le

private lemma continuous_weightW (m b : ℝ) : Continuous (fun t => weightW m b t) := by
  unfold weightW
  exact Real.continuous_sqrt.comp
    (continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_pow 2))))

private lemma continuousOn_inv_weightW {m b u : ℝ} (hm : 0 < m) (hb : 0 < b) (hu : u ^ 2 ≤ 1) :
    ContinuousOn (fun t => 1 / weightW m b t) (Set.uIcc 0 u) :=
  continuousOn_const.div (continuous_weightW m b).continuousOn
    (fun t ht => (weightW_pos hm hb (sq_le_one_of_mem_uIcc hu ht)).ne')

theorem continuousOn_sq_div_weightW {m b u : ℝ} (hm : 0 < m) (hb : 0 < b) (hu : u ^ 2 ≤ 1) :
    ContinuousOn (fun t => t ^ 2 / weightW m b t) (Set.uIcc 0 u) :=
  (continuous_pow 2).continuousOn.div (continuous_weightW m b).continuousOn
    (fun t ht => (weightW_pos hm hb (sq_le_one_of_mem_uIcc hu ht)).ne')

theorem hasDerivAt_weightW {m b t : ℝ} (hm : 0 < m) (hb : 0 < b) (ht : t ^ 2 ≤ 1) :
    HasDerivAt (fun x => weightW m b x) (m * (m - b) * t / weightW m b t) t := by
  have harg : 0 < m * (b + (m - b) * t ^ 2) := weightW_arg_pos m b t hm hb ht
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    convert hasDerivAt_pow 2 t using 1
    norm_num <;> ring
  have hg : HasDerivAt (fun x : ℝ => m * (b + (m - b) * x ^ 2)) (m * ((m - b) * (2 * t))) t :=
    ((hsq.const_mul (m - b)).const_add b).const_mul m
  have hcomp : HasDerivAt (fun x => weightW m b x) _ t :=
    (Real.hasDerivAt_sqrt harg.ne').comp t hg
  convert hcomp using 1
  have hWpos : 0 < Real.sqrt (m * (b + (m - b) * t ^ 2)) := Real.sqrt_pos.mpr harg
  have hWne : Real.sqrt (m * (b + (m - b) * t ^ 2)) ≠ 0 := hWpos.ne'
  unfold weightW
  field_simp <;> ring

private lemma hasDerivAt_mul_weightW {m b t : ℝ} (hm : 0 < m) (hb : 0 < b) (ht : t ^ 2 ≤ 1) :
    HasDerivAt (fun x => x * weightW m b x)
      (m * b * (1 / weightW m b t) + 2 * m * (m - b) * (t ^ 2 / weightW m b t)) t := by
  have hW := hasDerivAt_weightW hm hb ht
  have hmul : HasDerivAt (fun x => x * weightW m b x) _ t := (hasDerivAt_id t).mul hW
  convert hmul using 1
  change m * b * (1 / weightW m b t) + 2 * m * (m - b) * (t ^ 2 / weightW m b t) =
    1 * weightW m b t + t * (m * (m - b) * t / weightW m b t)
  have hWne : weightW m b t ≠ 0 := (weightW_pos hm hb ht).ne'
  have hWsq : weightW m b t ^ 2 = m * (b + (m - b) * t ^ 2) := weightW_sq hm hb ht
  apply mul_right_cancel₀ hWne
  have hA : m * b * (1 / weightW m b t) * weightW m b t = m * b := by
    rw [mul_assoc (m * b), div_mul_cancel₀ _ hWne, mul_one]
  have hB : 2 * m * (m - b) * (t ^ 2 / weightW m b t) * weightW m b t =
      2 * m * (m - b) * t ^ 2 := by
    rw [mul_assoc (2 * m * (m - b)), div_mul_cancel₀ _ hWne]
  have hC : t * (m * (m - b) * t / weightW m b t) * weightW m b t =
      t * (m * (m - b) * t) := by
    rw [mul_assoc t, div_mul_cancel₀ _ hWne]
  rw [add_mul, add_mul, hA, hB, one_mul, hC]
  have hsq : weightW m b t * weightW m b t = weightW m b t ^ 2 := (sq (weightW m b t)).symm
  rw [hsq, hWsq]
  ring

theorem u_sq_mul_shift_eq (m b u : ℝ) :
    u ^ 2 * shift m b u = 2 * m * (m - b) * ∫ t in (0 : ℝ)..u, t ^ 2 / weightW m b t := by
  unfold shift
  let f : ℝ → ℝ := fun t => t ^ 2 / weightW m b t
  have hsub : u • ∫ s in (0 : ℝ)..1, f (u * s) = ∫ t in u * 0..u * 1, f t := by
    rw [intervalIntegral.smul_integral_comp_mul_left]
  simp only [f, smul_eq_mul, mul_zero, mul_one] at hsub
  have hfun :
      (fun s : ℝ => (u * s) ^ 2 / weightW m b (u * s)) =
        fun s : ℝ => u ^ 2 * (s ^ 2 / weightW m b (u * s)) := by
    ext s
    ring
  rw [hfun, intervalIntegral.integral_const_mul] at hsub
  rw [← hsub]
  ring

theorem shift_eq (m b u : ℝ) (hm : 0 < m) (hb : 0 < b) (hu : u^2 ≤ 1) :
    u^2 * shift m b u = u * weightW m b u - m*b*(∫ t in (0:ℝ)..u, 1 / weightW m b t) := by
  have hcont1 : ContinuousOn (fun t => m * b * (1 / weightW m b t)) (Set.uIcc 0 u) :=
    continuousOn_const.mul (continuousOn_inv_weightW hm hb hu)
  have hcont2 : ContinuousOn (fun t => 2 * m * (m - b) * (t ^ 2 / weightW m b t)) (Set.uIcc 0 u) :=
    continuousOn_const.mul (continuousOn_sq_div_weightW hm hb hu)
  have hftc :
      ∫ t in (0 : ℝ)..u,
          (m * b * (1 / weightW m b t) + 2 * m * (m - b) * (t ^ 2 / weightW m b t)) =
        u * weightW m b u - 0 * weightW m b 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hasDerivAt_mul_weightW hm hb (sq_le_one_of_mem_uIcc hu ht))
      (hcont1.add hcont2).intervalIntegrable
  rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      zero_mul, sub_zero] at hftc
  rw [u_sq_mul_shift_eq]
  linarith

theorem shift_eq_area (m b u : ℝ) (hm : 0 < m) (hb : 0 < b) (hu : u^2 ≤ 1) :
    u^2 * shift m b u = 2*u*weightW m b u - 2*(∫ t in (0:ℝ)..u, weightW m b t) := by
  have h1 := shift_eq m b u hm hb hu
  have hcont1 : ContinuousOn (fun t => m * b * (1 / weightW m b t)) (Set.uIcc 0 u) :=
    continuousOn_const.mul (continuousOn_inv_weightW hm hb hu)
  have hcont2 : ContinuousOn (fun t => m * (m - b) * (t ^ 2 / weightW m b t)) (Set.uIcc 0 u) :=
    continuousOn_const.mul (continuousOn_sq_div_weightW hm hb hu)
  have harea :
      ∫ t in (0 : ℝ)..u, weightW m b t =
        ∫ t in (0 : ℝ)..u,
          (m * b * (1 / weightW m b t) + m * (m - b) * (t ^ 2 / weightW m b t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht1 : t ^ 2 ≤ 1 := sq_le_one_of_mem_uIcc hu ht
    have hWne : weightW m b t ≠ 0 := (weightW_pos hm hb ht1).ne'
    have hWsq : weightW m b t ^ 2 = m * (b + (m - b) * t ^ 2) := weightW_sq hm hb ht1
    apply mul_right_cancel₀ hWne
    have hA : m * b * (1 / weightW m b t) * weightW m b t = m * b := by
      rw [mul_assoc (m * b), div_mul_cancel₀ _ hWne, mul_one]
    have hB : m * (m - b) * (t ^ 2 / weightW m b t) * weightW m b t = m * (m - b) * t ^ 2 := by
      rw [mul_assoc (m * (m - b)), div_mul_cancel₀ _ hWne]
    rw [add_mul, hA, hB]
    have hsq : weightW m b t * weightW m b t = weightW m b t ^ 2 := (sq (weightW m b t)).symm
    rw [hsq, hWsq]
    ring
  rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at harea
  rw [harea]
  have h1' : m * b * (∫ t in (0 : ℝ)..u, 1 / weightW m b t) =
      u * weightW m b u - u ^ 2 * shift m b u := by
    linarith [h1]
  rw [h1', u_sq_mul_shift_eq]
  ring

end Nematic
