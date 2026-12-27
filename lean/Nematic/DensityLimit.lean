-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.DensityKernel
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ENNReal
namespace Nematic

namespace Cylinder.Density
open RelativeDegree
open ContinuousLinearMap (lsmul)
open scoped Convolution

/-! The kernel has mass one. Jensen's inequality and the change of variables
in the focus map bound the squared L² norm by the inverse volume factor.
For compactly supported continuous data we only need dominated convergence
in the mixed term of the squared error. -/

variable {f g : Space → ℝ}

private theorem rate_zero : Tendsto rate atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 2).2
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  unfold rate
  simpa using h

private theorem scale_one : Tendsto scale atTop (𝓝 1) := by
  unfold scale
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub rate_zero

private theorem half_le_scale (m : ℕ) : 1 / 2 ≤ scale m := by
  have h : rate m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
    (show (2 : ℝ) ≤ m + 2 by simp)
  unfold scale
  linarith

private theorem focus_integral (c : Space) (m : ℕ) (u : Space → ℝ) :
    (∫ x, u (focus c m x)) = (scale m ^ 3)⁻¹ * ∫ x, u x := by
  have hs : 0 ≤ scale m := le_trans (by norm_num) (half_le_scale m)
  rw [show (∫ x, u (focus c m x)) = ∫ x, u (c + scale m • x) from
    integral_sub_right_eq_self (fun x => u (c + scale m • x)) c,
    Measure.integral_comp_smul_of_nonneg volume (fun x => u (c + x)) (scale m) (hR := hs),
    finrank_euclideanSpace_fin, smul_eq_mul, integral_add_left_eq_self]

private theorem sq_average (w v : Space → ℝ) (hw : Integrable w)
    (hpos : ∀ y, 0 ≤ w y) (hmass : ∫ y, w y = 1)
    (h₁ : Integrable (fun y => w y * v y)) (h₂ : Integrable (fun y => w y * v y ^ 2)) :
    (∫ y, w y * v y) ^ 2 ≤ ∫ y, w y * v y ^ 2 := by
  let a := ∫ y, w y * v y
  have he : a ^ 2 = ∫ y, 2 * a * (w y * v y) - a ^ 2 * w y := by
    rw [integral_sub (h₁.const_mul _) (hw.const_mul _), integral_const_mul,
      integral_const_mul, hmass]
    unfold a
    ring
  change a ^ 2 ≤ _
  rw [he]
  apply integral_mono ((h₁.const_mul _).sub (hw.const_mul _)) h₂
  intro y
  change 2 * a * (w y * v y) - a ^ 2 * w y ≤ w y * v y ^ 2
  nlinarith only [mul_nonneg (hpos y) (sq_nonneg (v y - a))]

private theorem kernel_integrable (B : ContDiffBump (0 : Space))
    (hf : LocallyIntegrable f volume) (z : Space) :
    Integrable (fun y => B.normed volume y * f (z - y)) :=
  B.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) B.continuous_normed hf z

private theorem kernel_sq (B : ContDiffBump (0 : Space))
    (hf : MemLp f 2 volume) (z : Space) :
    ((B.normed volume ⋆[lsmul ℝ ℝ, volume] f) z) ^ 2 ≤
      (B.normed volume ⋆[lsmul ℝ ℝ, volume] (fun x => f x ^ 2)) z :=
  sq_average (B.normed volume) (fun y => f (z - y)) B.integrable_normed
    B.nonneg_normed B.integral_normed
    (kernel_integrable B (hf.locallyIntegrable (by norm_num)) z)
    (kernel_integrable B hf.integrable_sq.locallyIntegrable z)

private theorem regularize_continuous (c : Space) {δ : ℝ} (hd : 0 < δ)
    (m : ℕ) (hf : MemLp f 2 volume) : Continuous (regularize c δ hd m f) := by
  let B := kernel m δ hd
  exact (B.hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
    B.continuous_normed (hf.locallyIntegrable (by norm_num))).comp
      (show Continuous (focus c m) by unfold focus; fun_prop)

private theorem regularize_energy (c : Space) {δ : ℝ} (hd : 0 < δ)
    (m : ℕ) (hf : MemLp f 2 volume) :
    MemLp (regularize c δ hd m f) 2 volume ∧
      (∫ x, regularize c δ hd m f x ^ 2) ≤ (scale m ^ 3)⁻¹ * ∫ x, f x ^ 2 := by
  let B := kernel m δ hd
  let u := B.normed volume ⋆[lsmul ℝ ℝ, volume] (fun x => f x ^ 2)
  have hu : Integrable u :=
    B.integrable_normed.integrable_convolution (lsmul ℝ ℝ) hf.integrable_sq
  have he : (∫ x, u x) = ∫ x, f x ^ 2 := by
    unfold u
    rw [integral_convolution _ B.integrable_normed hf.integrable_sq, B.integral_normed]
    simp
  have hs : 0 < scale m := lt_of_lt_of_le (by norm_num) (half_le_scale m)
  have hi : Integrable (fun x => u (focus c m x)) :=
    ((hu.comp_add_left c).comp_smul hs.ne').comp_sub_right c
  have hm := (regularize_continuous c hd m hf).aestronglyMeasurable (μ := volume)
  have hle (x : Space) : regularize c δ hd m f x ^ 2 ≤ u (focus c m x) :=
    kernel_sq B hf _
  have hsq : Integrable (fun x => regularize c δ hd m f x ^ 2) := by
    refine hi.mono' ((regularize_continuous c hd m hf).pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle x
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hsq, ?_⟩
  exact (integral_mono hsq hi hle).trans_eq ((focus_integral c m u).trans (by rw [he]))

private theorem norm_two (hf : MemLp f 2 volume) :
    eLpNorm f 2 volume = ENNReal.ofReal √(∫ x, f x ^ 2) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs]

private theorem regularize_bound (c : Space) {δ : ℝ} (hd : 0 < δ)
    (m : ℕ) (hf : MemLp f 2 volume) :
    eLpNorm (regularize c δ hd m f) 2 volume ≤ 3 * eLpNorm f 2 volume := by
  obtain ⟨hm, he⟩ := regularize_energy c hd m hf
  have hscale : (scale m ^ 3)⁻¹ ≤ 3 ^ 2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < (1 / 2) ^ 3)
      (pow_le_pow_left₀ (by norm_num) (half_le_scale m) 3)
    norm_num [one_div] at h
    exact h.trans (by norm_num)
  have hi : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [norm_two hm, norm_two hf, ← ENNReal.ofReal_ofNat (n := 3),
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hi]
  exact he.trans (mul_le_mul_of_nonneg_right hscale hi)

private theorem regularize_sub (c : Space) {δ : ℝ} (hd : 0 < δ) (m : ℕ)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    regularize c δ hd m (f - g) = regularize c δ hd m f - regularize c δ hd m g := by
  funext x
  let B := kernel m δ hd
  let z := focus c m x
  change (∫ y, B.normed volume y * (f (z-y) - g (z-y))) =
    (∫ y, B.normed volume y * f (z-y)) - ∫ y, B.normed volume y * g (z-y)
  simp_rw [mul_sub]
  exact integral_sub (kernel_integrable B (hf.locallyIntegrable (by norm_num)) z)
    (kernel_integrable B (hg.locallyIntegrable (by norm_num)) z)

private theorem regularize_pointwise (c : Space) {δ : ℝ} (hd : 0 < δ)
    (hg : Continuous g) (x : Space) :
    Tendsto (fun m => regularize c δ hd m g x) atTop (𝓝 (g x)) := by
  have hr : Tendsto (fun m => (kernel m δ hd).rOut) atTop (𝓝 0) := by
    change Tendsto (fun m => δ * rate m) atTop (𝓝 0)
    simpa only [mul_zero] using rate_zero.const_mul δ
  have hx : Tendsto (fun m => focus c m x) atTop (𝓝 x) := by
    simpa only [focus, one_smul, add_sub_cancel] using
      (tendsto_const_nhds (x := c)).add (scale_one.smul (tendsto_const_nhds (x := x - c)))
  exact ContDiffBump.convolution_tendsto_right (g := fun _ => g) (μ := volume)
    hr (Eventually.of_forall fun _ => hg.aestronglyMeasurable)
      ((hg.tendsto x).comp tendsto_snd) hx

private theorem regularize_sup (c : Space) {δ : ℝ} (hd : 0 < δ) (m : ℕ)
    {C : ℝ} (h : ∀ x, ‖g x‖ ≤ C) (x : Space) :
    ‖regularize c δ hd m g x‖ ≤ C := by
  let B := kernel m δ hd
  let z := focus c m x
  change ‖∫ y, B.normed volume y * g (z - y)‖ ≤ C
  refine (norm_integral_le_of_norm_le
    ((B.integrable_normed (μ := volume)).mul_const C) ?_).trans_eq ?_
  · filter_upwards with y
    rw [norm_mul, Real.norm_of_nonneg (B.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_left (h _) (B.nonneg_normed _)
  · rw [integral_mul_const, B.integral_normed, one_mul]

private theorem mixed_limit (c : Space) {δ : ℝ} (hd : 0 < δ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun m => ∫ x, regularize c δ hd m g x * g x) atTop (𝓝 (∫ x, g x ^ 2)) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hc
  have h₂ : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hc
  apply tendsto_integral_of_dominated_convergence (fun x => C * ‖g x‖)
  · exact fun m => ((regularize_continuous c hd m h₂).mul hg).aestronglyMeasurable
  · exact (hg.integrable_of_hasCompactSupport hc).norm.const_mul C
  · intro m
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (regularize_sup c hd m hC x) (norm_nonneg _)
  · filter_upwards with x
    rw [sq]
    exact (regularize_pointwise c hd hg x).mul_const _

private theorem energy_sub (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, (f x - g x) ^ 2) =
      (∫ x, f x ^ 2) + (∫ x, g x ^ 2) - 2 * ∫ x, f x * g x := by
  have hmul : Integrable (fun x => f x * g x) := hf.integrable_mul hg
  have hadd : Integrable (fun x => f x ^ 2 + g x ^ 2) :=
    hf.integrable_sq.add hg.integrable_sq
  have he (x : Space) : (f x - g x) ^ 2 = f x ^ 2 + g x ^ 2 - 2 * (f x * g x) := by ring
  simp_rw [he]
  rw [integral_sub hadd (hmul.const_mul 2),
    integral_add hf.integrable_sq hg.integrable_sq, integral_const_mul]

private theorem compact_limit (c : Space) {δ : ℝ} (hd : 0 < δ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    L2Limit volume (fun m => regularize c δ hd m g) g := by
  have h₂ : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hc
  have hu := fun m => regularize_energy c hd m h₂
  have hscale := (scale_one.pow 3).inv₀ (by norm_num)
  let E := ∫ x, g x ^ 2
  have ht := ((hscale.mul_const E).add_const E).sub ((mixed_limit c hd hg hc).const_mul 2)
  rw [one_pow, inv_one, one_mul, ← two_mul, show (∫ x, g x ^ 2) = E from rfl,
    sub_self] at ht
  have herr : Tendsto (fun m => ∫ x, (regularize c δ hd m g x - g x) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    intro m
    exact (energy_sub (hu m).1 h₂).trans_le
      (sub_le_sub (add_le_add (hu m).2 le_rfl) le_rfl)
  have he := ENNReal.tendsto_ofReal herr.sqrt
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at he
  exact ⟨h₂, he.congr' (Eventually.of_forall fun m =>
    (norm_two ((hu m).1.sub h₂)).symm)⟩

/-- Mollification followed by the shrinking affine focus map converges
strongly in L² on the whole ambient space. -/
theorem focus_limit (c : Space) {δ : ℝ} (hd : 0 < δ) {f : Space → ℝ}
    (hf : MemLp f 2 (volume : Measure Space)) :
    L2Limit volume (fun m => regularize c δ hd m f) f := by
  refine ⟨hf, ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_⟩
  obtain ⟨t, ht, htε⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (show (5 : ℝ≥0∞) ≠ ∞ by norm_num) hε.ne'
  have ht' := ENNReal.coe_pos.mpr ht
  obtain ⟨g, hc, hfg, hg, _⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top ht'.ne'
  have h := compact_limit c hd hg hc
  filter_upwards [ENNReal.tendsto_nhds_zero.mp h.2 _ ht'] with m hm
  let T := regularize c δ hd m
  have he : T f - f = T (f - g) + (T g - g) - (f - g) := by
    rw [show T (f - g) = T f - T g from regularize_sub c hd m hf h.1]
    abel
  change eLpNorm (T f - f) 2 volume ≤ ε
  rw [he]
  calc
    _ ≤ eLpNorm (T (f - g) + (T g - g)) 2 volume + eLpNorm (f - g) 2 volume :=
      eLpNorm_sub_le (by norm_num)
    _ ≤ (3 * (t : ℝ≥0∞) + t) + t := by
      apply add_le_add _ hfg
      refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ hm)
      exact (regularize_bound c hd m (hf.sub h.1)).trans (mul_le_mul_of_nonneg_left hfg zero_le)
    _ = (t : ℝ≥0∞) * 5 := by ring
    _ ≤ ε := htε.le

end Cylinder.Density

end Nematic
