-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.DensityKernel

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff Convolution
namespace Nematic

namespace Cylinder.Density
open RelativeDegree SurfaceTrace
open ContinuousLinearMap

/-- The positive scale makes the change of variables a homeomorphism, so
precomposition preserves the compact support of the convolution. -/
theorem reg_test (c : Space) {δ : ℝ} (hd : 0 < δ) (m : ℕ) {f : Space → ℝ}
    (hf : Integrable f) (hk : HasCompactSupport f) : Test (regularize c δ hd m f) := by
  let b := (kernel m δ hd).normed volume
  have hb : ContDiff ℝ ∞ b := (kernel m δ hd).contDiff_normed
  have hs : HasCompactSupport b := (kernel m δ hd).hasCompactSupport_normed
  have hu : Test (b ⋆[lsmul ℝ ℝ, volume] f) :=
    ⟨hs.contDiff_convolution_left _ hb hf.locallyIntegrable, hs.convolution _ hk⟩
  have hscale : 0 < scale m := by
    unfold scale rate
    rw [sub_pos, div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc : ContDiff ℝ ∞ (focus c m) := by
    unfold focus
    fun_prop
  exact ⟨hu.smooth.comp hc, ((hu.compact.comp_homeomorph (Homeomorph.addLeft c)).comp_smul
    hscale.ne').comp_homeomorph (Homeomorph.subRight c)⟩

/-- The boundary term vanishes when the test function is supported inside the body. -/
private theorem interior_partial {D : Body} {f : Scalar} (hf : f.H1 D)
    (hs : ∀ᵐ x ∂D.σ, x ∉ D.region) {ψ : Space → ℝ} (ht : Test ψ)
    (hp : Function.support ψ ⊆ D.region) (i : Fin 3) :
    -(∫ y in D.region, f.val y * diff i ψ y) = ∫ y in D.region, f.g y i * ψ y := by
  have hi : IntegrableOn (fun y => f.val y * diff i ψ y) D.region :=
    hf.1.integrable_mul ((ht.partial i).lp D.region)
  have hj : IntegrableOn (fun y => f.g y i * ψ y) D.region :=
    (hf.2.2.1 i).integrable_mul (ht.lp D.region)
  apply add_eq_zero_iff_neg_eq.mp
  rw [← integral_add hi hj]
  refine (hf.2.2.2 ψ ht.smooth ht.compact i).trans (integral_eq_zero_of_ae ?_)
  filter_upwards [hs] with y hy
  have hzero : ψ y = 0 := by
    by_contra h
    exact hy (hp h)
  simp [hzero]

/-- Differentiate the mollification where the reflected bump stays in the body. -/
private theorem convolution_partial {D : Body} {f : Scalar} (hf : f.H1 D)
    (hm : MeasurableSet D.region) (hs : ∀ᵐ x ∂D.σ, x ∉ D.region)
    (hu : LocallyIntegrable (D.region.indicator f.val))
    (k : ContDiffBump (0 : Space)) (z : Space) (hi : Metric.closedBall z k.rOut ⊆ D.region)
    (i : Fin 3) :
    diff i (k.normed volume ⋆[lsmul ℝ ℝ, volume] D.region.indicator f.val) z =
      (k.normed volume ⋆[lsmul ℝ ℝ, volume] D.region.indicator (fun y => f.g y i)) z := by
  let b := k.normed volume
  have hc : ContDiff ℝ ∞ b := k.contDiff_normed
  have hk : HasCompactSupport b := k.hasCompactSupport_normed
  let ψ := fun y => b (z - y)
  have ht : Test ψ := ⟨hc.comp (contDiff_const.sub contDiff_id),
    hk.comp_homeomorph (Homeomorph.subLeft z)⟩
  have hp : Function.support ψ ⊆ D.region := by
    intro y hy
    have hy' : z - y ∈ tsupport b := subset_tsupport b hy
    rw [show tsupport b = _ from k.tsupport_normed_eq, Metric.mem_closedBall,
      dist_zero_right] at hy'
    apply hi
    rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  have hd (y : Space) : diff i ψ y = -fderiv ℝ b (z - y) (Global.axisVector i) := by
    have h := (hc.differentiable (by simp) (z - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub z)
    change fderiv ℝ (b ∘ (fun t => z - t)) y (Global.axisVector i) = _
    rw [h.fderiv]
    simp
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have he := (hk.hasFDerivAt_convolution_left L (hc.of_le (by simp)) hu z).fderiv
  have hint := ((hk.fderiv ℝ).convolutionExists_left (L.precompL Space)
    (hc.continuous_fderiv (by simp)) hu z).integrable_swap
  change fderiv ℝ (b ⋆[L, volume] D.region.indicator f.val) z (Global.axisVector i) =
    (b ⋆[L, volume] D.region.indicator (fun y => f.g y i)) z
  rw [he, convolution_eq_swap, ContinuousLinearMap.integral_apply hint, convolution_eq_swap]
  calc
    _ = -(∫ y in D.region, f.val y * diff i ψ y) := by
      rw [← integral_neg, ← integral_indicator hm]
      apply integral_congr_ae
      filter_upwards with y
      change fderiv ℝ b (z - y) (Global.axisVector i) * D.region.indicator f.val y = _
      by_cases hy : y ∈ D.region <;> simp [hy, hd, mul_comm]
    _ = ∫ y in D.region, f.g y i * ψ y := interior_partial hf hs ht hp i
    _ = _ := by
      rw [← integral_indicator hm]
      apply integral_congr_ae
      filter_upwards with y
      change _ = ψ y * D.region.indicator (fun t => f.g t i) y
      by_cases hy : y ∈ D.region <;> simp [hy, mul_comm]

/-- Dilation multiplies each mollified weak derivative by the scale. -/
theorem reg_partial {D : Body} {f : Scalar} (hf : f.H1 D) (hb : Bornology.IsBounded D.region)
    (hm : MeasurableSet D.region) (hs : ∀ᵐ x ∂D.σ, x ∉ D.region)
    (c : Space) {δ : ℝ} (hd : 0 < δ) (m : ℕ) (x : Space)
    (hi : Metric.closedBall (focus c m x) (δ * rate m) ⊆ D.region) (i : Fin 3) :
    diff i (regularize c δ hd m (D.region.indicator f.val)) x =
      scale m * regularize c δ hd m (D.region.indicator (fun y => f.g y i)) x := by
  let : IsFiniteMeasure D.μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hu : Integrable (D.region.indicator f.val) :=
    (integrable_indicator_iff hm).mpr (hf.1.integrable (by norm_num))
  let k := kernel m δ hd
  let u := k.normed volume ⋆[lsmul ℝ ℝ, volume] D.region.indicator f.val
  have hc : ContDiff ℝ ∞ u :=
    k.hasCompactSupport_normed.contDiff_convolution_left _ k.contDiff_normed hu.locallyIntegrable
  have hfocus : HasFDerivAt (focus c m) (scale m • ContinuousLinearMap.id ℝ Space) x :=
    (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).const_smul (scale m)).const_add c
  have h := (hc.differentiable (by simp) (focus c m x)).hasFDerivAt.comp x hfocus
  change fderiv ℝ (u ∘ focus c m) x (Global.axisVector i) = _
  rw [h.fderiv]
  change fderiv ℝ u (focus c m x) (scale m • Global.axisVector i) = _
  rw [map_smul, smul_eq_mul]
  exact congrArg (scale m * ·) (convolution_partial hf hm hs hu.locallyIntegrable k
    (focus c m x) hi i)

end Cylinder.Density

end Nematic
