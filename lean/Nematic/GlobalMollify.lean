-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Definitions

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic.Global

open ContinuousLinearMap
open scoped Convolution

/-! Smooth approximation in the dual formula for connection length.
The gradients of mollified one-Lipschitz tests lie in the unit ball and
converge almost everywhere to the gradient of the original test. -/

variable {f : Space → ℝ}

private theorem df_bound (hf : LipschitzWith 1 f) (x : Space) :
    ‖fderiv ℝ f x‖ ≤ 1 := by
  simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hf

private theorem df_loc (hf : LipschitzWith 1 f) : LocallyIntegrable (fderiv ℝ f) := by
  have hm : MemLp (fderiv ℝ f) ⊤ volume := memLp_top_of_bound
    (measurable_fderiv ℝ f).aestronglyMeasurable 1 (Eventually.of_forall (df_bound hf))
  exact hm.locallyIntegrable le_top

private theorem derivative_convolution (hf : LipschitzWith 1 f)
    (B : ContDiffBump (0 : Space)) (x : Space) :
    fderiv ℝ (B.normed volume ⋆[lsmul ℝ ℝ, volume] f) x =
      (B.normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ f) x := by
  let b := B.normed volume
  let F := fun z y => b y • f (z - y)
  let L := fun y => b y • fderiv ℝ f (x - y)
  have hb : Continuous b := B.continuous_normed
  have hm (z : Space) : Continuous (F z) := hb.smul (hf.continuous.comp
    (continuous_const.sub continuous_id))
  have hi : Integrable (F x) := (hm x).integrable_of_hasCompactSupport
    (B.hasCompactSupport_normed.mul_right (f' := fun y => f (x-y)))
  have hL : AEStronglyMeasurable L volume :=
    (hb.measurable.smul ((measurable_fderiv ℝ f).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hlip : ∀ᵐ y, ∀ z ∈ (univ : Set Space), ‖F z y - F x y‖ ≤ b y * ‖z - x‖ := by
    filter_upwards with y z _
    unfold F
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (B.nonneg_normed y)]
    apply mul_le_mul_of_nonneg_left _ (B.nonneg_normed y)
    simpa using hf.norm_sub_le (z - y) (x - y)
  have hd : ∀ᵐ y, HasFDerivAt (fun z => F z y) (L y) x := by
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (hf.ae_differentiableAt (μ := volume))] with y hy
    change DifferentiableAt ℝ f (x - y) at hy
    have hs := (hy.hasFDerivAt.comp x (hasFDerivAt_sub_const y)).const_smul (b y)
    rw [comp_id] at hs
    exact hs
  exact (hasFDerivAt_integral_of_dominated_loc_of_lip' (F := F) (F' := L)
    (bound := b) (x₀ := x) univ_mem (fun z _ => (hm z).aestronglyMeasurable)
    hi hL hlip B.integrable_normed hd).2.fderiv

private theorem convolution_bound (hf : LipschitzWith 1 f)
    (B : ContDiffBump (0 : Space)) (x : Space) :
    ‖fderiv ℝ (B.normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ ≤ 1 := by
  rw [derivative_convolution hf]
  refine (norm_integral_le_of_norm_le (B.integrable_normed (μ := volume)) ?_).trans_eq
    B.integral_normed
  filter_upwards with y
  change ‖B.normed volume y • fderiv ℝ f (x - y)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (B.nonneg_normed y)]
  exact mul_le_of_le_one_right (B.nonneg_normed _) (df_bound hf _)

theorem smooth_tests (hf : LipschitzWith 1 f) :
    ∃ u : ℕ → Space → ℝ, (∀ i, ContDiff ℝ ∞ (u i)) ∧
      (∀ i x, ‖fderiv ℝ (u i) x‖ ≤ 1) ∧
      (∀ x, Tendsto (fun i => u i x) atTop (𝓝 (f x))) ∧
      ∀ᵐ x, Tendsto (fun i => fderiv ℝ (u i) x) atTop (𝓝 (fderiv ℝ f x)) := by
  let r : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  let B : ℕ → ContDiffBump (0 : Space) := fun i =>
    ⟨r i / 2, r i, half_pos (hr i), half_lt_self (hr i)⟩
  have ht : Tendsto (fun i => (B i).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun i => (B i).normed volume ⋆[lsmul ℝ ℝ, volume] f, fun i => ?_,
    fun i => convolution_bound hf (B i), ?_, ?_⟩
  · exact (B i).hasCompactSupport_normed.contDiff_convolution_left _
      (B i).contDiff_normed hf.continuous.locallyIntegrable
  · exact ContDiffBump.convolution_tendsto_right_of_continuous ht hf.continuous
  · simp_rw [derivative_convolution hf]
    apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable ht
      (K := 2) _ (df_loc hf)
    exact Eventually.of_forall fun i => by change r i ≤ 2 * (r i / 2); linarith

end Nematic.Global
