-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.CompactComposition

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix ContDiff Convolution

namespace Nematic.Global

open ContinuousLinearMap

/-! Mollify the unshifted components of the director so that their values stay
in the unit cube. Testing the weak equation shows that each derivative of the
approximation is the mollification of the corresponding entry of `d.G`.

The far-field hypothesis makes those entries integrable. For each entry `g`,
the mollifications of `‖g‖` dominate the absolute values of the mollifications
of `g`. Their integrals are constant, so we can pass to the limit even with the
varying coefficient from the classical chain rule. -/

private def bump (m : ℕ) : ContDiffBump (0 : Space) :=
  let r := 1 / ((m : ℝ) + 1)
  ⟨r / 2, r, half_pos (by positivity), half_lt_self (by positivity)⟩

private def smooth (m : ℕ) (f : Space → ℝ) : Space → ℝ :=
  (bump m).normed volume ⋆[lsmul ℝ ℝ, volume] f

private theorem smooth_tendsto {f : Space → ℝ} (hf : LocallyIntegrable f) :
    ∀ᵐ x, Tendsto (fun m => smooth m f x) atTop (𝓝 (f x)) := by
  have ht : Tendsto (fun m => (bump m).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable ht (K := 2) _ hf
  exact Eventually.of_forall fun m => by
    change 1 / ((m : ℝ) + 1) ≤ 2 * (1 / ((m : ℝ) + 1) / 2)
    linarith

private theorem smooth_contDiff {f : Space → ℝ} (hf : LocallyIntegrable f) (m : ℕ) :
    ContDiff ℝ ∞ (smooth m f) :=
  (bump m).hasCompactSupport_normed.contDiff_convolution_left _
    (bump m).contDiff_normed hf

private theorem smooth_bound {f : Space → ℝ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (m : ℕ) (x : Space) : ‖smooth m f x‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le ((bump m).integrable_normed (μ := volume)) ?_).trans_eq
    (bump m).integral_normed
  filter_upwards with y
  change ‖(bump m).normed volume y * f (x - y)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((bump m).nonneg_normed y)]
  exact mul_le_of_le_one_right ((bump m).nonneg_normed _) (hf _)

private theorem smooth_norm_le {f : Space → ℝ} (hf : Integrable f) (m : ℕ) (x : Space) :
    ‖smooth m f x‖ ≤ smooth m (fun y => ‖f y‖) x := by
  have hi := ((bump m).hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (lsmul ℝ ℝ) (bump m).continuous_normed hf.norm.locallyIntegrable x
  apply norm_integral_le_of_norm_le hi
  filter_upwards with y
  change ‖(bump m).normed volume y * f (x - y)‖ ≤ (bump m).normed volume y * ‖f (x - y)‖
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg ((bump m).nonneg_normed y)]

private theorem smooth_integrable {f : Space → ℝ} (hf : Integrable f) (m : ℕ) :
    Integrable (smooth m f) :=
  (bump m).integrable_normed.integrable_convolution _ hf

private theorem integral_smooth {f : Space → ℝ} (hf : Integrable f) (m : ℕ) :
    (∫ x, smooth m f x) = ∫ x, f x := by
  rw [smooth, integral_convolution _ (bump m).integrable_normed hf, (bump m).integral_normed]
  simp

/-- Test the weak equation with a reflected translate of the bump. -/
private theorem smooth_partial {f g : Space → ℝ} {j : Fin 3}
    (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) (hw : WeakPartial f g j)
    (m : ℕ) (x : Space) :
    fderiv ℝ (smooth m f) x (axisVector j) = smooth m g x := by
  let b := (bump m).normed volume
  have hc : ContDiff ℝ ∞ b := (bump m).contDiff_normed
  have hk : HasCompactSupport b := (bump m).hasCompactSupport_normed
  let ψ := fun y => b (x - y)
  have hp : ContDiff ℝ ∞ ψ := hc.comp (contDiff_const.sub contDiff_id)
  have hs : HasCompactSupport ψ := hk.comp_homeomorph (Homeomorph.subLeft x)
  have hd (y : Space) : fderiv ℝ ψ y (axisVector j) =
      -fderiv ℝ b (x - y) (axisVector j) := by
    have ht := ((hc.differentiable (by simp) (x - y)).hasFDerivAt).comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
    change fderiv ℝ (b ∘ (fun z => x - z)) y (axisVector j) = _
    rw [ht.fderiv]
    simp
  have hi : Integrable (fun y => f y * fderiv ℝ ψ y (axisVector j)) :=
    hf.integrable_smul_right_of_hasCompactSupport
      ((hp.continuous_fderiv (by simp)).clm_apply continuous_const) (hs.fderiv_apply ℝ _)
  have hj : Integrable (fun y => g y * ψ y) :=
    hg.integrable_smul_right_of_hasCompactSupport hp.continuous hs
  have h := hw ψ hp hs
  rw [integral_add hi hj, add_eq_zero_iff_neg_eq] at h
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have he := (hk.hasFDerivAt_convolution_left L (hc.of_le (by simp)) hf x).fderiv
  have hint := ((hk.fderiv ℝ).convolutionExists_left (L.precompL Space)
    (hc.continuous_fderiv (by simp)) hf x).integrable_swap
  change fderiv ℝ (b ⋆[L, volume] f) x (axisVector j) = (b ⋆[L, volume] g) x
  rw [he, convolution_eq_swap, ContinuousLinearMap.integral_apply hint, convolution_eq_swap]
  calc
    _ = - ∫ y, f y * fderiv ℝ ψ y (axisVector j) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with y
      change fderiv ℝ b (x - y) (axisVector j) * f y = _
      rw [hd]
      ring
    _ = _ := by
      rw [h]
      apply integral_congr_ae
      filter_upwards with y
      exact mul_comm _ _

/-- Truncate a nonnegative sequence by its limit. Dominated convergence gives
a lower estimate for its integrals converging to the integral of the limit. -/
private theorem lower_estimate {u : ℕ → Space → ℝ} {f : Space → ℝ}
    (hu : ∀ m, Integrable (u m)) (hf : Integrable f)
    (hn : ∀ m x, 0 ≤ u m x) (ht : ∀ᵐ x, Tendsto (fun m => u m x) atTop (𝓝 (f x))) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (∫ x, f x)) ∧ ∀ m, a m ≤ ∫ x, u m x := by
  let w := fun m x => min (u m x) (f x)
  have hi (m : ℕ) : Integrable (w m) := (hu m).inf hf
  refine ⟨fun m => ∫ x, w m x, ?_, fun m => integral_mono (hi m) (hu m)
    (fun x => min_le_left _ _)⟩
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun m => (hi m).aestronglyMeasurable) hf.norm
  · intro m
    filter_upwards with x
    unfold w
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    exact ⟨le_min ((neg_nonpos.mpr (abs_nonneg _)).trans (hn _ _)) (neg_abs_le _),
      (min_le_right _ _).trans (le_abs_self _)⟩
  · filter_upwards [ht] with x hx
    simpa only [min_self] using hx.min (tendsto_const_nhds (x := f x))

/-- Apply the lower estimate to both `b m + u m` and `b m - u m` to squeeze
the integral of `u m` between sequences with the same limit. -/
private theorem varying_domination {u b : ℕ → Space → ℝ} {f g : Space → ℝ}
    (hu : ∀ m, Integrable (u m)) (hf : Integrable f)
    (hb : ∀ m, Integrable (b m)) (hg : Integrable g)
    (hle : ∀ m x, ‖u m x‖ ≤ b m x)
    (ht : ∀ᵐ x, Tendsto (fun m => u m x) atTop (𝓝 (f x)))
    (hs : ∀ᵐ x, Tendsto (fun m => b m x) atTop (𝓝 (g x)))
    (hi : Tendsto (fun m => ∫ x, b m x) atTop (𝓝 (∫ x, g x))) :
    Tendsto (fun m => ∫ x, u m x) atTop (𝓝 (∫ x, f x)) := by
  obtain ⟨a, ha, hlow⟩ := lower_estimate (fun m => (hb m).add (hu m)) (hg.add hf)
    (fun m x => neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (hle m x))) (by
      filter_upwards [hs, ht] with x hx hy using hx.add hy)
  obtain ⟨c, hc, hupp⟩ := lower_estimate (fun m => (hb m).sub (hu m)) (hg.sub hf)
    (fun m x => sub_nonneg.mpr ((le_abs_self _).trans (hle m x))) (by
      filter_upwards [hs, ht] with x hx hy using hx.sub hy)
  rw [integral_add' hg hf] at ha
  rw [integral_sub' hg hf] at hc
  have h₁ := ha.sub hi
  have h₂ := hi.sub hc
  rw [add_sub_cancel_left] at h₁
  rw [sub_sub_cancel] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ ?_ ?_
  · intro m
    have h := hlow m
    rw [integral_add' (hb m) (hu m)] at h
    exact sub_le_iff_le_add'.mpr h
  · intro m
    have h := hupp m
    rw [integral_sub' (hb m) (hu m)] at h
    exact le_sub_comm.mp h

/-- A bounded multiplier may vary with the mollification scale. The dominating
function uses the mollification of the norm, which has exactly constant mass. -/
private theorem smooth_mul_limit {g : Space → ℝ} {a : ℕ → Space → ℝ}
    {k : Space → ℝ} {C : ℝ}
    (hg : Integrable g) (ha : ∀ m, Continuous (a m)) (hk : Integrable (fun x => g x * k x))
    (hb : ∀ m x, ‖a m x‖ ≤ C) (ht : ∀ᵐ x, Tendsto (fun m => a m x) atTop (𝓝 (k x))) :
    Tendsto (fun m => ∫ x, smooth m g x * a m x) atTop (𝓝 (∫ x, g x * k x)) := by
  refine varying_domination (fun m => (smooth_integrable hg m).mul_bdd
    (ha m).aestronglyMeasurable (Eventually.of_forall (hb m))) hk
    (fun m => (smooth_integrable hg.norm m).mul_const C) (hg.norm.mul_const C) ?_ ?_ ?_ ?_
  · intro m x
    rw [norm_mul]
    exact mul_le_mul (smooth_norm_le hg m x) (hb m x) (norm_nonneg _)
      ((norm_nonneg _).trans (smooth_norm_le hg m x))
  · filter_upwards [smooth_tendsto hg.locallyIntegrable, ht] with x hx hy using hx.mul hy
  · filter_upwards [smooth_tendsto hg.norm.locallyIntegrable] with x hx using hx.mul_const C
  · simp_rw [integral_mul_const, integral_smooth hg.norm]
    exact tendsto_const_nhds

variable {d : Director} {v : Coord} {K : Set Space}

private theorem n_loc (hd : Sobolev d v) (i : Fin 3) :
    LocallyIntegrable (fun x => d.n x i) := by
  have h := ((hd.value i).locallyIntegrable (by norm_num)).add (locallyIntegrable_const (v i))
  simpa only [Pi.add_def, sub_add_cancel] using h

private theorem n_meas (hd : Sobolev d v) : AEStronglyMeasurable d.n volume :=
  (aemeasurable_pi_iff.mpr fun i =>
    (n_loc hd i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable

private theorem grad_integrable (hd : Sobolev d v) (hK : IsCompact K)
    (hv : ∀ᵐ x, x ∉ K → d.n x = v) (i j : Fin 3) : Integrable (fun x => d.G x i j) := by
  have hi := ((hd.grad i j).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
  apply hi.integrable_of_ae_notMem_eq_zero
  filter_upwards [hd.gradient_zero hK hv] with x hx h
  rw [hx h]
  rfl

private theorem n_bound (d : Director) (x : Space) : ‖d.n x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    Pullback.component_le (d.frame x).unit i

private def approx (d : Director) (m : ℕ) (x : Space) : Coord :=
  fun i => smooth m (fun y => d.n y i) x

private theorem approx_bound (d : Director) (m : ℕ) (x : Space) : ‖approx d m x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    smooth_bound (fun y => Pullback.component_le (d.frame y).unit i) m x

private theorem approx_tendsto (hd : Sobolev d v) :
    ∀ᵐ x, Tendsto (fun m => approx d m x) atTop (𝓝 (d.n x)) := by
  filter_upwards [ae_all_iff.mpr (fun i => smooth_tendsto (n_loc hd i))] with x hx
  exact tendsto_pi_nhds.mpr hx

private theorem approx_diff (hd : Sobolev d v) (m : ℕ) :
    Differentiable ℝ (approx d m) :=
  differentiable_pi.mpr fun i => (smooth_contDiff (n_loc hd i) m).differentiable (by simp)

private theorem approx_partial (hd : Sobolev d v) (m : ℕ) (x : Space) (i j : Fin 3) :
    (fderiv ℝ (approx d m) x (axisVector j)) i = smooth m (fun y => d.G y i j) x := by
  have hg := (hd.grad i j).locallyIntegrable (by norm_num)
  have hw : WeakPartial (fun y => d.n y i) (fun y => d.G y i j) j := by
    simpa only [sub_neg_eq_add, sub_add_cancel] using
      (hd.weak i j).sub_const ((hd.value i).locallyIntegrable (by norm_num)) hg (-(v i))
  have h := smooth_partial (n_loc hd i) hg hw m x
  change fderiv ℝ (fun y => approx d m y i) x (axisVector j) = _ at h
  rw [fderiv_apply (approx_diff hd m x) i] at h
  exact h

private theorem unit_bound {H : Coord → ℝ} (hc : Continuous H) :
    ∃ C : ℝ, ∀ y : Coord, ‖y‖ ≤ 1 → ‖H y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Coord) 1).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨C, fun y hy => hC y (mem_closedBall_zero_iff.mpr hy)⟩

private theorem value_memLp (hd : Sobolev d v) (hK : IsCompact K)
    (hv : ∀ᵐ x, x ∉ K → d.n x = v) {H : Coord → ℝ} (hc : Continuous H) (hz : H v = 0) :
    MemLp (fun x => H (d.n x)) 2 := by
  obtain ⟨C, hC⟩ := unit_bound hc
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hi : MemLp (fun x => H (d.n x)) 2 (volume.restrict K) :=
    MemLp.of_bound (hc.comp_aestronglyMeasurable (n_meas hd)).restrict C
      (Eventually.of_forall fun x => hC _ (n_bound d x))
  apply ((memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hi).ae_eq
  filter_upwards [hv] with x hx
  by_cases h : x ∈ K
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h, hx h, hz]

private theorem grad_term_memLp (hd : Sobolev d v) {H : Coord → ℝ} (hc : Continuous H)
    (i j : Fin 3) : MemLp (fun x => d.G x i j * H (d.n x)) 2 := by
  obtain ⟨C, hC⟩ := unit_bound hc
  have htop := memLp_top_of_bound (hc.comp_aestronglyMeasurable (n_meas hd)) C
    (Eventually.of_forall fun x => hC _ (n_bound d x))
  exact (hd.grad i j).mul htop

private theorem value_limit (hd : Sobolev d v) {H : Coord → ℝ} (hc : Continuous H)
    {ψ : Space → ℝ} (hψ : Integrable ψ) :
    Tendsto (fun m => ∫ x, H (approx d m x) * ψ x) atTop
      (𝓝 (∫ x, H (d.n x) * ψ x)) := by
  obtain ⟨C, hC⟩ := unit_bound hc
  refine tendsto_integral_of_dominated_convergence (fun x => C * ‖ψ x‖)
    (fun m => (hc.comp (approx_diff hd m).continuous).aestronglyMeasurable.mul
      hψ.aestronglyMeasurable) (hψ.norm.const_mul C) ?_ ?_
  · intro m
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _ (approx_bound d m x)) (norm_nonneg _)
  · filter_upwards [approx_tendsto hd] with x hx
    exact ((hc.tendsto _).comp hx).mul_const (ψ x)

private theorem grad_limit (hd : Sobolev d v) (hK : IsCompact K)
    (hv : ∀ᵐ x, x ∉ K → d.n x = v) {H : Coord → ℝ} (hc : Continuous H)
    {φ : Space → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) (i j : Fin 3) :
    Tendsto (fun m => ∫ x, smooth m (fun y => d.G y i j) x * (H (approx d m x) * φ x))
      atTop (𝓝 (∫ x, d.G x i j * (H (d.n x) * φ x))) := by
  obtain ⟨C, hC⟩ := unit_bound hc
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hφ
  refine smooth_mul_limit (C := C * B) (grad_integrable hd hK hv i j)
    (fun m => (hc.comp (approx_diff hd m).continuous).mul hφ) ?_ ?_ ?_
  · simp_rw [← mul_assoc]
    exact (grad_term_memLp hd hc i j).integrable_mul
      (show MemLp φ 2 from hφ.memLp_of_hasCompactSupport hs)
  · intro m x
    rw [norm_mul]
    have h := hC _ (approx_bound d m x)
    exact mul_le_mul h (hB x) (norm_nonneg _) ((norm_nonneg _).trans h)
  · filter_upwards [approx_tendsto hd] with x hx
    exact ((hc.tendsto _).comp hx).mul_const (φ x)

private theorem approx_ibp (hd : Sobolev d v) {H : Coord → ℝ} {A : Coord → Coord}
    (hA : Continuous A) (hH : ∀ y, HasFDerivAt H (Pullback.cov (A y)) y)
    {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (j : Fin 3) (m : ℕ) :
    (∫ x, H (approx d m x) * fderiv ℝ φ x (axisVector j)) =
      - ∑ i, ∫ x, smooth m (fun y => d.G y i j) x * (A (approx d m x) i * φ x) := by
  let u := fun x => H (approx d m x)
  have hu : Differentiable ℝ u :=
    (show Differentiable ℝ H from fun y => (hH y).differentiableAt).comp (approx_diff hd m)
  have he (x : Space) : fderiv ℝ u x (axisVector j) =
      ∑ i, smooth m (fun y => d.G y i j) x * A (approx d m x) i := by
    have h := (hH (approx d m x)).comp x (approx_diff hd m x).hasFDerivAt
    change fderiv ℝ (H ∘ approx d m) x (axisVector j) = _
    rw [h.fderiv, comp_apply, Pullback.cov_apply, dotProduct_comm, dotProduct]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * A (approx d m x) i)
      (approx_partial hd m x i j)
  have hc (i : Fin 3) : Continuous (fun x =>
      smooth m (fun y => d.G y i j) x * A (approx d m x) i) :=
    (smooth_contDiff ((hd.grad i j).locallyIntegrable (by norm_num)) m).continuous.mul
      ((continuous_apply i).comp (hA.comp (approx_diff hd m).continuous))
  have hi : Integrable (fun x => fderiv ℝ u x (axisVector j) * φ x) := by
    simp_rw [he]
    exact ((continuous_finsetSum _ fun i _ => hc i).mul hφ.continuous).integrable_of_hasCompactSupport
      hs.mul_left
  have hj : Integrable (fun x => u x * fderiv ℝ φ x (axisVector j)) :=
    (hu.continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ _).mul_left
  have hk : Integrable (fun x => u x * φ x) :=
    (hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := u) (g := φ)
    (v := axisVector j) hi hj hk (fun x _ => hu x) (fun x _ => hφ.differentiable (by simp) x)]
  simp_rw [he, Finset.sum_mul]
  have hterm (i : Fin 3) : Integrable (fun x =>
      smooth m (fun y => d.G y i j) x * A (approx d m x) i * φ x) :=
    ((hc i).mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
  rw [integral_finsetSum _ (fun i _ => hterm i)]
  simp only [mul_assoc]

/-- The whole-space chain rule for a director equal to a constant outside
a compact set. Only the weak partial derivatives in `Sobolev` are used. -/
theorem compactComposition : CompactComposition := by
  intro d v K hd hK hv F A _ hA hF
  let H := fun y => F y - F v
  have hH (y : Coord) : HasFDerivAt H (Pullback.cov (A y)) y :=
    (hF y).sub_const (F v)
  have hc : Continuous H := continuous_iff_continuousAt.mpr fun y => (hH y).continuousAt
  have hval := value_memLp hd hK hv hc (sub_self _)
  have ha (i : Fin 3) : Continuous (fun y => A y i) := (continuous_apply i).comp hA
  refine ⟨hval, fun j => ?_⟩
  have hgrad : MemLp (fun x => ∑ i, d.G x i j * A (d.n x) i) 2 :=
    memLp_finsetSum _ fun i _ => grad_term_memLp hd (ha i) i j
  refine ⟨hgrad, fun φ hφ hs => ?_⟩
  let δ := fun x => fderiv ℝ φ x (axisVector j)
  have hδ : Continuous δ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsδ : HasCompactSupport δ := hs.fderiv_apply ℝ _
  have ht : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hs
  have htδ : MemLp δ 2 := hδ.memLp_of_hasCompactSupport hsδ
  have h₁ := value_limit hd hc (hδ.integrable_of_hasCompactSupport hsδ)
  have h₂ := (tendsto_finsetSum Finset.univ fun i _ =>
    grad_limit hd hK hv (ha i) hφ.continuous hs i j).neg
  have hid := tendsto_nhds_unique
    (h₁.congr (approx_ibp hd hA hH hφ hs j)) h₂
  change (∫ x, H (d.n x) * δ x + (∑ i, d.G x i j * A (d.n x) i) * φ x) = 0
  have hi : Integrable (fun x => H (d.n x) * δ x) := hval.integrable_mul htδ
  have hg : Integrable (fun x => (∑ i, d.G x i j * A (d.n x) i) * φ x) :=
    hgrad.integrable_mul ht
  rw [integral_add hi hg, add_eq_zero_iff_eq_neg]
  simp_rw [Finset.sum_mul]
  have hterm (i : Fin 3) : Integrable (fun x => d.G x i j * A (d.n x) i * φ x) :=
    (grad_term_memLp hd (ha i) i j).integrable_mul ht
  rw [integral_finsetSum _ (fun i _ => hterm i)]
  simpa only [mul_assoc] using hid

end Nematic.Global
