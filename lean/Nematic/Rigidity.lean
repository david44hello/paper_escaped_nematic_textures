-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SharpnessBody

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology ContDiff Convolution

namespace Nematic.Sharpness.Genuine

variable {D : Body} {f : Scalar}

/-! On the concentric half of any ball in the region, the mollifications are
constant once the support radius is smaller than half the ball's radius.
Connectedness propagates eventual equality to any pair of points before we
pass to the almost everywhere limit. -/

open ContinuousLinearMap

private def ZeroWeakGradient (Ω : Set Space) (u : Space → ℝ) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin 3, (∫ y, fderiv ℝ φ y (EuclideanSpace.single i 1) * u y) = 0

private def bump (m : ℕ) : ContDiffBump (0 : Space) :=
  let r := 1 / ((m : ℝ) + 1)
  ⟨r / 2, r, half_pos (by positivity), half_lt_self (by positivity)⟩

private def smooth (u : Space → ℝ) (m : ℕ) : Space → ℝ :=
  (bump m).normed volume ⋆[lsmul ℝ ℝ, volume] u

private theorem radius_tendsto : Tendsto (fun m => (bump m).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {Ω : Set Space} {u : Space → ℝ}

private theorem smooth_tendsto (hu : LocallyIntegrable u) :
    ∀ᵐ x, Tendsto (fun m => smooth u m x) atTop (𝓝 (u x)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    radius_tendsto (K := 2) _ hu
  exact Eventually.of_forall fun m => by
    change 1 / ((m : ℝ) + 1) ≤ 2 * (1 / ((m : ℝ) + 1) / 2)
    linarith

/-- Only use the weak identity when the reflected bump stays inside the region. -/
private theorem smooth_fderiv (hu : LocallyIntegrable u) (hw : ZeroWeakGradient Ω u)
    {m : ℕ} {x : Space} (hx : Metric.closedBall x (bump m).rOut ⊆ Ω) :
    fderiv ℝ (smooth u m) x = 0 := by
  let b := (bump m).normed volume
  have hb : ContDiff ℝ ∞ b := (bump m).contDiff_normed
  have hk : HasCompactSupport b := (bump m).hasCompactSupport_normed
  let ψ := fun y => b (x - y)
  have hp : ContDiff ℝ ∞ ψ := hb.comp (contDiff_const.sub contDiff_id)
  have hs : tsupport ψ ⊆ Ω := by
    refine Subset.trans (closure_minimal ?_ Metric.isClosed_closedBall) hx
    intro y hy
    have hy' : x - y ∈ tsupport b := subset_tsupport b hy
    rw [show tsupport b = _ from (bump m).tsupport_normed_eq, Metric.mem_closedBall,
      dist_zero_right] at hy'
    rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (lsmul ℝ ℝ).flip
  have hd := hk.hasFDerivAt_convolution_right L hu (hb.of_le (by simp)) x
  rw [smooth, ← convolution_flip, hd.fderiv]
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have he (y : Space) : fderiv ℝ ψ y (EuclideanSpace.single i 1) =
      -fderiv ℝ b (x - y) (EuclideanSpace.single i 1) := by
    have ht := (hb.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
    change fderiv ℝ (b ∘ (fun z => x - z)) y _ = _
    rw [ht.fderiv]
    simp
  have hi := hw ψ hp (hk.comp_homeomorph (Homeomorph.subLeft x)) hs i
  simp only [he, neg_mul, integral_neg, neg_eq_zero] at hi
  change (u ⋆[L.precompR Space, volume] fderiv ℝ b) x (EuclideanSpace.single i 1) = 0
  rw [convolution_precompR_apply L hu (hk.fderiv ℝ) (hb.continuous_fderiv (by simp))]
  exact hi

private theorem smooth_eventually_eq (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hu : LocallyIntegrable u) (hw : ZeroWeakGradient Ω u)
    {x y : Space} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    (fun m => smooth u m x) =ᶠ[atTop] (fun m => smooth u m y) := by
  refine hc.induction₂ (fun p q => (fun m => smooth u m p) =ᶠ[atTop] (fun m => smooth u m q))
    ?_ (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hx hy
  intro p hp
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho p hp
  have hr' := half_pos hr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hr')] with q hq
  filter_upwards [radius_tendsto.eventually (gt_mem_nhds hr')] with m hm
  have hd : ContDiff ℝ ∞ (smooth u m) :=
    (bump m).hasCompactSupport_normed.contDiff_convolution_left _
      (bump m).contDiff_normed hu
  refine Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p (r / 2)).isPreconnected
    (hd.differentiable (by simp)).differentiableOn ?_ (Metric.mem_ball_self hr') hq
  intro z hz
  refine smooth_fderiv hu hw (Subset.trans (Metric.closedBall_subset_ball' ?_) hsub)
  exact (add_lt_add hm (Metric.mem_ball.mp hz)).trans_eq (add_halves r)

private theorem gradient_zero (hf : f.H1 D) (hz : f.cost D = 0) :
    ∀ᵐ x ∂D.μ, ∀ i, f.g x i = 0 := by
  have hg : f.grad =ᵐ[D.μ] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg (f.g x i)))
      (Scalar.grad_integrable hf)).mp hz
  filter_upwards [hg] with x hx i
  have hi : (f.g x i)^2 ≤ f.grad x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (f.g x j)) (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (hi.trans_eq hx) (sq_nonneg _))

/-- Boundedness makes the zero extension integrable. We test its weak gradient
only inside the region, where the boundary term vanishes for any trace. -/
private theorem value_constant (hD : Genuine D) (hf : f.H1 D)
    (hg : ∀ᵐ x ∂D.μ, ∀ i, f.g x i = 0) : ∃ c : ℝ, ∀ᵐ x ∂D.μ, f.val x = c := by
  let : IsFiniteMeasure D.μ := isFiniteMeasure_restrict.mpr hD.bounded.measure_lt_top.ne
  let u := D.region.indicator f.val
  have hu : Integrable u :=
    (integrable_indicator_iff hD.isOpen.measurableSet).mpr (hf.1.integrable (by norm_num))
  have hw : ZeroWeakGradient D.region u := by
    intro φ hφ hs hsub i
    have hi : (∫ x in D.region, fderiv ℝ φ x (EuclideanSpace.single i 1) * f.val x) = 0 := by
      refine Eq.trans (integral_congr_ae ?_) (((hD.sobolev f).mp hf).interior φ hφ hs hsub i)
      filter_upwards [hg] with x hx
      simp [hx, mul_comm]
    rw [← integral_indicator hD.isOpen.measurableSet] at hi
    refine Eq.trans (integral_congr_ae ?_) hi
    filter_upwards with x
    exact (indicator_mul_right D.region (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1))
      f.val).symm
  have ht : ∀ᵐ x ∂D.μ, Tendsto (fun m => smooth u m x) atTop (𝓝 (f.val x)) := by
    filter_upwards [ae_restrict_of_ae (smooth_tendsto hu.locallyIntegrable),
      ae_restrict_mem hD.isOpen.measurableSet] with x hx hmem
    simpa only [show u x = f.val x from indicator_of_mem hmem _] using hx
  have hp := hD.isOpen.measure_pos volume hD.connected.nonempty
  obtain ⟨x, hx, htx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne' ht
  refine ⟨f.val x, ?_⟩
  filter_upwards [ht, ae_restrict_mem hD.isOpen.measurableSet] with y hty hy
  have he := smooth_eventually_eq hD.isOpen hD.connected.isPreconnected hu.locallyIntegrable
    hw hx hy
  exact tendsto_nhds_unique hty (htx.congr' he)

/-- Green's identity determines each component of the trace times the normal.
Unit length then recovers the scalar trace. -/
private theorem trace_constant (hD : Genuine D) (hf : f.H1 D)
    (hg : ∀ᵐ x ∂D.μ, ∀ i, f.g x i = 0) {c : ℝ} (hv : ∀ᵐ x ∂D.μ, f.val x = c) :
    ∀ᵐ x ∂D.σ, f.tr x = c := by
  let : IsFiniteMeasure D.σ := hD.finite
  have he (i : Fin 3) : ∀ᵐ x ∂D.σ, f.tr x * D.ν x i = c * D.ν x i := by
    have hn : MemLp (fun x => D.ν x i) 2 D.σ := by
      apply MemLp.of_bound hD.normal.eval 1
      filter_upwards [hD.unit] with x hx
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← hx]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (D.ν x j)) (Finset.mem_univ i)
    have hc : MemLp (fun _ : Space => c) 2 D.σ := memLp_const _
    apply ae_eq_of_integral_contDiff_smul_eq
      (hf.2.1.integrable_mul hn).locallyIntegrable (hc.integrable_mul hn).locallyIntegrable
    intro φ hφ hs
    calc
      _ = ∫ x, f.tr x * φ x * D.ν x i ∂D.σ := by
        apply integral_congr_ae
        filter_upwards with x
        change φ x * (f.tr x * D.ν x i) = _
        ring
      _ = _ := (hf.2.2.2 φ hφ hs i).symm
      _ = ∫ x, c * fderiv ℝ φ x (EuclideanSpace.single i 1) ∂D.μ := by
        apply integral_congr_ae
        filter_upwards [hv, hg] with x hx hx'
        simp [hx, hx']
      _ = _ := by
        rw [Body.μ, integral_const_mul, hD.outward φ (hφ.of_le (by simp)) i,
          ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        change c * (φ x * D.ν x i) = φ x * (c * D.ν x i)
        ring
  filter_upwards [ae_all_iff.mpr he, hD.unit] with x hx hu
  by_contra hne
  have hn (i : Fin 3) : D.ν x i = 0 := (mul_eq_mul_right_iff.mp (hx i)).resolve_left hne
  simp [hn] at hu

/-- A scalar Sobolev field of zero Dirichlet cost on a genuine body is
constant almost everywhere, with the same constant on the boundary. -/
theorem rigidity (hD : Genuine D) : Published.Rigidity D := by
  intro f hf hz
  have hg := gradient_zero hf hz
  obtain ⟨c, hv⟩ := value_constant hD hf hg
  exact ⟨c, hv, trace_constant hD hf hg hv⟩

end Nematic.Sharpness.Genuine
