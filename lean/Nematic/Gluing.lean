-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.RelativeDegreeData

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Real Topology Matrix

namespace Nematic.Cylinder
open RelativeDegree

namespace Gluing

variable {R : ℝ} {μ : Measure Plane} {a : ℕ → SmoothSphereDisk R} {u : DiskMap}

private def cross : Coord →L[ℝ] Coord →L[ℝ] Coord :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (crossProduct (R := ℝ))).toContinuousLinearMap

private def dot : Coord →L[ℝ] Coord →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (dotProductBilin ℝ ℝ : Coord →ₗ[ℝ] Coord →ₗ[ℝ] ℝ)).toContinuousLinearMap

private theorem partial_memLp (a : SmoothSphereDisk R) (i : Fin 2) :
    MemLp (fun p => fderiv ℝ a.n p (EuclideanSpace.single i 1)) 2 (area R) := by
  have hc : Continuous (fun p => fderiv ℝ a.n p (EuclideanSpace.single i 1)) :=
    (a.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  exact ((hc.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall

private theorem limit_memLp {X : ℕ → Plane → Coord} {x : Plane → Coord}
    (hX : ∀ m, MemLp (X m) 2 μ)
    (hx : Tendsto (fun m => eLpNorm (X m - x) 2 μ) atTop (𝓝 0)) :
    MemLp x 2 μ := by
  obtain ⟨m, hm⟩ := (hx.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have hd : MemLp (X m - x) 2 μ := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr hm
  simpa only [sub_sub_cancel] using (hX m).sub hd

private def minors (v : DiskMap) (p : Plane) := cross (v.dx p) (v.dy p)

/-- Hölder's bilinear map L² × L² → L¹ gives strong convergence of the
three signed minors together, with no pointwise assumption on the gradients. -/
private theorem minors_limit (h : DiskH1Limit R (fun m => (a m).toDiskMap) u) :
    Integrable (minors u) (area R) ∧
    (∀ m, Integrable (minors (a m).toDiskMap) (area R)) ∧
    Tendsto (fun m => eLpNorm (minors (a m).toDiskMap - minors u) 1 (area R))
      atTop (𝓝 0) := by
  have hX : ∀ m, MemLp (a m).toDiskMap.dx 2 (area R) := fun m => partial_memLp (a m) 0
  have hY : ∀ m, MemLp (a m).toDiskMap.dy 2 (area R) := fun m => partial_memLp (a m) 1
  have hx := limit_memLp hX h.dx
  have hy := limit_memLp hY h.dy
  have tx := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hX _ hx).mpr h.dx
  have ty := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hY _ hy).mpr h.dy
  have hc {x y : Plane → Coord} (hx : MemLp x 2 (area R)) (hy : MemLp y 2 (area R)) :
      cross.holderL (area R) 2 2 1 (hx.toLp x) (hy.toLp y) =ᵐ[area R]
        fun p => cross (x p) (y p) := by
    refine (cross.coeFn_holder (r := 1) (hx.toLp x) (hy.toLp y)).trans ?_
    filter_upwards [hx.coeFn_toLp, hy.coeFn_toLp] with p hxp hyp
    rw [hxp, hyp]
  refine ⟨memLp_one_iff_integrable.mp (cross.memLp_of_bilin 1 hx hy),
    fun m => memLp_one_iff_integrable.mp (cross.memLp_of_bilin 1 (hX m) (hY m)), ?_⟩
  have ht := ((cross.holderL (area R) 2 2 1).continuous₂.tendsto _).comp
    (tx.prodMk_nhds ty)
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ht).congr' ?_
  exact Eventually.of_forall fun m =>
    eLpNorm_congr_ae ((hc (hX m) (hY m)).sub (hc hx hy))

/- The weight is the linear functional z ↦ F(y) (y · z). Its operator
norm stays bounded on the target sphere even when F is unbounded on ℝ³. -/
private theorem weight_bound {W : Coord → Coord →L[ℝ] ℝ} (hW : Continuous W)
    (a : ℕ → SmoothSphereDisk R) :
    ∃ C : ℝ, ∀ m, ∀ᵐ p ∂area R, ‖W ((a m).n p)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Coord) 1).exists_bound_of_continuousOn
    hW.continuousOn
  refine ⟨C, fun m => ?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) (s := disk R)
    measurableSet_ball] with p hp
  apply hC
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  have hu := (a m).unit p (Metric.ball_subset_closedBall hp)
  intro i
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
  fin_cases i <;> simp only [Fin.reduceFinMk] <;>
    nlinarith [sq_nonneg ((a m).n p 0), sq_nonneg ((a m).n p 1), sq_nonneg ((a m).n p 2)]

private theorem weighted_integrable {w : Plane → Coord →L[ℝ] ℝ} {z : Plane → Coord}
    {C : ℝ} (hw : Continuous w) (hb : ∀ᵐ p ∂μ, ‖w p‖ ≤ C) (hz : Integrable z μ) :
    Integrable (fun p => w p (z p)) μ := by
  apply (hz.norm.const_mul C).mono'
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
      hw.aestronglyMeasurable hz.aestronglyMeasurable
  · exact hb.mono fun p hp => (w p).le_of_opNorm_le hp _

/-- A uniformly bounded multiplier preserves an L¹ error tending to zero. -/
private theorem weighted_error {w : ℕ → Plane → Coord →L[ℝ] ℝ} {d : ℕ → Plane → Coord}
    {C : ℝ} (hw : ∀ m, Continuous (w m)) (hb : ∀ m, ∀ᵐ p ∂μ, ‖w m p‖ ≤ C)
    (hd : ∀ m, Integrable (d m) μ)
    (ht : Tendsto (fun m => eLpNorm (d m) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ p, w m p (d m p) ∂μ) atTop (𝓝 0) := by
  have hi := fun m => weighted_integrable (hw m) (hb m) (hd m)
  have hC := ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.ofReal_ne_top (r := C)))
  rw [mul_zero] at hC
  have he : Tendsto (fun m => eLpNorm ((fun p => w m p (d m p)) - (0 : Plane → ℝ)) 1 μ)
      atTop (𝓝 0) := by
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC
      (fun _ => zero_le) fun m => ?_
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hi m).aestronglyMeasurable
      ((hb m).mono fun p hp => (w m p).le_of_opNorm_le hp _) 1
  simpa using tendsto_integral_of_L1' (0 : Plane → ℝ) (Eventually.of_forall hi) he

/-- With the limiting minors fixed, use a.e. convergence of values along
a further subsequence of every subsequence. The majorant is C times the
norm of the limiting minors and is independent of the approximants. -/
private theorem fixed_minors {W : Coord → Coord →L[ℝ] ℝ} (hW : Continuous W)
    (h : DiskH1Limit R (fun m => (a m).toDiskMap) u)
    {C : ℝ} (hb : ∀ m, ∀ᵐ p ∂area R, ‖W ((a m).n p)‖ ≤ C)
    (hi : Integrable (minors u) (area R)) :
    Tendsto (fun m => ∫ p, W ((a m).n p) (minors u p) ∂area R) atTop
      (𝓝 (∫ p, W (u.n p) (minors u p) ∂area R)) := by
  have hv : TendstoInMeasure (area R) (fun m => (a m).n) atTop u.n :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero h.values
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨t, _, ha⟩ := (hv.comp hs).exists_seq_tendsto_ae
  refine ⟨t, tendsto_integral_of_dominated_convergence (fun p => C * ‖minors u p‖)
    (fun m => (weighted_integrable (hW.comp (a (s (t m))).smooth.continuous)
      (hb (s (t m))) hi).aestronglyMeasurable) (hi.norm.const_mul C) ?_ ?_⟩
  · exact fun m => (hb (s (t m))).mono fun p hp => (W _).le_of_opNorm_le hp _
  · filter_upwards [ha] with p hp
    exact ((hW.clm_apply (continuous_const (y := minors u p))).tendsto _).comp hp

/-- Dividing by the nonzero sphere area gives a convergent sequence of
integers in ℝ. Closedness puts its limit in ℤ and discreteness fixes the tail. -/
private theorem degree_stable {k : ℕ → ℤ} {x : ℝ}
    (ht : Tendsto (fun m => (k m : ℝ) * (4 * π)) atTop (𝓝 x)) :
    ∃ j : ℤ, ∀ᶠ m in atTop, k m = j := by
  have hk : Tendsto (fun m => (k m : ℝ)) atTop (𝓝 (x / (4 * π))) := by
    refine (ht.div_const _).congr' (Eventually.of_forall fun m => ?_)
    exact mul_div_cancel_right₀ _ (by positivity)
  obtain ⟨j, hj⟩ := Real.isClosed_range_intCast.mem_of_tendsto hk
    (Eventually.of_forall fun m => ⟨k m, rfl⟩)
  rw [← hj] at hk
  have hj' : Tendsto k atTop (𝓝 j) := Real.isClosedEmbedding_intCast.tendsto_nhds_iff.mpr hk
  rw [nhds_discrete, tendsto_pure] at hj'
  exact ⟨j, hj'⟩

end Gluing

open Gluing

/-- Continuity of the weighted pullback integral along the full sequence of
smooth charts converging strongly in H¹. -/
theorem DiskH1Limit.tendsto_pull {R : ℝ} {a : ℕ → SmoothSphereDisk R} {u : DiskMap}
    (h : DiskH1Limit R (fun m => (a m).toDiskMap) u) {F : Coord → ℝ} (hF : Continuous F) :
    Tendsto (fun m => (a m).toDiskMap.pull R F) atTop (𝓝 (u.pull R F)) := by
  let W : Coord → Coord →L[ℝ] ℝ := fun y => F y • dot y
  have hW : Continuous W := hF.smul dot.continuous
  obtain ⟨C, hb⟩ := weight_bound hW a
  obtain ⟨hi, hI, ht⟩ := minors_limit h
  have hw (m : ℕ) : Continuous (fun p => W ((a m).n p)) :=
    hW.comp (a m).smooth.continuous
  have he := weighted_error hw hb (fun m => (hI m).sub hi) ht
  have hl := he.add (fixed_minors hW h hb hi)
  rw [zero_add] at hl
  refine hl.congr' (Eventually.of_forall fun m => ?_)
  rw [← integral_add (weighted_integrable (hw m) (hb m) ((hI m).sub hi))
    (weighted_integrable (hw m) (hb m) hi)]
  simp only [Pi.sub_apply, map_sub, sub_add_cancel]
  rfl

/-- The degree identity for equal-trace H¹ disks follows from smooth pair
density and the classical smooth formula. Testing with 1 fixes one integer
before passing to an arbitrary continuous test. -/
theorem gluedDegree (h : SmoothPairDensity) (hs : SmoothPairDegree) :
    RelativeDegree.GluedDegree := by
  intro R hr u v hu hv huv
  obtain ⟨a, b, hab, ha, hb⟩ := h R hr u v hu hv huv
  choose k hk using fun m => hs R hr (a m) (b m) (hab m)
  have ht (F : Coord → ℝ) (hF : Continuous F) :=
    (ha.tendsto_pull hF).sub (hb.tendsto_pull hF)
  have h1 := ht (fun _ => 1) continuous_const
  simp only [fun m => hk m (fun _ => 1) continuous_const, integral_const,
    Sphere.area_univ, smul_eq_mul, mul_one] at h1
  obtain ⟨j, hj⟩ := degree_stable h1
  refine ⟨j, fun F hF =>
    tendsto_nhds_unique_of_eventuallyEq (ht F hF) tendsto_const_nhds ?_⟩
  filter_upwards [hj] with m hm
  exact (hk m F hF).trans (by rw [hm])

end Nematic.Cylinder
