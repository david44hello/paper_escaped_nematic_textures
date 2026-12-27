-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SmoothDensity

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.Cylinder
open RelativeDegree
open SurfaceTrace (Test diff)

/-! # Scalar chain rule on the closed cylinder

We use the same global C¹ continuation and L² estimates as for the disk.
The weak identity for a C¹ scalar follows by applying disk Gauss on each
horizontal slice and the fundamental theorem of calculus on axial lines.
Passing to the limit in this identity also identifies the trace. -/

namespace TraceChain

/- These measure-independent lemmas are private in DiskProduct. -/
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {U V : ℕ → X → ℝ} {u v : X → ℝ}

private theorem limit_congr (hu : L2Limit μ U u) (he : u =ᵐ[μ] v) :
    L2Limit μ U v := by
  refine ⟨hu.1.ae_eq he, hu.2.congr' (Eventually.of_forall fun n => ?_)⟩
  apply eLpNorm_congr_ae
  filter_upwards [he] with q hq
  exact congrArg (U n q - ·) hq

private theorem limit_of_bound (hu : L2Limit μ U u) (hv : MemLp v 2 μ)
    (hm : ∀ n, AEStronglyMeasurable (V n) μ) (C : ℝ)
    (hb : ∀ n q, ‖V n q - v q‖ ≤ C * ‖U n q - u q‖) : L2Limit μ V v := by
  refine ⟨hv, ?_⟩
  have ht := ENNReal.Tendsto.const_mul hu.2 (Or.inr (ENNReal.ofReal_ne_top (r := C)))
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hm n).sub hv.aestronglyMeasurable) (ae_of_all _ (hb n)) 2)

/- A uniformly bounded continuous multiplier can vary with the
approximants. Vitali applies because the products are dominated by
a fixed multiple of a strongly convergent sequence. -/
private theorem limit_mul [IsFiniteMeasure μ] (hu : L2Limit μ U u) (hv : L2Limit μ V v)
    (hU : ∀ n, MemLp (U n) 2 μ) (hV : ∀ n, MemLp (V n) 2 μ)
    {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hb : ∀ t, ‖g t‖ ≤ C) :
    L2Limit μ (fun n q => g (U n q) * V n q) (fun q => g (u q) * v q) := by
  have bound (s t : ℝ) : ‖g s * t‖ ≤ ‖C * t‖ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hb s).trans (le_abs_self _)) (norm_nonneg _)
  have hm (n : ℕ) : AEStronglyMeasurable (fun q => g (U n q) * V n q) μ :=
    (hg.comp_aestronglyMeasurable (hU n).aestronglyMeasurable).mul (hV n).aestronglyMeasurable
  have hl : MemLp (fun q => g (u q) * v q) 2 μ :=
    (hv.1.const_mul C).mono ((hg.comp_aestronglyMeasurable hu.1.aestronglyMeasurable).mul
      hv.1.aestronglyMeasurable)
      (ae_of_all _ fun q => bound _ _)
  have hs : L2Limit μ (fun n q => C * V n q) (fun q => C * v q) := by
    refine limit_of_bound hv (hv.1.const_mul C)
      (fun n => ((hV n).const_mul C).aestronglyMeasurable) ‖C‖ ?_
    intro n q
    rw [← mul_sub, norm_mul]
  refine ⟨hl, tendsto_Lp_finite_of_tendstoInMeasure (by norm_num) (by norm_num) hm hl ?_ ?_⟩
  · have hi := unifIntegrable_of_tendsto_Lp (by norm_num) (by norm_num)
      (fun n => (hV n).const_mul C) hs.1 hs.2
    exact hi.ae_mono hm fun n => ae_of_all _ fun q => eNorm_le_iff_norm_le.mpr (bound _ _)
  · have tu : TendstoInMeasure μ U atTop u :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hu.2
    have tv : TendstoInMeasure μ V atTop v :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hv.2
    apply (exists_seq_tendstoInMeasure_atTop_iff hm).mpr
    intro k hk
    obtain ⟨l, hl', ha⟩ := (tu.comp hk.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨m, hm', hd⟩ := (tv.comp (hk.comp hl').tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨l ∘ m, hl'.comp hm', ?_⟩
    filter_upwards [ha, hd] with q hq hq'
    exact (hg.continuousAt.tendsto.comp (hq.comp hm'.tendsto_atTop)).mul hq'

/-- Continue along the endpoint tangents by integrating the derivative
held constant beyond the two endpoints. -/
private theorem extend_chain {P h : ℝ → ℝ} (hp : Chain P h) :
    ∃ (F g : ℝ → ℝ) (C : ℝ), Continuous g ∧ (∀ t, ‖g t‖ ≤ C) ∧
      (∀ t, HasDerivAt F (g t) t) ∧ EqOn F P (Icc (-1) 1) ∧ EqOn g h (Icc (-1) 1) := by
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  let r := projIcc (-1) 1 hab
  let g := fun t => h (r t)
  have hg : Continuous g := hp.1.comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) fun t => (r t).property
  have he : EqOn g h (Icc (-1) 1) := by
    intro t ht
    simp [g, r, projIcc_of_mem, ht]
  obtain ⟨C, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hp.1
  let F := fun t => P 0 + ∫ s in (0:ℝ)..t, g s
  refine ⟨F, g, C, hg, fun t => hc _ (r t).property, ?_, ?_, he⟩
  · intro t
    exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _
  · intro t ht
    have hd (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt P (g s) s := by
      have hst := uIcc_subset_Icc (show (0:ℝ) ∈ Icc (-1) 1 by norm_num) ht hs
      rw [he hst]
      exact hp.2 s hst
    unfold F
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable _ _)]
    exact add_sub_cancel _ _

private theorem limit_comp [IsFiniteMeasure μ] (hu : L2Limit μ U u)
    (hU : ∀ n, MemLp (U n) 2 μ) (hrange : ∀ᵐ q ∂μ, u q ∈ Icc (-1:ℝ) 1)
    {F g : ℝ → ℝ} {C : ℝ} (hd : ∀ t, HasDerivAt F (g t) t) (hb : ∀ t, ‖g t‖ ≤ C) :
    L2Limit μ (fun n => F ∘ U n) (F ∘ u) := by
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have h : MemLp (F ∘ u) 2 μ := MemLp.of_bound
    (hf.comp_aestronglyMeasurable hu.1.aestronglyMeasurable) M (hrange.mono fun q hq => hM _ hq)
  refine limit_of_bound hu h (fun n => hf.comp_aestronglyMeasurable
    (hU n).aestronglyMeasurable) C ?_
  intro n q
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) (mem_univ (u q)) (mem_univ (U n q))

/- Pairing and surface measure lemmas, private in CylinderMixed. -/
variable {R L : ℝ} {φ : Space → ℝ}

private theorem prod_int {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x => f x * g x) μ :=
  memLp_one_iff_integrable.mp (hf.mul hg)

private theorem pairing {X : Type} [MeasurableSpace X] {μ : Measure X}
    {u : ℕ → X → ℝ} {f g : X → ℝ} (hu : L2Limit μ u f) (hi : ∀ n, MemLp (u n) 2 μ)
    (hg : MemLp g 2 μ) :
    Tendsto (fun n => ∫ x, u n x * g x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hi f hu.1).mpr hu.2
  have he {v : X → ℝ} (hv : MemLp v 2 μ) :
      inner ℝ (hv.toLp v) (hg.toLp g) = ∫ x, v x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    simp [hx, hy, mul_comm]
  have hh := h.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hg.toLp g))
  simp_rw [he] at hh
  exact hh

private theorem cont_embed : Continuous embed :=
  coordinateIsometry.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ Plane)

private theorem cont_face (z : ℝ) : Continuous (fun y => embed (z,y)) :=
  cont_embed.comp (continuous_const.prodMk continuous_id)

private theorem cont_wall (R : ℝ) :
    Continuous (fun q : ℝ × RelativeDegree.Circle => wallPoint R q.1 q.2) :=
  cont_embed.comp (continuous_fst.prodMk (by unfold rim; fun_prop))

private theorem boundary_finite (R L : ℝ) : IsFiniteMeasure (body R L).σ := by
  let : IsFiniteMeasure (area R) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (dz L) := by unfold dz; infer_instance
  dsimp only [body]
  exact @isFiniteMeasureAdd _ _ _ _ (@isFiniteMeasureAdd _ _ _ _
    (Measure.smul_finite _ ENNReal.ofReal_ne_top) (Measure.isFiniteMeasure_map _ _))
    (Measure.isFiniteMeasure_map _ _)

private theorem normal_lp (hφ : Test φ) (j : Fin 3) :
    MemLp (fun x => φ x * (body R L).ν x j) 2 (body R L).σ := by
  classical
  let μ := (body R L).σ
  let : IsFiniteMeasure μ := boundary_finite R L
  have hc (f : Space → ℝ) (hf : Continuous f) :
      MemLp (fun x => φ x * f x) 2 μ :=
    (hφ.smooth.continuous.mul hf).memLp_of_hasCompactSupport hφ.compact.mul_right
  have hm (z : ℝ) : MeasurableSet {x : Space | x 2 = z} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hp := hc (fun x => ![x 0 / R, x 1 / R, (0 : ℝ)] j)
    (by fin_cases j <;> simp <;> fun_prop)
  have hL := MemLp.piecewise (hm L).nullMeasurableSet
    ((hc _ (continuous_const (y := axial 1 j))).restrict _) (hp.restrict _)
  have h0 := MemLp.piecewise (hm 0).nullMeasurableSet
    ((hc _ (continuous_const (y := axial (-1) j))).restrict _) (hL.restrict _)
  convert h0 using 1
  funext x
  simp only [body, piecewise, mem_ofPred_eq, ite_apply, mul_ite]

private theorem surface (hr : 0 < R) {F : Space → ℝ} (hi : Integrable F (body R L).σ) :
    (∫ x, F x ∂(body R L).σ) =
      R * (∫ z, ∫ p, F (wallPoint R z p) ∂arc ∂dz L) +
      (∫ y, F (embed (0,y)) ∂area R) + (∫ y, F (embed (L,y)) ∂area R) := by
  let : IsFiniteMeasure (dz L) := by unfold dz; infer_instance
  dsimp only [body] at hi ⊢
  obtain ⟨h, ht⟩ := integrable_add_measure.mp hi
  obtain ⟨hs, hb⟩ := integrable_add_measure.mp h
  have hw := (integrable_smul_measure (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top).mp hs
  have hm := (cont_wall R).measurable
  rw [integral_add_measure h ht, integral_add_measure hs hb,
    integral_smul_measure, ENNReal.toReal_ofReal hr.le, smul_eq_mul,
    integral_map hm.aemeasurable hw.aestronglyMeasurable,
    integral_map (cont_face 0).measurable.aemeasurable hb.aestronglyMeasurable,
    integral_map (cont_face L).measurable.aemeasurable ht.aestronglyMeasurable,
    integral_prod (fun q : ℝ × RelativeDegree.Circle => F (wallPoint R q.1 q.2))
      (hw.comp_measurable hm)]

private theorem side_normal (hr : 0 < R) {z : ℝ} (hz : z ∈ Ioo 0 L)
    (p : RelativeDegree.Circle) :
    (body R L).ν (wallPoint R z p) = ![p.val 0, p.val 1, 0] := by
  have he : wallPoint R z p 2 = z := rfl
  simp only [body, he, ite_eq_right hz.1.ne', ite_eq_right hz.2.ne]
  change ![R * p.val 0 / R, R * p.val 1 / R, (0 : ℝ)] = _
  rw [mul_div_cancel_left₀ _ hr.ne', mul_div_cancel_left₀ _ hr.ne']

private theorem bottom_normal (R L : ℝ) (y : Plane) :
    (body R L).ν (embed (0,y)) = axial (-1) := by simp [body, embed]

private theorem top_normal (hl : 0 < L) (R : ℝ) (y : Plane) :
    (body R L).ν (embed (L,y)) = axial 1 := by simp [body, embed, hl.ne']

private theorem volume_finite (R L : ℝ) : IsFiniteMeasure (body R L).μ := by
  let : IsFiniteMeasure (area R) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (dz L) := by unfold dz; infer_instance
  rw [body_volume]
  exact Measure.isFiniteMeasure_map _ _

/-- The same compact cylinder bounds the volume, lateral and end values. -/
private theorem continuous_lp (hr : 0 < R) (hl : 0 < L) {u : Space → ℝ} (hu : Continuous u) :
    MemLp u 2 (body R L).μ ∧ MemLp u 2 (body R L).σ := by
  let : IsFiniteMeasure (body R L).μ := volume_finite R L
  let : IsFiniteMeasure (body R L).σ := boundary_finite R L
  let : IsFiniteMeasure (area R) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hk := (isCompact_Icc (a := (0 : ℝ)) (b := L)).prod (isCompact_closedBall (0 : Plane) R)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hu.comp cont_embed).continuousOn
  have hm : MeasurableSet {x | ‖u x‖ ≤ C} := measurableSet_le hu.norm.measurable measurable_const
  have hface (z : ℝ) (hz : z ∈ Icc 0 L) :
      ∀ᵐ y ∂area R, ‖u (embed (z,y))‖ ≤ C :=
    ae_restrict_of_forall_mem measurableSet_ball fun y hy =>
      hC (z,y) ⟨hz, Metric.ball_subset_closedBall hy⟩
  constructor
  · apply MemLp.of_bound hu.aestronglyMeasurable C
    rw [body_volume, cyl]
    apply (ae_map_iff embed_measurable.aemeasurable hm).mpr
    apply (Measure.ae_prod_iff_ae_ae (embed_measurable hm)).mpr
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => hface z (Ioo_subset_Icc_self hz)
  · apply MemLp.of_bound hu.aestronglyMeasurable C
    simp only [body, ae_add_measure_iff]
    refine ⟨⟨?_, (ae_map_iff (cont_face 0).measurable.aemeasurable hm).mpr
      (hface 0 (left_mem_Icc.mpr hl.le))⟩,
      (ae_map_iff (cont_face L).measurable.aemeasurable hm).mpr
        (hface L (right_mem_Icc.mpr hl.le))⟩
    apply Measure.ae_smul_measure
    apply (ae_map_iff (cont_wall R).measurable.aemeasurable hm).mpr
    apply (Measure.ae_prod_iff_ae_ae ((cont_wall R).measurable hm)).mpr
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => ae_of_all _ fun p => ?_
    exact hC (z, rim R p) ⟨Ioo_subset_Icc_self hz, mem_closedBall_zero_iff.mpr (rim_norm hr p).le⟩

private theorem diff_cont (hφ : ContDiff ℝ 1 φ) (i : Fin 3) : Continuous (diff i φ) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem axial_deriv (hφ : ContDiff ℝ 1 φ) (y : Plane) (z : ℝ) :
    HasDerivAt (fun t => φ (embed (t,y))) (diff 2 φ (embed (z,y))) z := by
  have h : HasDerivAt (fun t => embed (t,y)) (Global.axisVector 2) z := by
    have he : (fun t => embed (t,y)) = fun t => embed (0,y) + t • Global.axisVector 2 := by
      funext t
      ext j
      fin_cases j <;> simp [embed, Global.axisVector]
    rw [he]
    simpa using ((hasDerivAt_id' z).smul_const (Global.axisVector 2)).const_add (embed (0,y))
  exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z h

private theorem regular_cap (hφ : ContDiff ℝ 1 φ) (R z : ℝ) :
    Regular R (fun y => φ (embed (z,y))) (fun y => diff 0 φ (embed (z,y)))
      (fun y => diff 1 φ (embed (z,y))) := by
  refine ⟨(hφ.continuous.comp (cont_face z)).continuousOn,
    ((diff_cont hφ 0).comp (cont_face z)).continuousOn,
    ((diff_cont hφ 1).comp (cont_face z)).continuousOn, ?_⟩
  intro p _ v
  let w := v 0 • Global.axisVector 0 + v 1 • Global.axisVector 1
  have he : (fun t => embed (z, line p v t)) = fun t => embed (z,p) + t • w := by
    funext t
    ext j
    fin_cases j <;> simp [embed, line, w, Global.axisVector]
  have h := (hφ.differentiable (by simp) (embed (z,p))).hasFDerivAt.hasLineDerivAt w
  unfold HasLineDerivAt at h
  simp_rw [← congrFun he] at h
  simpa only [w, map_add, map_smul, smul_eq_mul, diff] using h

private theorem axial_ftc (hl : 0 < L) (hφ : ContDiff ℝ 1 φ) (y : Plane) :
    (∫ z, diff 2 φ (embed (z,y)) ∂dz L) = φ (embed (L,y)) - φ (embed (0,y)) := by
  have hc : Continuous (fun z => diff 2 φ (embed (z,y))) :=
    (diff_cont hφ 2).comp (cont_embed.comp (continuous_id.prodMk continuous_const))
  unfold dz
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => axial_deriv hφ y z)
    (hc.intervalIntegrable _ _)

private theorem horizontal_gauss (hr : 0 < R) (hl : 0 < L) (hφ : ContDiff ℝ 1 φ)
    (i : Fin 2) (hi : Integrable (diff i.castSucc φ) (cyl R L))
    (hs : Integrable (fun x => φ x * (body R L).ν x i.castSucc) (body R L).σ) :
    (∫ x, diff i.castSucc φ x ∂cyl R L) = ∫ x, φ x * (body R L).ν x i.castSucc ∂(body R L).σ := by
  have hax (c : ℝ) : axial c i.castSucc = 0 := by fin_cases i <;> rfl
  rw [slicing R L _ hi, surface hr hs]
  simp only [bottom_normal, top_normal hl, hax, mul_zero, integral_zero, add_zero]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 L)
    measurableSet_Ioo] with z hz
  simp_rw [side_normal hr hz]
  fin_cases i
  · exact diskGauss hr (regular_cap hφ R z) 0
  · exact diskGauss hr (regular_cap hφ R z) 1

private theorem vertical_gauss (hr : 0 < R) (hl : 0 < L) (hφ : ContDiff ℝ 1 φ)
    (hi : Integrable (diff 2 φ) (cyl R L))
    (hs : Integrable (fun x => φ x * (body R L).ν x 2) (body R L).σ) :
    (∫ x, diff 2 φ x ∂cyl R L) = ∫ x, φ x * (body R L).ν x 2 ∂(body R L).σ := by
  have hc (z : ℝ) : Integrable (fun y => φ (embed (z,y))) (area R) :=
    ((hφ.continuous.comp (cont_face z)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Plane) R)).mono_set Metric.ball_subset_closedBall
  have hz : (∫ z, ∫ p, φ (wallPoint R z p) * (body R L).ν (wallPoint R z p) 2
      ∂arc ∂dz L) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 L)
      measurableSet_Ioo] with z h
    simp [side_normal hr h]
  rw [surface hr hs, hz]
  have he : (∫ x, diff 2 φ x ∂cyl R L) =
      ∫ y, ∫ z, diff 2 φ (embed (z,y)) ∂dz L ∂area R := by
    unfold cyl area dz at hi ⊢
    rw [integral_map embed_measurable.aemeasurable hi.aestronglyMeasurable]
    exact integral_prod_symm _ (hi.comp_measurable embed_measurable)
  rw [he]
  simp_rw [axial_ftc hl hφ]
  rw [integral_sub (hc L) (hc 0)]
  simp [bottom_normal, top_normal hl, axial, integral_neg, sub_eq_add_neg, add_comm]

/-- The classical partials and boundary restriction satisfy the defining
weak identity for an ambient C¹ scalar on the cylinder. -/
theorem contDiff_h1 (hr : 0 < R) (hl : 0 < L) {u : Space → ℝ} (hu : ContDiff ℝ 1 u) :
    (Scalar.mk u (fun x i => diff i u x) u).H1 (body R L) := by
  obtain ⟨hv, ht⟩ := continuous_lp hr hl hu.continuous
  refine ⟨hv, ht, fun i => (continuous_lp hr hl (diff_cont hu i)).1, ?_⟩
  intro φ hφ hk i
  have hψ : ContDiff ℝ 1 (u * φ) := hu.mul (hφ.of_le (by simp))
  have hd : (fun x => u x * diff i φ x + diff i u x * φ x) = diff i (u * φ) := by
    funext x
    unfold diff
    rw [fderiv_mul (hu.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp [mul_comm]
  have hi : Integrable (diff i (u * φ)) (cyl R L) := by
    let : IsFiniteMeasure (body R L).μ := volume_finite R L
    rw [← body_volume]
    exact (continuous_lp hr hl (diff_cont hψ i)).1.integrable (by norm_num)
  have hs : Integrable (fun x => (u * φ) x * (body R L).ν x i) (body R L).σ := by
    simp only [Pi.mul_apply, mul_assoc]
    exact prod_int ht (normal_lp ⟨hφ, hk⟩ i)
  change (∫ x, u x * diff i φ x + diff i u x * φ x ∂(body R L).μ) =
    ∫ x, (u * φ) x * (body R L).ν x i ∂(body R L).σ
  rw [hd, body_volume]
  fin_cases i
  · exact horizontal_gauss hr hl hψ 0 hi hs
  · exact horizontal_gauss hr hl hψ 1 hi hs
  · exact vertical_gauss hr hl hψ hi hs

/-- Strong convergence of the three pieces of the graph preserves the
weak equation. The boundary test includes the actual cylinder normal. -/
private theorem h1_limit {s : ℕ → Scalar} {a : Scalar}
    (hs : ∀ n, (s n).H1 (body R L))
    (hv : L2Limit (body R L).μ (fun n => (s n).val) a.val)
    (hg : ∀ i, L2Limit (body R L).μ (fun n x => (s n).g x i) (fun x => a.g x i))
    (ht : L2Limit (body R L).σ (fun n => (s n).tr) a.tr) :
    a.H1 (body R L) := by
  refine ⟨hv.1, ht.1, fun i => (hg i).1, ?_⟩
  intro φ hφ hk i
  have htest : Test φ := ⟨hφ, hk⟩
  have hp : MemLp φ 2 (body R L).μ := htest.lp _
  have hd : MemLp (diff i φ) 2 (body R L).μ := (htest.partial i).lp _
  have hn := normal_lp (R := R) (L := L) htest i
  have hbulk := (pairing hv (fun n => (hs n).1) hd).add
    (pairing (hg i) (fun n => (hs n).2.2.1 i) hp)
  have hsurf := pairing ht (fun n => (hs n).2.1) hn
  change (∫ x, a.val x * diff i φ x + a.g x i * φ x ∂(body R L).μ) = _
  rw [integral_add (prod_int hv.1 hd) (prod_int (hg i).1 hp)]
  simp_rw [mul_assoc]
  apply tendsto_nhds_unique _ hsurf
  refine hbulk.congr' (Eventually.of_forall fun n => ?_)
  rw [← integral_add (prod_int (hs n).1 hd) (prod_int ((hs n).2.2.1 i) hp)]
  simpa only [mul_assoc, diff, Global.axisVector] using (hs n).2.2.2 φ hφ hk i

private theorem comp_h1 (hr : 0 < R) (hl : 0 < L) {u : Space → ℝ} (hu : Test u)
    {F g : ℝ → ℝ} (hg : Continuous g) (hd : ∀ t, HasDerivAt F (g t) t) :
    (Scalar.mk (F ∘ u) (fun x i => g (u x) * diff i u x) (F ∘ u)).H1 (body R L) := by
  have hF : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_deriv, show deriv F = g from funext fun t => (hd t).deriv]
    exact ⟨fun t => (hd t).differentiableAt, hg⟩
  have he : (fun x i => g (u x) * diff i u x) = (fun x i => diff i (F ∘ u) x) := by
    funext x i
    have h := (hd (u x)).comp_hasFDerivAt x (hu.smooth.differentiable (by simp) x).hasFDerivAt
    unfold diff
    rw [h.fderiv]
    simp
  rw [he]
  exact contDiff_h1 hr hl (hF.comp (hu.smooth.of_le (by simp)))

end TraceChain

open TraceChain

/-- Scalar smooth density with trace convergence implies the cylinder
chain rule. Only the limiting scalar and its trace are range constrained. -/
theorem SmoothDensity.chain (hd : SmoothDensity) {R L : ℝ} (hr : 0 < R) (hl : 0 < L) :
    ChainTrace (RelativeDegree.body R L) := by
  intro a ha hv ht P h hp
  obtain ⟨F, g, C, hg, hb, hF, he, he'⟩ := extend_chain hp
  obtain ⟨U, hU, hu, hdU, htr⟩ := hd R L hr hl a ha
  let : IsFiniteMeasure (body R L).μ := volume_finite R L
  let : IsFiniteMeasure (body R L).σ := boundary_finite R L
  have hμ (n : ℕ) : MemLp (U n) 2 (body R L).μ := (hU n).lp _
  have hσ (n : ℕ) : MemLp (U n) 2 (body R L).σ :=
    (hU n).smooth.continuous.memLp_of_hasCompactSupport (hU n).compact
  refine h1_limit (fun n => comp_h1 hr hl (hU n) hg hF) ?_ (fun i => ?_) ?_
  · exact limit_congr (limit_comp hu hμ hv hF hb) (hv.mono fun _ hx => he hx)
  · refine limit_congr (limit_mul hu (hdU i) hμ (fun n => ((hU n).partial i).lp _) hg hb) ?_
    exact hv.mono fun x hx => congrArg (· * a.g x i) (he' hx)
  · exact limit_congr (limit_comp htr hσ ht hF hb) (ht.mono fun _ hx => he hx)

end Nematic.Cylinder
