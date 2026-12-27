-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.LocalFlux
public import Nematic.CylinderMixedDisk

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.LocalFlux

open Cylinder RelativeDegree
open Global (axisVector)
open scoped Matrix

private theorem embed_cont : Continuous embed :=
  coordinateIsometry.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ Plane)

private theorem slice_cont (h : ℝ) : Continuous (fun p : Plane => embed (h,p)) :=
  embed_cont.comp (continuous_const.prodMk continuous_id)

private theorem disk_int {g : Plane → ℝ} (hg : Continuous g) (a : ℝ) :
    Integrable g (area a) :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) a)).mono_set
    Metric.ball_subset_closedBall

/-! Use the cone measure on the circle for both the disk and its rim.
The radial measure in dimension two contributes one power of the radius. -/

private theorem radial_integral (g : ℝ → ℝ) :
    (∫ r : Ioi (0 : ℝ), g r.val ∂Measure.volumeIoiPow 1) = ∫ r in Ioi 0, r * g r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal, pow_one]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun r => Real.toNNReal r • g r)]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (le_of_lt hr), smul_eq_mul]
  · exact measurable_subtypeVal.real_toNNReal

private theorem disk_polar {g : Plane → ℝ} (hg : Continuous g) (a : ℝ) :
    (∫ p, g p ∂area a) =
      ∫ r in Ioo 0 a, ∫ t in Ioo 0 (2*π), r * g (r • Escape.unitCircle t) := by
  let G := (disk a).indicator g
  let f := fun p : RelativeDegree.Circle × Ioi (0 : ℝ) => G (p.2.val • p.1.val)
  let e := homeomorphUnitSphereProd Plane
  have he : MeasurePreserving e (volume.comap Subtype.val) (arc.prod (Measure.volumeIoiPow 1)) := by
    simpa [Plane, e, arc] using (volume : Measure Plane).measurePreserving_homeomorphUnitSphereProd
  have eq : f ∘ e = G ∘ Subtype.val := by
    funext x
    exact congrArg G (congrArg Subtype.val (e.symm_apply_apply x))
  have hi : Integrable f (arc.prod (Measure.volumeIoiPow 1)) := by
    rw [← he.integrable_comp_emb e.measurableEmbedding, eq,
      ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact ((integrable_indicator_iff (show MeasurableSet (disk a) from measurableSet_ball)).mpr
      (disk_int hg a)).integrableOn
  have hG : (∫ p, g p ∂area a) = ∫ p, f p ∂arc.prod (Measure.volumeIoiPow 1) := by
    rw [← he.integral_comp e.measurableEmbedding f]
    change _ = ∫ x, (f ∘ e) x ∂volume.comap Subtype.val
    rw [eq, Function.comp_def,
      integral_subtype_comap (measurableSet_singleton _).compl G,
      restrict_compl_singleton]
    unfold G
    rw [integral_indicator (show MeasurableSet (disk a) from measurableSet_ball)]
    rfl
  rw [hG, integral_prod_symm f hi,
    radial_integral (fun r => ∫ p : RelativeDegree.Circle, G (r • p.val) ∂arc)]
  let B := fun r : ℝ => ∫ t in Ioo 0 (2*π), r * g (r • Escape.unitCircle t)
  have hB : (∫ r in Ioo 0 a, B r) = ∫ r in Ioi 0, (Iio a).indicator B r := by
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
  refine Eq.trans ?_ hB.symm
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hmem (p : RelativeDegree.Circle) : r • p.val ∈ disk a ↔ r < a := by
    rw [disk, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp p.property, mul_one]
  by_cases h : r < a
  · have h₁ (p : RelativeDegree.Circle) : G (r • p.val) = g (r • p.val) :=
      indicator_of_mem ((hmem p).mpr h) _
    simp_rw [h₁]
    rw [indicator_of_mem (show r ∈ Iio a from h), ← integral_const_mul]
    exact Escape.arc_integral (g := fun p => r * g (r • p)) (by fun_prop)
  · have h₀ (p : RelativeDegree.Circle) : G (r • p.val) = 0 :=
      indicator_of_notMem (mt (hmem p).mp h) _
    simp_rw [h₀]
    rw [indicator_of_notMem (show r ∉ Iio a from h), integral_zero, mul_zero]

/-! Slicing in height and applying Gauss on planar sections, then slicing
in the opposite order and applying the one-dimensional FTC. -/

private def D (i : Fin 3) (g : Space → ℝ) (x : Space) :=
  fderiv ℝ g x (axisVector i)

private theorem D_cont {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    Continuous (D i g) :=
  (hg.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem regular_slice {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (h a : ℝ) :
    Regular a (fun p => g (embed (h,p))) (fun p => D 0 g (embed (h,p)))
      (fun p => D 1 g (embed (h,p))) := by
  refine ⟨(hg.continuous.comp (slice_cont h)).continuousOn,
    ((D_cont hg 0).comp (slice_cont h)).continuousOn,
    ((D_cont hg 1).comp (slice_cont h)).continuousOn, ?_⟩
  intro p _ v
  let w := v 0 • axisVector 0 + v 1 • axisVector 1
  have he : (fun t => embed (h, line p v t)) = fun t => embed (h,p) + t • w := by
    funext t
    ext j
    fin_cases j <;> simp [embed, line, w, axisVector]
  have hd := (hg.differentiable (by simp) (embed (h,p))).hasFDerivAt.hasLineDerivAt w
  unfold HasLineDerivAt at hd
  simp_rw [← congrFun he] at hd
  simpa only [w, map_add, map_smul, smul_eq_mul, D] using hd

private theorem height_deriv (p : Plane) (h : ℝ) :
    HasDerivAt (fun t => embed (t,p)) (axisVector 2) h := by
  have he : (fun t => embed (t,p)) = fun t => embed (0,p) + t • axisVector 2 := by
    funext t
    ext j
    fin_cases j <;> simp [embed, axisVector]
  rw [he]
  simpa using ((hasDerivAt_id' h).smul_const (axisVector 2)).const_add (embed (0,p))

private theorem height_ftc {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (p : Plane)
    {l u : ℝ} (hlu : l ≤ u) :
    (∫ h in Ioo l u, D 2 g (embed (h,p))) = g (embed (u,p)) - g (embed (l,p)) := by
  have hc : Continuous (fun h => D 2 g (embed (h,p))) :=
    (D_cont hg 2).comp (embed_cont.comp (continuous_id.prodMk continuous_const))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlu]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun h => g (embed (h,p)))
    (fun h _ => ?_) (hc.intervalIntegrable _ _)
  exact (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt h (height_deriv p h)

private theorem cell_integral (g : Space → ℝ) (z a : ℝ) :
    (∫ x in cell z a, g x) =
      ∫ p, g (embed p) ∂(volume.restrict (Ioo (z-a) (z+a))).prod (area a) := by
  have he : MeasurableEmbedding embed :=
    ((MeasurableEquiv.toLp 2 (ℝ × Plane)).trans
      coordinateIsometry.toMeasurableEquiv).measurableEmbedding
  have hs : embed ⁻¹' cell z a = Ioo (z-a) (z+a) ×ˢ disk a := by
    ext p
    have hr : Tubes.radius (embed p) = ‖p.2‖ := by
      rw [Tubes.radius, ← Escape.rho_eq]
      have hh : Escape.xy (embed p) = p.2 := by
        ext i
        fin_cases i <;> rfl
      rw [Escape.rho, hh]
    change (Tubes.radius (embed p) < a ∧ p.1 ∈ Ioo (z-a) (z+a)) ↔ _ ∧ p.2 ∈ disk a
    rw [hr, disk, mem_ball_zero_iff, and_comm]
  rw [← embed_preserving.map_eq, he.restrict_map, hs, ← Measure.prod_restrict]
  exact he.integral_map g

private theorem prod_int {g : Space → ℝ} (hg : Continuous g) (l u a : ℝ) :
    Integrable (fun p => g (embed p)) ((volume.restrict (Ioo l u)).prod (area a)) := by
  rw [area, Measure.prod_restrict]
  exact ((hg.comp embed_cont).continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall)

private theorem horizontal {g k : Space → ℝ} (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k)
    (h : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ p, D 0 g (embed (h,p)) + D 1 k (embed (h,p)) ∂area a) =
      ∫ t in Ioo 0 (2*π), a * (g (Tubes.facePoint h a t) * Real.cos t +
        k (Tubes.facePoint h a t) * Real.sin t) := by
  let G := fun p : Plane => g (embed (h,a • p)) * p 0
  let K := fun p : Plane => k (embed (h,a • p)) * p 1
  have hc : Continuous (fun p : Plane => embed (h,a • p)) :=
    (slice_cont h).comp (f := fun p : Plane => a • p) (by fun_prop)
  have hG : Continuous G := (hg.continuous.comp hc).mul (by fun_prop)
  have hK : Continuous K := (hk.continuous.comp hc).mul (by fun_prop)
  have h₀ : (∫ p, D 0 g (embed (h,p)) ∂area a) =
      a * ∫ p : RelativeDegree.Circle, G p.val ∂arc :=
    diskGauss ha (regular_slice hg h a) 0
  have h₁ : (∫ p, D 1 k (embed (h,p)) ∂area a) =
      a * ∫ p : RelativeDegree.Circle, K p.val ∂arc :=
    diskGauss ha (regular_slice hk h a) 1
  have hi {f : Plane → ℝ} (hf : Continuous f) :
      Integrable (fun p : RelativeDegree.Circle => f p.val) arc :=
    (hf.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add (disk_int (g := fun p => D 0 g (embed (h,p)))
        ((D_cont hg 0).comp (slice_cont h)) a)
      (disk_int (g := fun p => D 1 k (embed (h,p))) ((D_cont hk 1).comp (slice_cont h)) a),
    h₀, h₁, ← mul_add, ← integral_add (hi hG) (hi hK),
    Escape.arc_integral (g := fun p => G p + K p) (hG.add hK), ← integral_const_mul]
  rfl

private def cap (F : Space → Space) (h a : ℝ) :=
  ∫ p, F (embed (h,p)) 2 ∂area a

private def wall (F : Space → Space) (z a : ℝ) :=
  ∫ h in Ioo (z-a) (z+a), ∫ t in Ioo 0 (2*π),
    a * (F (Tubes.facePoint h a t) 0 * Real.cos t + F (Tubes.facePoint h a t) 1 * Real.sin t)

private theorem gauss {F : Space → Space} (hF : ContDiff ℝ ∞ F) (z : ℝ)
    {a : ℝ} (ha : 0 < a) :
    (∫ x in cell z a, divergence F x) = wall F z a + (cap F (z+a) a - cap F (z-a) a) := by
  let g := fun i : Fin 3 => fun x : Space => F x i
  have hg (i : Fin 3) : ContDiff ℝ ∞ (g i) := (contDiff_piLp 2).mp hF i
  let H := fun x => D 0 (g 0) x + D 1 (g 1) x
  let V := D 2 (g 2)
  have hdiv : divergence F = fun x => H x + V x := by
    funext x
    exact Fin.sum_univ_three _
  have hi := prod_int (g := H) ((D_cont (hg 0) 0).add (D_cont (hg 1) 1)) (z-a) (z+a) a
  have hj := prod_int (g := V) (D_cont (hg 2) 2) (z-a) (z+a) a
  let : SFinite (area a) := by unfold area; infer_instance
  rw [cell_integral, hdiv]
  dsimp only
  rw [integral_add hi hj, integral_prod _ hi, integral_prod_symm _ hj]
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun h => horizontal (hg 0) (hg 1) h ha)
  · have hint (h : ℝ) := disk_int (g := fun p => F (embed (h,p)) 2)
      ((hg 2).continuous.comp (slice_cont h)) a
    unfold cap
    rw [← integral_sub (hint (z+a)) (hint (z-a))]
    exact integral_congr_ae (Eventually.of_forall fun p =>
      height_ftc (hg 2) p (show z-a ≤ z+a by linarith))

/-! Only the open parameter intervals are needed for the integrals. -/

private theorem on_frontier {z a h r : ℝ} (ha : 0 < a) (hh : h ∈ Icc (z-a) (z+a))
    (hr : r ∈ Ioc 0 a) (hb : r = a ∨ h = z-a ∨ h = z+a) (t : ℝ) :
    Tubes.facePoint h r t ∈ frontier (cell z a) := by
  let f := fun p : ℝ × ℝ => Tubes.facePoint p.1 p.2 t
  have hc : Continuous f :=
    embed_cont.comp (f := fun p : ℝ × ℝ => (p.1, p.2 • Escape.unitCircle t)) (by fun_prop)
  have hm : MapsTo f (Ioo (z-a) (z+a) ×ˢ Ioo 0 a) (cell z a) := by
    intro p hp
    exact ⟨(Tubes.face_coords p.1 p.2 t hp.2.1).2.trans_lt hp.2.2, hp.1⟩
  constructor
  · refine hm.closure hc (show (h,r) ∈ closure (Ioo (z-a) (z+a) ×ˢ Ioo 0 a) from ?_)
    rw [closure_prod_eq, closure_Ioo (by linarith : z-a ≠ z+a), closure_Ioo ha.ne]
    exact ⟨hh, hr.1.le, hr.2⟩
  · intro hi
    obtain ⟨hr', hl, hu⟩ := interior_subset hi
    rw [(Tubes.face_coords h r t hr.1).2] at hr'
    change z-a < h at hl
    change h < z+a at hu
    rcases hb with e | e | e
    · exact hr'.ne e
    · exact hl.ne e.symm
    · exact hu.ne e

/-! Pull back the BCL current. The coordinate derivative columns are
the images of the three laboratory basis vectors under `tangent`. -/

private def tangent (m : Space → Coord) (x : Space) : Space →ₗ[ℝ] Coord :=
  LinearMap.pi fun i => (fderiv ℝ (fun y => m y i) x).toLinearMap

private theorem area_chain {m : Space → Coord} {f : ℝ → ℝ → Space} {s t : ℝ} {u v : Space}
    (hm : ContDiffAt ℝ ∞ m (f s t)) (hs : HasDerivAt (fun a => f a t) u s)
    (ht : HasDerivAt (f s) v t) :
    Tubes.area (fun a b => m (f a b)) s t =
      m (f s t) ⬝ᵥ (tangent m (f s t) u ⨯₃ tangent m (f s t) v) := by
  have hd (i : Fin 3) := ((contDiffAt_pi.mp hm i).differentiableAt (by simp)).hasFDerivAt
  have h₁ (i : Fin 3) : deriv (fun a => m (f a t) i) s = tangent m (f s t) u i :=
    ((hd i).comp_hasDerivAt (f := fun a => f a t) s hs).deriv
  have h₂ (i : Fin 3) : deriv (fun b => m (f s b) i) t = tangent m (f s t) v i :=
    ((hd i).comp_hasDerivAt (f := f s) t ht).deriv
  rw [triple_product_eq_det]
  unfold Tubes.area
  dsimp only
  apply congrArg Matrix.det
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₁, h₂]

private theorem space_deriv {f : ℝ → Space} {v : Space} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun a => f a i) (v i) t) : HasDerivAt f v t := by
  let E : Space ≃L[ℝ] Coord := PiLp.continuousLinearEquiv 2 ℝ _
  have he : HasDerivAt (fun a => E (f a)) (E v) t := hasDerivAt_pi.mpr h
  exact E.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ he

private theorem radial_deriv (h r t : ℝ) :
    HasDerivAt (fun s => Tubes.facePoint h s t)
      (Real.cos t • axisVector 0 + Real.sin t • axisVector 1) r := by
  apply space_deriv
  intro i
  fin_cases i <;> simp [Tubes.facePoint, axisVector]
  · simpa using (hasDerivAt_id' r).mul_const (Real.cos t)
  · simpa using (hasDerivAt_id' r).mul_const (Real.sin t)
  · exact hasDerivAt_const _ _

private theorem angular_deriv (h r t : ℝ) :
    HasDerivAt (Tubes.facePoint h r)
      ((r * -Real.sin t) • axisVector 0 + (r * Real.cos t) • axisVector 1) t := by
  apply space_deriv
  intro i
  fin_cases i <;> simp [Tubes.facePoint, axisVector]
  · simpa using (Real.hasDerivAt_cos t).const_mul r
  · simpa using (Real.hasDerivAt_sin t).const_mul r
  · exact hasDerivAt_const _ _

private theorem radial_cross (x y : Coord) (r t : ℝ) :
    (Real.cos t • x + Real.sin t • y) ⨯₃
      ((r * -Real.sin t) • x + (r * Real.cos t) • y) = r • (x ⨯₃ y) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    cross_self, ← cross_anticomm x y, smul_zero, zero_add, add_zero, smul_neg, smul_smul]
  rw [add_comm, ← sub_eq_add_neg, ← sub_smul]
  congr 1
  linear_combination r * Real.cos_sq_add_sin_sq t

private theorem cap_area {m : Space → Coord} {h r t : ℝ}
    (hm : ContDiffAt ℝ ∞ m (Tubes.facePoint h r t)) :
    Tubes.area (fun u v => m (Tubes.facePoint h u v)) r t =
      r * Colloid.bcl m (Tubes.facePoint h r t) 2 := by
  rw [area_chain (f := Tubes.facePoint h) hm (radial_deriv h r t) (angular_deriv h r t)]
  simp only [map_add (tangent m _), map_smul (tangent m _)]
  rw [radial_cross, dotProduct_smul, smul_eq_mul]
  rfl

private theorem wall_area {m : Space → Coord} {h a t : ℝ}
    (hm : ContDiffAt ℝ ∞ m (Tubes.facePoint h a t)) :
    Tubes.area (fun u v => m (Tubes.facePoint u a v)) h t =
      -(a * (Colloid.bcl m (Tubes.facePoint h a t) 0 * Real.cos t +
        Colloid.bcl m (Tubes.facePoint h a t) 1 * Real.sin t)) := by
  have hh : HasDerivAt (fun u => Tubes.facePoint u a t) (axisVector 2) h :=
    height_deriv (a • Escape.unitCircle t) h
  rw [area_chain (f := fun u v => Tubes.facePoint u a v) hm hh (angular_deriv h a t)]
  let n := m (Tubes.facePoint h a t)
  let T := tangent m (Tubes.facePoint h a t)
  let x := T (axisVector 0)
  let y := T (axisVector 1)
  let z := T (axisVector 2)
  change n ⬝ᵥ (z ⨯₃ T _) =
    -(a * ((n ⬝ᵥ (y ⨯₃ z)) * Real.cos t + (n ⬝ᵥ (z ⨯₃ x)) * Real.sin t))
  rw [map_add T, map_smul T, map_smul T]
  change n ⬝ᵥ (z ⨯₃ ((a * -Real.sin t) • x + (a * Real.cos t) • y)) = _
  rw [map_add, map_smul, map_smul, ← cross_anticomm y z,
    dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_neg, smul_eq_mul, smul_eq_mul]
  ring

/-- The extension enters the area calculation only through its boundary
values. In the wall chart the height derivative comes first, so the
area there has the opposite sign to the outward normal flux. -/
theorem boundaryFormula : BoundaryFormula := by
  intro m F z a ha hF hb
  have hπ : 4 * π ≠ 0 := by positivity
  have ht : 0 ≤ 2 * π := by positivity
  have hz : z-a ≤ z+a := by linarith
  have hcap (h : ℝ) (he : h = z-a ∨ h = z+a) :
      4 * π * Tubes.faceFlux m h a = cap F h a := by
    have hh : h ∈ Icc (z-a) (z+a) := by
      rcases he with rfl | rfl
      · exact left_mem_Icc.mpr hz
      · exact right_mem_Icc.mpr hz
    have hc : Continuous (fun p => F (embed (h,p)) 2) :=
      ((contDiff_piLp 2).mp hF 2).continuous.comp (slice_cont h)
    rw [Tubes.faceFlux, mul_div_cancel₀ _ hπ, cap, disk_polar hc,
      intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only
    rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    dsimp only
    obtain ⟨hm, hval⟩ := hb _ (on_frontier (r := r) ha hh ⟨hr.1, hr.2.le⟩ (.inr he) t)
    rw [cap_area hm, ← hval]
    rfl
  have hwall : (∫ h in (z-a)..(z+a), ∫ t in (0:ℝ)..2*π,
      Tubes.area (fun u v => m (Tubes.facePoint u a v)) h t) = -wall F z a := by
    rw [wall, intervalIntegral.integral_of_le hz, integral_Ioc_eq_integral_Ioo, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro h hh
    dsimp only
    rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    dsimp only
    obtain ⟨hm, hval⟩ := hb _ (on_frontier ha (Ioo_subset_Icc_self hh)
      (right_mem_Ioc.mpr ha) (.inl rfl) t)
    rw [wall_area hm, hval]
  rw [gauss hF z ha, Tubes.closedFlux, mul_sub, mul_sub, mul_div_cancel₀ _ hπ,
    hcap _ (.inr rfl), hcap _ (.inl rfl), hwall, sub_neg_eq_add, add_comm]

end Nematic.LocalFlux
