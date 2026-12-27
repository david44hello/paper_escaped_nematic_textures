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

/-! Stack two copies by translating along the axis. The volume and wall
measures split into two translates. Testing the weak identity on each
copy leaves two terms at height L with opposite signs, and periodicity
of the traces makes their sum zero. -/

namespace Stack

variable {R L : ℝ} {b : Scalar} {φ : Space → ℝ}

private def side (R L : ℝ) : Measure Space :=
  ENNReal.ofReal R • ((dz L).prod arc).map (fun q => wallPoint R q.1 q.2)

private def cap (R z : ℝ) : Measure Space :=
  (area R).map (fun y => embed (z,y))

private theorem boundary (R L : ℝ) :
    (body R L).σ = side R L + cap R 0 + cap R L := rfl

private theorem embed_add (z L : ℝ) (y : Plane) :
    embed (z + L, y) = embed (z, y) + L • zAxis := by
  ext i
  fin_cases i <;> simp [embed, zAxis]

private theorem wall_measurable (R : ℝ) :
    Measurable (fun q : ℝ × RelativeDegree.Circle => wallPoint R q.1 q.2) :=
  embed_measurable.comp (measurable_fst.prodMk (by unfold rim; fun_prop))

private theorem face_measurable (z : ℝ) : Measurable (fun y => embed (z,y)) :=
  embed_measurable.comp (measurable_const.prodMk measurable_id)

/- Use half-open intervals only in the measure identity, so the interface
is counted once and has zero volume and zero lateral area. -/
private theorem dz_double (hl : 0 < L) :
    dz (L + L) = dz L + (dz L).map (· + L) := by
  have hpre : (fun z : ℝ => z + L) ⁻¹' Ioc L (L + L) = Ioc 0 L := by
    ext z
    simp only [mem_preimage, mem_Ioc, add_le_add_iff_right]
    simp
  have hmap := Measure.restrict_map (μ := volume) (measurable_add_const L)
    (measurableSet_Ioc (a := L) (b := L + L))
  rw [(measurePreserving_add_right volume L).map_eq, hpre] at hmap
  simp only [dz, restrict_Ioo_eq_restrict_Ioc]
  rw [← Ioc_union_Ioc_eq_Ioc hl.le (show L ≤ L + L by linarith),
    Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, hmap]

private theorem split_product {X : Type} [MeasurableSpace X]
    (hl : 0 < L) (μ : Measure X) [SFinite μ] {f : ℝ × X → Space} (hf : Measurable f)
    (hadd : ∀ z y, f (z + L, y) = f (z, y) + L • zAxis) :
    ((dz (L + L)).prod μ).map f =
      ((dz L).prod μ).map f + (((dz L).prod μ).map f).map (· + L • zAxis) := by
  let : IsFiniteMeasure (dz L) := by unfold dz; infer_instance
  have hm := Measure.map_prod_map (dz L) μ (measurable_add_const L) measurable_id
  rw [Measure.map_id] at hm
  rw [dz_double hl, Measure.add_prod, Measure.map_add _ _ hf, hm,
    Measure.map_map hf (by fun_prop), Measure.map_map (measurable_add_const _) hf]
  have he : f ∘ Prod.map (· + L) id = (· + L • zAxis) ∘ f := by
    funext q
    exact hadd q.1 q.2
  rw [he]

private theorem bulk_double (R : ℝ) (hl : 0 < L) :
    cyl R (L + L) = cyl R L + (cyl R L).map (· + L • zAxis) := by
  let : IsFiniteMeasure (area R) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact split_product hl (area R) embed_measurable (fun z y => embed_add z L y)

private theorem side_double (R : ℝ) (hl : 0 < L) :
    side R (L + L) = side R L + (side R L).map (· + L • zAxis) := by
  unfold side
  rw [split_product hl arc (wall_measurable R) (fun z p => embed_add z L (rim R p)),
    smul_add, Measure.map_smul _ (measurable_add_const _).aemeasurable]

private theorem cap_double (R L : ℝ) :
    cap R (L + L) = (cap R L).map (· + L • zAxis) := by
  unfold cap
  rw [Measure.map_map (measurable_add_const _) (face_measurable L)]
  exact congrArg (fun f => (area R).map f) (funext (embed_add L L))

private theorem bulk_height (R L : ℝ) :
    ∀ᵐ x ∂cyl R L, x 2 ∈ Ioo 0 L := by
  let : IsFiniteMeasure (area R) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  apply (ae_map_iff embed_measurable.aemeasurable
    (measurableSet_Ioo.preimage (by fun_prop))).mpr
  have hz : ∀ᵐ z ∂dz L, z ∈ Ioo 0 L := ae_restrict_mem measurableSet_Ioo
  exact Measure.quasiMeasurePreserving_fst.ae hz

private theorem side_height (hr : 0 < R) (L : ℝ) :
    ∀ᵐ x ∂side R L, x 2 ∈ Ioo 0 L := by
  apply (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr hr).ne').mpr
  apply (ae_map_iff (wall_measurable R).aemeasurable
    (measurableSet_Ioo.preimage (by fun_prop))).mpr
  have hz : ∀ᵐ z ∂dz L, z ∈ Ioo 0 L := ae_restrict_mem measurableSet_Ioo
  exact Measure.quasiMeasurePreserving_fst.ae hz

private theorem cap_height (R z : ℝ) : ∀ᵐ x ∂cap R z, x 2 = z := by
  apply (ae_map_iff (face_measurable z).aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)).mpr
  exact Eventually.of_forall fun _ => rfl

private def foldHeight (L : ℝ) (x : Space) :=
  if x 2 < L then x else x - L • zAxis

private def doubled (L : ℝ) (b : Scalar) : Scalar :=
  ⟨b.val ∘ foldHeight L, b.g ∘ foldHeight L, b.tr ∘ foldHeight L⟩

private theorem fold_lower {x : Space} (h : x 2 < L) : foldHeight L x = x :=
  ite_eq_left h

private theorem fold_upper {x : Space} (h : 0 ≤ x 2) (L : ℝ) :
    foldHeight L (x + L • zAxis) = x := by
  have h' : L ≤ (x + L • zAxis) 2 := by simp [zAxis, h]
  rw [foldHeight, ite_eq_right h'.not_gt, add_sub_cancel_right]

private theorem lp_double {μ : Measure Space} {f : Space → ℝ}
    (hf : MemLp f 2 μ) (hz : ∀ᵐ x ∂μ, x 2 ∈ Ioo 0 L) :
    MemLp (f ∘ foldHeight L) 2 (μ + μ.map (· + L • zAxis)) := by
  apply MemLp.add_measure
  · apply hf.ae_eq
    filter_upwards [hz] with x hx
    simp only [Function.comp_apply, fold_lower hx.2]
  · apply (measurableEmbedding_addRight _).memLp_map_measure_iff.mpr
    apply hf.ae_eq
    filter_upwards [hz] with x hx
    simp only [Function.comp_apply, fold_upper hx.1.le]

private theorem trace_lp (hr : 0 < R) (hl : 0 < L) (hb : b.H1 (body R L)) :
    MemLp (doubled L b).tr 2 (body R (L + L)).σ := by
  have ht := hb.2.1
  rw [boundary, memLp_add_measure, memLp_add_measure] at ht
  rw [boundary, side_double R hl, cap_double R L]
  refine ((lp_double ht.1.1 (side_height hr L)).add_measure ?_).add_measure ?_
  · apply ht.1.2.ae_eq
    filter_upwards [cap_height R 0] with x hx
    simp only [Function.comp_apply, fold_lower (hx.trans_lt hl)]
  · apply (measurableEmbedding_addRight _).memLp_map_measure_iff.mpr
    apply ht.2.ae_eq
    filter_upwards [cap_height R L] with x hx
    simp only [Function.comp_apply, fold_upper (hl.le.trans_eq hx.symm)]

private theorem shifted_test (hφ : Test φ) (L : ℝ) :
    Test (fun x => φ (x + L • zAxis)) :=
  ⟨hφ.smooth.comp (contDiff_id.add contDiff_const),
    hφ.compact.comp_homeomorph (Homeomorph.addRight (L • zAxis))⟩

private theorem integral_double {μ : Measure Space} {F f g : Space → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h₀ : F =ᵐ[μ] f) (h₁ : (fun x => F (x + L • zAxis)) =ᵐ[μ] g) :
    (∫ x, F x ∂(μ + μ.map (· + L • zAxis))) =
      (∫ x, f x ∂μ) + (∫ x, g x ∂μ) := by
  have he := measurableEmbedding_addRight (L • zAxis)
  have hu : Integrable F (μ.map (· + L • zAxis)) :=
    he.integrable_map_iff.mpr (hg.congr h₁.symm)
  rw [integral_add_measure (hf.congr h₀.symm) hu, he.integral_map,
    integral_congr_ae h₀, integral_congr_ae h₁]

private def bulk (b : Scalar) (φ : Space → ℝ) (i : Fin 3) (x : Space) :=
  b.val x * diff i φ x + b.g x i * φ x

private theorem bulk_int (hb : b.H1 (body R L)) (hφ : Test φ) (i : Fin 3) :
    Integrable (bulk b φ i) (cyl R L) := by
  rw [← body_volume]
  exact (memLp_one_iff_integrable.mp (hb.1.mul ((hφ.partial i).lp _))).add
    (memLp_one_iff_integrable.mp ((hb.2.2.1 i).mul (hφ.lp _)))

private theorem bulk_sum (hl : 0 < L) (hb : b.H1 (body R L)) (hφ : Test φ) (i : Fin 3) :
    (∫ x, bulk (doubled L b) φ i x ∂cyl R (L + L)) =
      (∫ x, bulk b φ i x ∂cyl R L) +
      (∫ x, bulk b (fun t => φ (t + L • zAxis)) i x ∂cyl R L) := by
  rw [bulk_double R hl]
  apply integral_double (bulk_int hb hφ i) (bulk_int hb (shifted_test hφ L) i)
  · filter_upwards [bulk_height R L] with x hx
    simp only [bulk, doubled, Function.comp_apply, fold_lower hx.2]
  · filter_upwards [bulk_height R L] with x hx
    simp only [bulk, doubled, Function.comp_apply, fold_upper hx.1.le, diff,
      fderiv_comp_add_right]

/- On the lateral wall the normal has no vertical component and is
unchanged by translation. On a cap we use the upward normal, then
subtract the bottom integral. -/
private def lateral (R : ℝ) (b : Scalar) (φ : Space → ℝ) (i : Fin 3) (x : Space) :=
  b.tr x * φ x * ![x 0 / R, x 1 / R, (0 : ℝ)] i

private def face (R z : ℝ) (b : Scalar) (φ : Space → ℝ) (i : Fin 3) :=
  ∫ y, b.tr (embed (z,y)) * φ (embed (z,y)) * axial 1 i ∂area R

private theorem weighted_int {μ : Measure Space} [IsFiniteMeasure μ]
    {t w : Space → ℝ} (ht : MemLp t 2 μ) (hφ : Test φ) (hw : Continuous w) :
    Integrable (fun x => t x * φ x * w x) μ := by
  simp_rw [mul_assoc]
  have hw' : MemLp (fun x => φ x * w x) 2 μ :=
    (hφ.smooth.continuous.mul hw).memLp_of_hasCompactSupport hφ.compact.mul_right
  exact memLp_one_iff_integrable.mp (ht.mul hw')

private theorem lateral_int (ht : MemLp b.tr 2 (side R L)) (hφ : Test φ) (i : Fin 3) :
    Integrable (lateral R b φ i) (side R L) := by
  let : IsFiniteMeasure (dz L) := by unfold dz; infer_instance
  let : IsFiniteMeasure (side R L) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  exact weighted_int ht hφ (w := fun x => ![x 0 / R, x 1 / R, (0 : ℝ)] i)
    (by fin_cases i <;> simp <;> fun_prop)

private theorem lateral_sum (hr : 0 < R) (hl : 0 < L) (hb : b.H1 (body R L))
    (hφ : Test φ) (i : Fin 3) :
    (∫ x, lateral R (doubled L b) φ i x ∂side R (L + L)) =
      (∫ x, lateral R b φ i x ∂side R L) +
      (∫ x, lateral R b (fun t => φ (t + L • zAxis)) i x ∂side R L) := by
  have ht := hb.2.1
  rw [boundary, memLp_add_measure, memLp_add_measure] at ht
  rw [side_double R hl]
  apply integral_double (lateral_int ht.1.1 hφ i) (lateral_int ht.1.1 (shifted_test hφ L) i)
  · filter_upwards [side_height hr L] with x hx
    simp only [lateral, doubled, Function.comp_apply, fold_lower hx.2]
  · filter_upwards [side_height hr L] with x hx
    simp only [lateral, doubled, Function.comp_apply, fold_upper hx.1.le]
    simp [zAxis]

private theorem boundary_parts (hr : 0 < R) (hl : 0 < L)
    (ht : MemLp b.tr 2 (body R L).σ) (hφ : Test φ) (i : Fin 3) :
    (∫ x, b.tr x * φ x * (body R L).ν x i ∂(body R L).σ) =
      (∫ x, lateral R b φ i x ∂side R L) + face R L b φ i - face R 0 b φ i := by
  let F := fun x => b.tr x * φ x * (body R L).ν x i
  rw [boundary, memLp_add_measure, memLp_add_measure] at ht
  have hs : F =ᵐ[side R L] lateral R b φ i := by
    filter_upwards [side_height hr L] with x hx
    simp only [F, body, ite_eq_right hx.1.ne', ite_eq_right hx.2.ne, lateral]
  have hi := (lateral_int ht.1.1 hφ i).congr hs.symm
  have h0 (x : Space) (hx : x 2 = 0) : (body R L).ν x i = -(axial 1 i) := by
    simp only [body, ite_eq_left hx]
    fin_cases i <;> simp [axial]
  have hL (x : Space) (hx : x 2 = L) : (body R L).ν x i = axial 1 i := by
    simp [body, hx, hl.ne']
  have hf (z c : ℝ) (hz : MemLp b.tr 2 (cap R z))
      (hc : ∀ x : Space, x 2 = z → (body R L).ν x i = c) : Integrable F (cap R z) := by
    let : IsFiniteMeasure (area R) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    let : IsFiniteMeasure (cap R z) := Measure.isFiniteMeasure_map _ _
    apply (weighted_int hz hφ (continuous_const (y := c))).congr
    filter_upwards [cap_height R z] with x hx
    simp only [F, hc x hx]
  have hi₀ := hf _ _ ht.1.2 h0
  have hiL := hf _ _ ht.2 hL
  change (∫ x, F x ∂(side R L + cap R 0 + cap R L)) = _
  rw [integral_add_measure (hi.add_measure hi₀) hiL, integral_add_measure hi hi₀,
    integral_congr_ae hs, cap, cap,
    integral_map (face_measurable 0).aemeasurable hi₀.aestronglyMeasurable,
    integral_map (face_measurable L).aemeasurable hiL.aestronglyMeasurable]
  simp only [F, h0 (embed (0,_)) rfl, hL (embed (L,_)) rfl, mul_neg, integral_neg, face]
  ring

private theorem face_bottom (R : ℝ) (hl : 0 < L) (b : Scalar) (φ : Space → ℝ) (i : Fin 3) :
    face R 0 (doubled L b) φ i = face R 0 b φ i := by
  apply integral_congr_ae
  filter_upwards with y
  have hx : embed (0,y) 2 < L := hl
  simp only [doubled, Function.comp_apply, fold_lower hx]

private theorem face_top (R : ℝ) (hl : 0 < L) (b : Scalar) (φ : Space → ℝ) (i : Fin 3) :
    face R (L + L) (doubled L b) φ i = face R L b (fun x => φ (x + L • zAxis)) i := by
  apply integral_congr_ae
  filter_upwards with y
  have hx : 0 ≤ embed (L,y) 2 := hl.le
  simp only [doubled, Function.comp_apply, embed_add L L, fold_upper hx]

private theorem face_inner (hp : scalarPeriodic R L b) (φ : Space → ℝ) (i : Fin 3) :
    face R 0 b (fun x => φ (x + L • zAxis)) i = face R L b φ i := by
  apply integral_congr_ae
  filter_upwards [hp] with y hy
  rw [hy, ← embed_add, zero_add]

private theorem weak (hr : 0 < R) (hl : 0 < L) (hb : b.H1 (body R L))
    (hφ : Test φ) (i : Fin 3) :
    (∫ x, bulk b φ i x ∂cyl R L) =
      (∫ x, lateral R b φ i x ∂side R L) + face R L b φ i - face R 0 b φ i := by
  rw [← body_volume]
  exact (hb.2.2.2 φ hφ.smooth hφ.compact i).trans (boundary_parts hr hl hb.2.1 hφ i)

private theorem doubled_h1 (hr : 0 < R) (hl : 0 < L) (hb : b.H1 (body R L))
    (hp : scalarPeriodic R L b) : (doubled L b).H1 (body R (L + L)) := by
  have ht := trace_lp hr hl hb
  refine ⟨?_, ht, fun i => ?_, ?_⟩
  · rw [body_volume, bulk_double R hl]
    exact lp_double (show MemLp b.val 2 (cyl R L) by rw [← body_volume]; exact hb.1)
      (bulk_height R L)
  · rw [body_volume, bulk_double R hl]
    exact lp_double (Mixed.grad_lp hb i) (bulk_height R L)
  intro φ hsm hc i
  have hφ : Test φ := ⟨hsm, hc⟩
  rw [body_volume, boundary_parts hr (add_pos hl hl) ht hφ i]
  change (∫ x, bulk (doubled L b) φ i x ∂cyl R (L + L)) = _
  rw [bulk_sum hl hb hφ, weak hr hl hb hφ, weak hr hl hb (shifted_test hφ L),
    lateral_sum hr hl hb hφ, face_bottom R hl, face_top R hl, face_inner hp]
  ring

end Stack

open Stack

/-- Equal Sobolev traces on the two caps allow two translated copies to
be glued into a single H¹ scalar. The weak gradients agree with the
original gradient on both copies. -/
theorem stack_periodic {R L : ℝ} {b : Scalar} (hr : 0 < R) (hl : 0 < L)
    (hb : b.H1 (body R L)) (hp : scalarPeriodic R L b) :
    ∃ a : Scalar, a.H1 (body R (L + L)) ∧
    (∀ᵐ x ∂cyl R L, a.val x = b.val x ∧ a.g x = b.g x) ∧
    (∀ᵐ x ∂cyl R L, a.val (x + L • zAxis) = b.val x ∧ a.g (x + L • zAxis) = b.g x) := by
  refine ⟨doubled L b, doubled_h1 hr hl hb hp, ?_, ?_⟩
  · filter_upwards [bulk_height R L] with x hx
    simp [doubled, fold_lower hx.2]
  · filter_upwards [bulk_height R L] with x hx
    simp [doubled, fold_upper hx.1.le]

end Nematic.Cylinder
