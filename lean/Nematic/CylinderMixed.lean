-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EndGreen
public import Nematic.CylinderMixedDisk
public import Nematic.ScalarTest

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.Cylinder
open RelativeDegree
open SurfaceTrace (Test diff)

/-! Approximate the first scalar only. The weak equation for the second
scalar can then be tested with either first partial of the approximant.
The two bulk Hessian terms coincide. We compute all three boundary terms
with the actual measure and normals of `RelativeDegree.body`. -/

/-- Density of smooth functions on the closed cylinder, with L² convergence
of both end traces. Only the gradient part of bulk convergence is needed. -/
def SmoothCapDensity (R L : ℝ) : Prop :=
  ∀ a : Scalar, a.H1 (body R L) → ∃ u : ℕ → Space → ℝ, (∀ n, Test (u n)) ∧
    (∀ i, L2Limit (cyl R L) (fun n => diff i (u n)) (fun x => a.g x i)) ∧
    ∀ z, z = 0 ∨ z = L →
      L2Limit (area R) (fun n y => u n (embed (z,y))) (fun y => a.tr (embed (z,y)))

namespace Mixed
variable {R L z : ℝ} {a b : Scalar} {φ : Space → ℝ}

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

private theorem disk_lp {f : Plane → ℝ} (hf : ContinuousOn f (Metric.closedBall 0 R)) :
    MemLp f 2 (area R) := by
  apply (memLp_two_iff_integrable_sq
    ((hf.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)).mpr
  exact ((hf.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
    Metric.ball_subset_closedBall

private theorem cap_lp (hφ : Test φ) (z : ℝ) :
    MemLp (fun y => φ (embed (z,y))) 2 (area R) :=
  disk_lp (hφ.smooth.continuous.comp (cont_face z)).continuousOn

private theorem bulk_lp (hφ : Test φ) : MemLp φ 2 (cyl R L) := by
  rw [← body_volume]
  exact hφ.lp _

theorem grad_lp (hb : b.H1 (body R L)) (i : Fin 3) :
    MemLp (fun x => b.g x i) 2 (cyl R L) := by
  rw [← body_volume]
  exact hb.2.2.1 i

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

private theorem surface_int (hb : b.H1 (body R L)) (hφ : Test φ) (j : Fin 3) :
    Integrable (fun x => b.tr x * φ x * (body R L).ν x j) (body R L).σ := by
  simp_rw [mul_assoc]
  exact prod_int hb.2.1 (normal_lp hφ j)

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

private theorem horizontal_flux (hr : 0 < R) (hl : 0 < L) (hb : b.H1 (body R L))
    (hφ : Test φ) (i : Fin 2) :
    (∫ x, b.tr x * φ x * (body R L).ν x i.castSucc ∂(body R L).σ) =
      R * ∫ z, ∫ p, b.tr (wallPoint R z p) * φ (wallPoint R z p) * p.val i ∂arc ∂dz L := by
  have hax (c : ℝ) : axial c i.castSucc = 0 := by fin_cases i <;> rfl
  rw [surface hr (surface_int hb hφ _)]
  simp only [bottom_normal, top_normal hl, hax, mul_zero, integral_zero, add_zero]
  apply congrArg (R * ·)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 L)
    measurableSet_Ioo] with z hz
  apply integral_congr_ae
  filter_upwards with p
  rw [side_normal hr hz]
  fin_cases i <;> rfl

private theorem vertical_flux (hr : 0 < R) (hl : 0 < L) (hb : b.H1 (body R L))
    (hφ : Test φ) :
    (∫ x, b.tr x * φ x * (body R L).ν x 2 ∂(body R L).σ) =
      (∫ y, b.tr (embed (L,y)) * φ (embed (L,y)) ∂area R) -
      (∫ y, b.tr (embed (0,y)) * φ (embed (0,y)) ∂area R) := by
  rw [surface hr (surface_int hb hφ _)]
  have hz : (∫ z, ∫ p, b.tr (wallPoint R z p) * φ (wallPoint R z p) *
      (body R L).ν (wallPoint R z p) 2 ∂arc ∂dz L) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 L)
      measurableSet_Ioo] with z h
    simp [side_normal hr h]
  rw [hz]
  simp [bottom_normal, top_normal hl, axial, integral_neg, sub_eq_add_neg, add_comm]

/-- The two terms are kept separate to use continuity of the L² pairing. -/
def tested (R L : ℝ) (φ : Space → ℝ) (b : Scalar) (i : Fin 3) :=
  (∫ x, diff 2 φ x * b.g x i ∂cyl R L) - (∫ x, diff i φ x * b.g x 2 ∂cyl R L)

private theorem tested_limit (ha : a.H1 (body R L)) (hb : b.H1 (body R L))
    {u : ℕ → Space → ℝ} (ht : ∀ n, Test (u n))
    (hu : ∀ i, L2Limit (cyl R L) (fun n => diff i (u n)) (fun x => a.g x i)) (i : Fin 3) :
    Tendsto (fun n => tested R L (u n) b i) atTop (𝓝 (∫ x, minor i a b x ∂cyl R L)) := by
  unfold minor
  rw [integral_sub (prod_int (grad_lp ha 2) (grad_lp hb i))
    (prod_int (grad_lp ha i) (grad_lp hb 2))]
  exact (pairing (hu 2) (fun n => bulk_lp ((ht n).partial 2)) (grad_lp hb i)).sub
    (pairing (hu i) (fun n => bulk_lp ((ht n).partial i)) (grad_lp hb 2))

private theorem weak (hb : b.H1 (body R L)) (hφ : Test φ) (i : Fin 3) :
    (∫ x, b.val x * diff i φ x ∂cyl R L) + (∫ x, φ x * b.g x i ∂cyl R L) =
      (∫ x, b.tr x * φ x * (body R L).ν x i ∂(body R L).σ) := by
  rw [← body_volume, ← hb.2.2.2 φ hφ.smooth hφ.compact i]
  simp_rw [mul_comm (φ _)]
  exact (integral_add (prod_int hb.1 ((hφ.partial i).lp _))
    (prod_int (hb.2.2.1 i) (hφ.lp _))).symm

def wallTerm (R L : ℝ) (φ : Space → ℝ) (b : Scalar) (i : Fin 2) :=
  R * ∫ z, ∫ p, b.tr (wallPoint R z p) * diff 2 φ (wallPoint R z p) * p.val i ∂arc ∂dz L

def faceTerm (R z : ℝ) (φ : Space → ℝ) (b : Scalar) (i : Fin 2) :=
  ∫ y, b.tr (embed (z,y)) * diff i.castSucc φ (embed (z,y)) ∂area R

/-- Testing the second scalar twice cancels the identical Hessian integrals. -/
theorem tested_eq (hr : 0 < R) (hl : 0 < L) (hb : b.H1 (body R L))
    (hφ : Test φ) (i : Fin 2) :
    tested R L φ b i.castSucc = wallTerm R L φ b i -
      (faceTerm R L φ b i - faceTerm R 0 φ b i) := by
  have hx := (weak hb (hφ.partial 2) i.castSucc).trans
    (horizontal_flux hr hl hb (hφ.partial 2) i)
  have hz := (weak hb (hφ.partial i.castSucc) 2).trans
    (vertical_flux hr hl hb (hφ.partial i.castSucc))
  simp_rw [hφ.symm i.castSucc 2] at hx
  unfold tested wallTerm faceTerm
  rw [← hx, ← hz, add_sub_add_left_eq_sub]

private theorem axial_deriv (hφ : Test φ) (y : Plane) (z : ℝ) :
    HasDerivAt (fun t => φ (embed (t,y))) (diff 2 φ (embed (z,y))) z := by
  have h : HasDerivAt (fun t => embed (t,y)) (Global.axisVector 2) z := by
    have he : (fun t => embed (t,y)) = fun t => embed (0,y) + t • Global.axisVector 2 := by
      funext t
      ext j
      fin_cases j <;> simp [embed, Global.axisVector]
    rw [he]
    simpa using ((hasDerivAt_id' z).smul_const (Global.axisVector 2)).const_add (embed (0,y))
  exact (hφ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z h

private theorem regular_cap (hφ : Test φ) (R z : ℝ) :
    Regular R (fun y => φ (embed (z,y))) (fun y => diff 0 φ (embed (z,y)))
      (fun y => diff 1 φ (embed (z,y))) := by
  refine ⟨(hφ.smooth.continuous.comp (cont_face z)).continuousOn,
    ((hφ.partial 0).smooth.continuous.comp (cont_face z)).continuousOn,
    ((hφ.partial 1).smooth.continuous.comp (cont_face z)).continuousOn, ?_⟩
  intro p _ v
  let w := v 0 • Global.axisVector 0 + v 1 • Global.axisVector 1
  have he : (fun t => embed (z, line p v t)) = fun t => embed (z,p) + t • w := by
    funext t
    ext j
    fin_cases j <;> simp [embed, line, w, Global.axisVector]
  have h := (hφ.smooth.differentiable (by simp) (embed (z,p))).hasFDerivAt.hasLineDerivAt w
  unfold HasLineDerivAt at h
  simp_rw [← congrFun he] at h
  simpa only [w, map_add, map_smul, smul_eq_mul, diff] using h

private def component (x y : Plane → ℝ) (i : Fin 2) (p : Plane) := ![x p, y p] i

private theorem regular_parts (hr : 0 < R) (hφ : Test φ) (z : ℝ) (i : Fin 2)
    {u x y : Plane → ℝ} (hu : Regular R u x y) :
    (∫ q, u q * diff i.castSucc φ (embed (z,q)) ∂area R) +
      (∫ q, component x y i q * φ (embed (z,q)) ∂area R) =
      R * ∫ p, u (rim R p) * (φ (wallPoint R z p) * p.val i) ∂arc := by
  let f := fun q => φ (embed (z,q))
  let df := fun j q => diff j φ (embed (z,q))
  obtain ⟨hf, hx, hy, hd⟩ := regular_cap hφ R z
  have hp : Regular R (fun q => u q * f q)
      (fun q => u q * df 0 q + x q * f q) (fun q => u q * df 1 q + y q * f q) := by
    refine ⟨hu.1.mul hf, (hu.1.mul hx).add (hu.2.1.mul hf),
      (hu.1.mul hy).add (hu.2.2.1.mul hf), ?_⟩
    intro p h v
    have he : line p v 0 = p := by ext j; fin_cases j <;> simp [line]
    have hm := (hu.2.2.2 p h v).mul (hd p h v)
    rw [he] at hm
    convert hm using 1
    dsimp only [f, df]
    ring
  have hc : MemLp (component x y i) 2 (area R) := by
    fin_cases i
    · exact disk_lp hu.2.1
    · exact disk_lp hu.2.2.1
  rw [← integral_add (prod_int (disk_lp hu.1) (cap_lp (hφ.partial _) z))
    (prod_int hc (cap_lp hφ z))]
  simp_rw [← mul_assoc]
  fin_cases i
  · exact diskGauss hr hp 0
  · exact diskGauss hr hp 1

private theorem rim_lp {u : Plane → ℝ} (hr : 0 < R)
    (hu : ContinuousOn u (Metric.closedBall 0 R)) : MemLp (u ∘ rim R) 2 arc := by
  have ht : Continuous (u ∘ rim R) := hu.comp_continuous (by unfold rim; fun_prop)
    (fun p => mem_closedBall_zero_iff.mpr (rim_norm hr p).le)
  exact ht.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem rim_test_lp (hφ : Test φ) (R z : ℝ) (i : Fin 2) :
    MemLp (fun p => φ (wallPoint R z p) * p.val i) 2 arc := by
  have hw : Continuous (wallPoint R z) :=
    (cont_wall R).comp (continuous_const.prodMk continuous_id)
  exact ((hφ.smooth.continuous.comp hw).mul (by fun_prop)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem face_grad_lp {u : Plane → ℝ} {g : Plane → Coord}
    {t : RelativeDegree.Circle → ℝ}
    (hu : H1 R u (fun y => g y 0) (fun y => g y 1) t) (i : Fin 2) :
    MemLp (fun y => g y i.castSucc) 2 (area R) := by
  obtain ⟨_, _, _, _, _, hx, hy, _⟩ := hu
  fin_cases i
  · exact hx.1
  · exact hy.1

/-- The disk trace formula for a Sobolev function against a smooth test
follows by applying the one-function formula to classical products. -/
theorem disk_parts (hr : 0 < R) (hφ : Test φ)
    {g : Plane → Coord} {t : RelativeDegree.Circle → ℝ}
    (hu : H1 R (fun y => b.tr (embed (z,y))) (fun y => g y 0) (fun y => g y 1) t)
    (i : Fin 2) :
    faceTerm R z φ b i + (∫ y, φ (embed (z,y)) * g y i.castSucc ∂area R) =
      R * ∫ p, t p * (φ (wallPoint R z p) * p.val i) ∂arc := by
  obtain ⟨u, x, y, hreg, hu', hx, hy, ht⟩ := hu
  have hc : L2Limit (area R) (fun n => component (x n) (y n) i)
      (fun q => g q i.castSucc) := by
    fin_cases i
    · exact hx
    · exact hy
  have hi (n : ℕ) : MemLp (component (x n) (y n) i) 2 (area R) := by
    fin_cases i
    · exact disk_lp (hreg n).2.1
    · exact disk_lp (hreg n).2.2.1
  have h₁ := pairing hu' (fun n => disk_lp (hreg n).1) (cap_lp (hφ.partial i.castSucc) z)
  have h₂ := pairing hc hi (cap_lp hφ z)
  have h₃ := pairing ht (fun n => rim_lp hr (hreg n).1) (rim_test_lp hφ R z i)
  simp_rw [mul_comm (φ _) (g _ _)]
  exact tendsto_nhds_unique_of_eventuallyEq (h₁.add h₂) (h₃.const_mul R)
    (Eventually.of_forall fun n => regular_parts hr hφ z i (hreg n))

private theorem wall_int (hφ : Test φ) {t : RelativeDegree.Circle → ℝ} (ht : MemLp t 2 arc)
    (R L : ℝ) (i : Fin 2) :
    Integrable (Function.uncurry fun z p => t p * (diff 2 φ (wallPoint R z p) * p.val i))
      ((dz L).prod arc) := by
  let : IsFiniteMeasure (dz L) := by unfold dz; infer_instance
  let F := fun q : ℝ × RelativeDegree.Circle => diff 2 φ (wallPoint R q.1 q.2) * q.2.val i
  have hc : Continuous F :=
    ((hφ.partial 2).smooth.continuous.comp (cont_wall R)).mul (by fun_prop)
  have hk : IsCompact (Icc 0 L ×ˢ (univ : Set RelativeDegree.Circle)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine prod_int (ht.comp_snd (dz L)) (MemLp.of_bound (f := F) hc.aestronglyMeasurable C ?_)
  have hz : ∀ᵐ z ∂dz L, z ∈ Ioo 0 L := ae_restrict_mem measurableSet_Ioo
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz] with q hq
  exact hC q ⟨Ioo_subset_Icc_self hq, mem_univ _⟩

private theorem axial_ftc (hl : 0 < L) (hφ : Test φ) (y : Plane) :
    (∫ z, diff 2 φ (embed (z,y)) ∂dz L) = φ (embed (L,y)) - φ (embed (0,y)) := by
  have hc : Continuous (fun z => diff 2 φ (embed (z,y))) :=
    (hφ.partial 2).smooth.continuous.comp (cont_embed.comp (continuous_id.prodMk continuous_const))
  unfold dz
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => axial_deriv hφ y z)
    (hc.intervalIntegrable _ _)

/-- With height-independent wall data, Fubini and the ordinary FTC leave
precisely the two circle integrals in the cap integration by parts. -/
theorem wall_eq (hl : 0 < L) (hφ : Test φ) {t : RelativeDegree.Circle → ℝ}
    (ht : MemLp t 2 arc) (hw : scalarWall R L b t) (i : Fin 2) :
    wallTerm R L φ b i =
      (R * ∫ p, t p * (φ (wallPoint R L p) * p.val i) ∂arc) -
      (R * ∫ p, t p * (φ (wallPoint R 0 p) * p.val i) ∂arc) := by
  let : IsFiniteMeasure (dz L) := by unfold dz; infer_instance
  have he : wallTerm R L φ b i =
      R * ∫ z, ∫ p, t p * (diff 2 φ (wallPoint R z p) * p.val i) ∂arc ∂dz L := by
    apply congrArg (R * ·)
    apply integral_congr_ae
    filter_upwards [hw] with z hz
    apply integral_congr_ae
    filter_upwards [hz] with p hp
    rw [hp, mul_assoc]
  rw [he, integral_integral_swap (wall_int hφ ht R L i), ← mul_sub,
    ← integral_sub (prod_int ht (rim_test_lp hφ R L i)) (prod_int ht (rim_test_lp hφ R 0 i))]
  apply congrArg (R * ·)
  apply integral_congr_ae
  filter_upwards with p
  rw [integral_const_mul, integral_mul_const, ← mul_sub, ← sub_mul]
  unfold wallPoint
  rw [axial_ftc hl hφ]

private theorem cap_test (hr : 0 < R) (hl : 0 < L)
    (hb : b.H1 (body R L)) {t : RelativeDegree.Circle → ℝ} (hw : scalarWall R L b t)
    {g h : Plane → Coord}
    (h₀ : H1 R (fun y => b.tr (embed (0,y))) (fun y => g y 0) (fun y => g y 1) t)
    (hL : H1 R (fun y => b.tr (embed (L,y))) (fun y => h y 0) (fun y => h y 1) t)
    (hφ : Test φ) (i : Fin 2) :
    tested R L φ b i.castSucc =
      (∫ y, φ (embed (L,y)) * h y i.castSucc ∂area R) -
      (∫ y, φ (embed (0,y)) * g y i.castSucc ∂area R) := by
  have ht : MemLp t 2 arc := by
    obtain ⟨_, _, _, _, _, _, _, ht⟩ := h₀
    exact ht.1
  rw [tested_eq hr hl hb hφ i, wall_eq hl hφ ht hw,
    ← disk_parts hr hφ (b := b) (g := h) hL i,
    ← disk_parts hr hφ (b := b) (g := g) h₀ i]
  ring

private theorem planar_index {i : Fin 3} (hi : i ≠ 2) : ∃ j : Fin 2, j.castSucc = i :=
  ⟨⟨i.val, by omega⟩, rfl⟩

end Mixed

open Mixed

/-- Mixed integration by parts for matched caps. The H¹ end derivatives
of the second scalar are paired with the L² traces of the first. -/
theorem capIBP_of_density {R L : ℝ} (hr : 0 < R) (hl : 0 < L)
    (hd : SmoothCapDensity R L) : CapIBP R L := by
  intro a b ha hb t hw g h h₀ hL i hi
  obtain ⟨j, rfl⟩ := planar_index hi
  obtain ⟨u, ht, hu, hend⟩ := hd a ha
  have htop := hend L (Or.inr rfl)
  have hbot := hend 0 (Or.inl rfl)
  have hn := face_grad_lp (g := h) hL j
  have hs := face_grad_lp (g := g) h₀ j
  refine ⟨prod_int htop.1 hn, prod_int hbot.1 hs, ?_⟩
  have h₁ := pairing htop (fun n => cap_lp (ht n) L) hn
  have h₂ := pairing hbot (fun n => cap_lp (ht n) 0) hs
  exact tendsto_nhds_unique_of_eventuallyEq (tested_limit ha hb ht hu j.castSucc) (h₁.sub h₂)
    (Eventually.of_forall fun n => cap_test hr hl hb hw (g := g) (h := h) h₀ hL (ht n) j)

/-- The periodic test can be taken on the other factor. In this order,
the smooth approximants need only agree at the caps. Their values on
the lateral wall can vary freely. -/
theorem periodicIBP_of_equal_ends {R L : ℝ} (hr : 0 < R) (hl : 0 < L)
    (hd : ∀ b : Scalar, b.H1 (body R L) → scalarPeriodic R L b →
      ∃ u : ℕ → Space → ℝ, (∀ n, Test (u n) ∧ ∀ y, u n (embed (0,y)) = u n (embed (L,y))) ∧
        ∀ i, L2Limit (cyl R L) (fun n => diff i (u n)) (fun x => b.g x i)) :
    PeriodicIBP R L := by
  intro a b ha hb hpa hpb hw i hi
  obtain ⟨j, rfl⟩ := planar_index hi
  obtain ⟨c, hc⟩ := hw
  obtain ⟨u, ht, hu⟩ := hd b hb hpb
  have hv (n : ℕ) : tested R L (u n) a j.castSucc = 0 := by
    obtain ⟨φ, he⟩ := ht n
    have hcap (y : Plane) (hy : y ∈ disk R) :
        diff j.castSucc (u n) (embed (0,y)) = diff j.castSucc (u n) (embed (L,y)) := by
      let v : Plane := EuclideanSpace.single j 1
      have h₀ := (regular_cap φ R 0).2.2.2 y hy v
      have hL := (regular_cap φ R L).2.2.2 y hy v
      simp_rw [he] at h₀
      have h := h₀.unique hL
      fin_cases j <;> simpa [v] using h
    have hf : faceTerm R 0 (u n) a j = faceTerm R L (u n) a j := by
      apply integral_congr_ae
      filter_upwards [hpa, ae_restrict_mem (μ := (volume : Measure Plane)) (s := disk R)
        measurableSet_ball] with y h hy
      rw [h, hcap y hy]
    rw [tested_eq hr hl ha φ j, hf, wall_eq hl φ (memLp_const c) hc j]
    simp only [wallPoint, he, sub_self]
  have hz : (∫ x, minor j.castSucc b a x ∂cyl R L) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      (tested_limit hb ha (fun n => (ht n).1) hu j.castSucc)
      tendsto_const_nhds (Eventually.of_forall hv)
  have heq : minor j.castSucc a b = fun x => -minor j.castSucc b a x := by
    funext x
    unfold minor
    ring
  rw [heq, integral_neg, hz, neg_zero]

end Nematic.Cylinder
