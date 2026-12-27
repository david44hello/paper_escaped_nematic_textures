-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.RimData

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder
open RelativeDegree SurfaceTrace

open scoped ContDiff

namespace RimCutoff

variable {R L z t ε : ℝ} {φ : Space → ℝ}

/-- The two transverse coordinates at the selected rim. Squared horizontal
radius keeps the cutoff smooth even on the cylinder axis. -/
private def offset (R z : ℝ) (x : Space) : Plane :=
  !₂[x 0 ^ 2 + x 1 ^ 2 - R ^ 2, x 2 - z]

private theorem offset_smooth (R z : ℝ) : ContDiff ℝ ∞ (offset R z) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space => x i) :=
    (PiLp.proj 2 _ i : Space →L[ℝ] ℝ).contDiff
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (((hc 0).pow 2).add ((hc 1).pow 2)).sub contDiff_const
  · exact (hc 2).sub contDiff_const

private theorem offset_fst (R z t : ℝ) (y : Plane) :
    offset R z (embed (t,y)) 0 = ‖y‖ ^ 2 - R ^ 2 := by
  simp [offset, embed, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem radial_le (R z t : ℝ) (y : Plane) :
    |‖y‖ ^ 2 - R ^ 2| ≤ ‖offset R z (embed (t,y))‖ := by
  rw [← offset_fst R z t, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

private theorem height_le (R z t : ℝ) (y : Plane) :
    |t - z| ≤ ‖offset R z (embed (t,y))‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (offset R z (embed (t,y))) 1

private theorem offset_pos {y : Plane} (hy : y ∈ disk R) (z t : ℝ) :
    0 < ‖offset R z (embed (t,y))‖ := by
  have h : ‖y‖ < R := mem_ball_zero_iff.mp hy
  apply lt_of_lt_of_le _ (radial_le R z t y)
  exact abs_pos.mpr (sub_ne_zero.mpr (pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0)).ne)

private def tube (R z ε : ℝ) : Set Space := {x | ‖offset R z x‖ ≤ ε}

private theorem tube_meas (R z ε : ℝ) : MeasurableSet (tube R z ε) :=
  measurableSet_le (offset_smooth R z).continuous.norm.measurable measurable_const

private theorem disk_real (hr : 0 ≤ R) : volume.real (disk R) = R ^ 2 * π := by
  rw [disk, measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- In the open cylinder the tube lies in a height interval of length 2ε
times an annulus of area πε. -/
private theorem tube_volume (hr : 0 < R) (he : 0 < ε) (her : ε ≤ R ^ 2) (L z : ℝ) :
    (cyl R L).real (tube R z ε) ≤ 2 * π * ε ^ 2 := by
  let r := √(R ^ 2 - ε)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrs : r ^ 2 = R ^ 2 - ε := Real.sq_sqrt (sub_nonneg.mpr her)
  have hrR : r ≤ R := by nlinarith
  have hsub : embed ⁻¹' tube R z ε ⊆ Icc (z - ε) (z + ε) ×ˢ (disk r)ᶜ := by
    rintro ⟨t,y⟩ (h : ‖offset R z (embed (t,y))‖ ≤ ε)
    have ht := abs_le.mp ((height_le R z t y).trans h)
    have hy := abs_le.mp ((radial_le R z t y).trans h)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    change y ∉ disk r
    intro hmem
    have hlt : ‖y‖ < r := mem_ball_zero_iff.mp hmem
    nlinarith [norm_nonneg y]
  have hz : (dz L).real (Icc (z - ε) (z + ε)) ≤ 2 * ε := by
    rw [dz, measureReal_restrict_apply measurableSet_Icc]
    refine (measureReal_mono inter_subset_left).trans ?_
    rw [Real.volume_real_Icc_of_le (by linarith)]
    linarith
  have ha : (area R).real (disk r)ᶜ = ε * π := by
    rw [area, measureReal_restrict_apply (show MeasurableSet (disk r) from
      measurableSet_ball).compl, inter_comm, ← Set.sdiff_eq, measureReal_sdiff
      (show disk r ⊆ disk R from Metric.ball_subset_ball hrR) measurableSet_ball
      measure_ball_lt_top.ne,
      disk_real hr.le, disk_real hr0, hrs]
    ring
  let : IsFiniteMeasure (area R) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (dz L) := by unfold dz; infer_instance
  rw [cyl, map_measureReal_apply embed_measurable (tube_meas _ _ _)]
  refine (measureReal_mono hsub).trans ?_
  rw [measureReal_prod_prod, ha]
  exact (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ ε * π)).trans_eq (by ring)

private def bump : ContDiffBump (0 : Plane) := ⟨1/2, 1, by norm_num, by norm_num⟩

private def cut (R z ε : ℝ) (φ : Space → ℝ) : Space → ℝ :=
  φ * (bump ∘ (ε⁻¹ • offset R z))

private theorem cut_test (hφ : Test φ) (R z ε : ℝ) : Test (cut R z ε φ) :=
  ⟨hφ.smooth.mul (bump.contDiff.comp (contDiff_const.smul (offset_smooth R z))),
    hφ.compact.mul_right⟩

private theorem cut_zero (he : 0 < ε) {x : Space} (hx : ε ≤ ‖offset R z x‖) :
    cut R z ε φ x = 0 := by
  have h : bump.rOut ≤ dist (ε⁻¹ • offset R z x) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos he,
      ← div_eq_inv_mul, le_div_iff₀ he]
    simpa [bump] using hx
  exact mul_eq_zero_of_right _ (bump.zero_of_le_dist h)

private theorem cut_wall (hr : 0 < R) (he : 0 < ε) (hel : ε ≤ L)
    (hz : z = 0 ∨ z = L) (ht : t = 0 ∨ t = L) (p : RelativeDegree.Circle) :
    cut R z ε φ (wallPoint R t p) =
      if t = z then φ (wallPoint R t p) else 0 := by
  split_ifs with h
  · have hp : ‖rim R p‖ = R := by
      rw [rim, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        mem_sphere_zero_iff_norm.mp p.property, mul_one]
    have ho : offset R z (wallPoint R t p) = 0 := by
      ext i
      fin_cases i
      · change offset R z (embed (t,rim R p)) 0 = 0
        rw [offset_fst, hp, sub_self]
      · exact sub_eq_zero.mpr h
    have hb : bump 0 = 1 := bump.eventuallyEq_one.eq_of_nhds
    simp [cut, ho, hb]
  · apply cut_zero he
    refine le_trans hel (le_trans ?_ (height_le R z t (rim R p)))
    rcases hz with rfl | rfl <;> rcases ht with rfl | rfl <;>
      simp_all [abs_of_pos (he.trans_le hel)]

private theorem diff_zero (he : 0 < ε) {x : Space} (hx : x ∉ tube R z ε)
    (i : Fin 3) : diff i (cut R z ε φ) x = 0 := by
  have h : ε < ‖offset R z x‖ := lt_of_not_ge hx
  have hloc : cut R z ε φ =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [((offset_smooth R z).continuous.norm.continuousAt
      (x := x)).eventually (lt_mem_nhds h)] with y hy
    exact cut_zero he (le_of_lt hy)
  rw [diff, hloc.fderiv_eq, fderiv_const_apply]
  rfl

private theorem bump_le (y : Plane) : ‖bump y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
  exact bump.le_one

/-- The derivative of the quadratic coordinate need not be bounded globally.
Its product with the fixed test has compact support. -/
private theorem diff_bound (hφ : Test φ) (R z : ℝ) (i : Fin 3) :
    ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x, ‖diff i (cut R z ε φ) x‖ ≤ K / ε := by
  let D := fun x => fderiv ℝ (offset R z) x (Global.axisVector i)
  have hD : Continuous D :=
    ((offset_smooth R z).continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : HasCompactSupport (φ • D) := hφ.compact.smul_right
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous (hφ.smooth.continuous.smul hD)
  obtain ⟨A,hA⟩ := (hφ.partial i).compact.exists_bound_of_continuous
    (hφ.partial i).smooth.continuous
  have hb : ContDiff ℝ ∞ bump := bump.contDiff
  obtain ⟨B,hB⟩ := (bump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  refine ⟨B * C + A, ?_⟩
  intro ε he he1 x
  let y := ε⁻¹ • offset R z x
  have ho := (offset_smooth R z).differentiable (by simp) x
  have hs : DifferentiableAt ℝ (ε⁻¹ • offset R z) x := ho.const_smul _
  have hb' := hb.differentiable (by simp) y
  have hd : diff i (cut R z ε φ) x =
      φ x * fderiv ℝ bump y (ε⁻¹ • D x) + bump y * diff i φ x := by
    rw [diff, cut, fderiv_mul (hφ.smooth.differentiable (by simp) x) (hb'.comp x hs),
      fderiv_comp x hb' hs, fderiv_const_smul ho]
    rfl
  have h1 : ‖fderiv ℝ bump y (ε⁻¹ • D x)‖ ≤ B * (ε⁻¹ * ‖D x‖) := by
    apply ((fderiv ℝ bump y).le_opNorm _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos he]
    exact mul_le_mul_of_nonneg_right (hB y) (by positivity)
  rw [hd]
  calc
    _ ≤ ‖φ x‖ * ‖fderiv ℝ bump y (ε⁻¹ • D x)‖ + ‖bump y‖ * ‖diff i φ x‖ := by
      simpa only [norm_mul] using
        norm_add_le (φ x * fderiv ℝ bump y (ε⁻¹ • D x)) (bump y * diff i φ x)
    _ ≤ ‖φ x‖ * (B * (ε⁻¹ * ‖D x‖)) + 1 * A :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        (mul_le_mul (bump_le _) (hA x) (norm_nonneg _) zero_le_one)
    _ = B * ‖(φ • D) x‖ / ε + A := by
      rw [show (φ • D) x = φ x • D x from rfl, norm_smul]
      ring
    _ ≤ B * C / ε + A / ε := by
      refine add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hC x) hB0) he.le) ?_
      exact (le_div_iff₀ he).mpr (mul_le_of_le_one_right hA0 he1)
    _ = _ := (add_div _ _ _).symm

private theorem cyl_finite (R L : ℝ) : IsFiniteMeasure (cyl R L) := by
  let : IsFiniteMeasure (area R) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (dz L) := by unfold dz; infer_instance
  unfold cyl
  infer_instance

/-- The inverse thickness from differentiation is exactly compensated
in the squared integral by the two shrinking directions. -/
private theorem energy_bound (hr : 0 < R) (hφ : Test φ) (L z : ℝ) (i : Fin 3) :
    ∃ E : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ε ≤ R ^ 2 →
      (∫ x in tube R z ε, diff i (cut R z ε φ) x ^ 2 ∂cyl R L) ≤ E := by
  obtain ⟨K,hK⟩ := diff_bound hφ R z i
  refine ⟨K ^ 2 * (2 * π), ?_⟩
  intro ε he he1 her
  let : IsFiniteMeasure (cyl R L) := cyl_finite _ _
  refine (le_of_eq_of_le (Real.norm_of_nonneg
    (integral_nonneg (fun x => sq_nonneg (diff i (cut R z ε φ) x)))).symm ?_)
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    (C := (K / ε) ^ 2) ?_).trans ?_
  · exact fun x _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hK ε he he1 x) 2
  · refine (mul_le_mul_of_nonneg_left (tube_volume hr he her L z) (sq_nonneg _)).trans_eq ?_
    field_simp

private theorem cauchy {X : Type} [MeasurableSpace X] {μ : Measure X} {u v : X → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ‖∫ x, u x * v x ∂μ‖ ≤ √(∫ x, u x ^ 2 ∂μ) * √(∫ x, v x ^ 2 ∂μ) := by
  have hp : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := integral_mul_norm_le_Lp_mul_Lq hp (f := u) (g := v) (μ := μ)
    (by simpa using hu) (by simpa using hv)
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [norm_mul, Real.rpow_two, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow] using h

private theorem offset_pos_ae (R L z : ℝ) :
    ∀ᵐ x ∂cyl R L, 0 < ‖offset R z x‖ := by
  apply (ae_map_iff embed_measurable.aemeasurable
    (measurableSet_lt measurable_const (offset_smooth R z).continuous.norm.measurable)).mpr
  have hy : ∀ᵐ y ∂area R, y ∈ disk R := ae_restrict_mem measurableSet_ball
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hy] with p hp
  exact offset_pos hp z p.1

/-- Absolute continuity of the test's squared integral on the tubes, proved
directly by dominated convergence. -/
private theorem tube_limit {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (z : ℝ)
    {g : Space → ℝ} (hg : MemLp g 2 (cyl R L)) :
    Tendsto (fun n => ∫ x in tube R z (δ n), g x ^ 2 ∂cyl R L) atTop (𝓝 0) := by
  have hm (n : ℕ) := tube_meas R z (δ n)
  simp_rw [← integral_indicator (hm _)]
  rw [← integral_zero (μ := cyl R L) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun x => g x ^ 2)
    (fun n => (hg.integrable_sq.indicator (hm n)).aestronglyMeasurable) hg.integrable_sq ?_ ?_
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ tube R z (δ n)
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
    · rw [indicator_of_notMem hx, norm_zero]
      exact sq_nonneg _
  · filter_upwards [offset_pos_ae R L z] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hδ.eventually (gt_mem_nhds hx)] with n hn
    exact (indicator_of_notMem (show x ∉ tube R z (δ n) from not_le.mpr hn) _).symm

private theorem bulk_limit (hr : 0 < R) (hφ : Test φ) (z : ℝ)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hp : ∀ n, 0 < δ n)
    (h1 : ∀ n, δ n ≤ 1) (hr2 : ∀ n, δ n ≤ R ^ 2)
    (i : Fin 3) (g : Space → ℝ) (hg : MemLp g 2 (cyl R L)) :
    Tendsto (fun n => ∫ x, diff i (cut R z (δ n) φ) x * g x ∂cyl R L) atTop (𝓝 0) := by
  obtain ⟨E,hE⟩ := energy_bound hr hφ L z i
  refine squeeze_zero_norm (a := fun n =>
    √E * √(∫ x in tube R z (δ n), g x ^ 2 ∂cyl R L)) ?_ ?_
  · intro n
    have hd : MemLp (diff i (cut R z (δ n) φ)) 2 (cyl R L) := by
      rw [← body_volume]
      exact ((cut_test hφ R z (δ n)).partial i).lp _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tube R z (δ n))
      (fun x hx => mul_eq_zero_of_left (diff_zero (hp n) hx i) _)]
    refine (cauchy (hd.restrict _) (hg.restrict _)).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hE _ (hp n) (h1 n) (hr2 n)))
      (Real.sqrt_nonneg _)
  · simpa using (tube_limit hδ z hg).sqrt.const_mul (√E)

private theorem face_limit (hφ : Test φ) (z t : ℝ)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hp : ∀ n, 0 < δ n)
    (g : Plane → ℝ) (hg : MemLp g 2 (area R)) :
    Tendsto (fun n => ∫ y, cut R z (δ n) φ (embed (t,y)) * g y ∂area R) atTop (𝓝 0) := by
  let : IsFiniteMeasure (area R) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C,hC⟩ := hφ.compact.exists_bound_of_continuous hφ.smooth.continuous
  have hface : Measurable (fun y : Plane => embed (t,y)) :=
    embed_measurable.comp (measurable_const.prodMk measurable_id)
  rw [← integral_zero (μ := area R) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun y => C * ‖g y‖) ?_
    ((hg.integrable (by norm_num)).norm.const_mul C) ?_ ?_
  · intro n
    exact (((cut_test hφ R z (δ n)).smooth.continuous.measurable.comp hface).aestronglyMeasurable
      ).mul hg.aestronglyMeasurable
  · intro n
    filter_upwards with y
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [cut, Pi.mul_apply, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (bump_le _)).trans (hC _)
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) (s := disk R)
      measurableSet_ball] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [hδ.eventually (gt_mem_nhds (offset_pos hy z t))] with n hn
    exact (mul_eq_zero_of_left (cut_zero (φ := φ) (hp n) (le_of_lt hn)) (g y)).symm

end RimCutoff

open RimCutoff

/-- Smooth tests localized at either circular rim of a positive cylinder.
The width is capped by the cylinder length to separate the two rims at
every index, and by the squared radius for the annulus estimate. -/
theorem rimTest {R L : ℝ} (hr : 0 < R) (hl : 0 < L) : RimTest R L := by
  intro z hz φ hφ
  let δ (n : ℕ) := min (min L (R ^ 2)) (1 / ((n : ℝ) + 1))
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hL (n : ℕ) : δ n ≤ L := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 (n : ℕ) : δ n ≤ R ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h1 (n : ℕ) : δ n ≤ 1 :=
    (min_le_right _ _).trans (div_le_self zero_le_one (by simp))
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hp n).le) (fun _ => min_le_right _ _)
  exact ⟨fun n => cut R z (δ n) φ, fun n => cut_test hφ R z (δ n),
    fun n _ ht p => cut_wall hr (hp n) (hL n) hz ht p,
    bulk_limit hr hφ z hδ hp h1 hr2, fun t _ => face_limit hφ z t hδ hp⟩

end Cylinder

end Nematic
