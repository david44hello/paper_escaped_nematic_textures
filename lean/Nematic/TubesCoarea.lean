-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesMeasure

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def slices : Space ≃ᵐ ℝ × Plane :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

lemma slices_preserve : MeasurePreserving slices volume volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).trans
      ((MeasurePreserving.id (volume : Measure ℝ)).prod
        (PiLp.volume_preserving_toLp (Fin 2)))

lemma slices_radius (x : Space) : ‖(slices x).2‖ = radius x := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Real.norm_eq_abs, sq_abs]
  rfl

lemma polar_slice (F g : ℝ → ℝ) {w : ℝ} (hw : 0 < w)
    (he : ∀ r : ℝ, 0 < r → 2*π*r*w^2 * F (w*r) = g r) (hi : IntegrableOn g (Ioi 0)) :
    Integrable (fun x : Plane => F ‖x‖) ∧
    (∫ x : Plane, F ‖x‖) = ∫ r in Ioi (0:ℝ), g r := by
  let f := fun r => r*F r
  have ha : (fun r => f (w*r)) =ᵐ[volume.restrict (Ioi 0)]
      (fun r => (2*π*w)⁻¹ * g r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [← he r hr]
    unfold f
    field_simp
  have h1 := (integrableOn_Ioi_comp_mul_left_iff f 0 hw).mp
    ((hi.const_mul _).congr ha.symm)
  rw [mul_zero] at h1
  have h2 := integral_comp_mul_left_Ioi f 0 hw
  rw [integral_congr_ae ha, integral_const_mul, mul_zero, smul_eq_mul] at h2
  constructor
  · rw [integrable_fun_norm_addHaar]
    simpa [Plane, smul_eq_mul] using h1
  · rw [integral_fun_norm_addHaar]
    have hb : (volume : Measure Plane).real (Metric.ball 0 1) = π := by
      simp [Plane, Measure.real, ENNReal.toReal_ofReal Real.pi_pos.le]
    rw [hb]
    simp only [Plane, finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, pow_one,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    change 2 * (π * ∫ y in Ioi (0:ℝ), f y) = _
    field_simp at h2
    linarith

lemma polar_formula : PolarFormula := by
  intro a b w F g hab _ hp hm he hi
  let G := fun p : ℝ × Plane => if p.1 ∈ Ioo a b then F p.1 ‖p.2‖ else 0
  have hG : Measurable G := by
    apply Measurable.ite (measurableSet_Ioo.preimage measurable_fst)
    · exact hm.comp (measurable_fst.prodMk measurable_snd.norm)
    · exact measurable_const
  have hs (z : ℝ) (hz : z ∈ Ioo a b) := polar_slice (F z) g (hp z hz) (he z hz) hi
  have h1 (z : ℝ) :
      (∫ y : Plane, ‖G (z,y)‖) = (Ioo a b).indicator (fun _ => ∫ r in Ioi (0:ℝ), ‖g r‖) z := by
    by_cases hz : z ∈ Ioo a b
    · simp only [G,hz, ↓reduceIte, indicator_of_mem hz]
      refine (polar_slice (fun r => ‖F z r‖) (fun r => ‖g r‖) (hp z hz) ?_ hi.norm).2
      intro r hr
      rw [← he z hz r hr, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*π*r*(w z)^2)]
    · simp [G,hz,-mem_Ioo]
  have h2 : Integrable G (volume.prod volume) := by
    rw [integrable_prod_iff hG.aestronglyMeasurable]
    constructor
    · filter_upwards with z
      by_cases hz : z ∈ Ioo a b
      · simpa [G,hz,-mem_Ioo] using (hs z hz).1
      · simp [G,hz,-mem_Ioo]
    · simp_rw [h1]
      exact (integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (measure_Ioo_lt_top.ne))
  have h3 : slab a b F = G ∘ slices := by
    funext x
    simp only [G, Function.comp_apply, slices_radius]
    rfl
  rw [h3]
  refine ⟨(slices_preserve.integrable_comp_emb slices.measurableEmbedding).mpr h2, ?_⟩
  simp only [Function.comp_apply]
  rw [slices_preserve.integral_comp slices.measurableEmbedding]
  change (∫ x, G x ∂volume.prod volume) = _
  rw [integral_prod _ h2]
  have hh (z : ℝ) : (∫ y : Plane, G (z,y)) =
      (Ioo a b).indicator (fun _ => ∫ r in Ioi (0:ℝ), g r) z := by
    by_cases hz : z ∈ Ioo a b
    · simpa [G,hz,-mem_Ioo] using (hs z hz).2
    · simp [G,hz,-mem_Ioo]
  simp_rw [hh]
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr hab)]
end Nematic.Tubes
