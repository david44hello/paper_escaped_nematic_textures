-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SpectralBoundary
public import Nematic.SpectralPotential
public import Nematic.SpectralThreshold

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ENNReal
namespace Nematic
namespace Spectral

/-! A continuous coercive potential need not be integrable on an
arbitrary W¹,² field. Cap its excess at the actual bulk floor before
using the real integral comparison. The original energy then dominates
the capped one in the extended reals. -/

theorem positive_finite {μ : Measure Space} {u : Space → ℝ} (hu : Integrable u μ) :
    (∫⁻ x, ENNReal.ofReal (u x) ∂μ) < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono (g := fun x => ‖u x‖ₑ) fun x => ?_)
    hu.hasFiniteIntegral
  dsimp only
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

theorem extendedIntegral_eq {μ : Measure Space} {u : Space → ℝ} (hu : Integrable u μ) :
    extendedIntegral μ u = (∫ x, u x ∂μ : ℝ) := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hu, EReal.coe_sub,
    EReal.coe_ennreal_toReal (positive_finite hu).ne,
    EReal.coe_ennreal_toReal (positive_finite (u := fun x => -u x) hu.neg).ne]
  rfl

theorem integral_lower {μ : Measure Space} {u v : Space → ℝ}
    (hu : Integrable u μ) (hle : ∀ x, u x ≤ v x) :
    (∫⁻ x, ENNReal.ofReal (-v x) ∂μ) < ∞ ∧ (∫ x, u x ∂μ : ℝ) ≤ extendedIntegral μ v := by
  have hn : (∫⁻ x, ENNReal.ofReal (-v x) ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (-u x) ∂μ :=
    lintegral_mono fun x => ENNReal.ofReal_le_ofReal (neg_le_neg (hle x))
  refine ⟨hn.trans_lt (positive_finite hu.neg), ?_⟩
  rw [← extendedIntegral_eq hu]
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle x)))
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hn)

variable {D : Body} [IsFiniteMeasure D.μ] {J : Space → CoreJet}
  {U : Set Entries} {F : Entries → Entries} {fB : Mat → ℝ}
  {feq L₁ L₂ L₃ S η β : ℝ}

omit [IsFiniteMeasure D.μ] in
theorem Field.bulk (h : Field D J) (b : Potential fB feq S) :
    Measurable (fun x => fB (J x).Q - feq) := by
  simpa only [Function.comp_def, Core.matrix_coordinates] using
    b.continuous.measurable.comp h.coordinates

theorem capped_data (hk : Kato U F) (h : Field D J) (b : Potential fB feq S)
    (hl : ∀ᵐ x ∂D.μ, 0 < (J x).gap → Lift F (J x)) (hβ : 0 < β) :
    Core.Data D.μ J (fun A => min (fB A - feq) β) 0 := by
  have hm (x : Space) : 0 ≤ min (fB (J x).Q - feq) β := by
    apply le_min _ hβ.le
    simpa only [Core.matrix_coordinates] using b.nonnegative (Core.coordinates (J x).Q)
  refine ⟨h.gradient, h.gap b.bulkLaw, h.projection hk hl (h.gap b.bulkLaw),
    hl.mono (fun _ hx hg => differential (hx hg).realized), ?_, ?_⟩
  · simp only [sub_zero]
    exact (integrable_const β).mono_nonneg ((h.bulk b).min measurable_const).aestronglyMeasurable
      (ae_of_all _ hm) (ae_of_all _ fun _ => min_le_right _ _)
  · exact ae_of_all _ fun x => by simpa only [sub_zero] using hm x

theorem extended_comparison (ho : IsOpen D.region) (hk : Kato U F) (chain : LipschitzChain D)
    (b : Potential fB feq S) (h : Field D J)
    (hl : ∀ᵐ x ∂D.μ, 0 < (J x).gap → Lift F (J x))
    (h₁ : 0 < L₁) (hc : Conditions D J L₂ L₃) (hη : η ∈ Ioo (0 : ℝ) 1) :
    Estimates D J fB feq L₁ L₂ L₃ S η (Core.bulkFloor fB feq orderedGap η S) := by
  let β := Core.bulkFloor fB feq orderedGap η S
  have hb : 0 < β := Core.floor_positive b.bulkLaw hη
  have hd := capped_data hk h b hl hb
  have hf := Core.defect_cores hd h₁ (regime h hd hc) hη b.positive hb
    (ae_of_all _ fun x hg => by
      rw [sub_zero]
      exact le_min (Core.floor_le b.bulkLaw _ hg) le_rfl)
  have he := integral_lower (v := fun x => (J x).density L₁ L₂ L₃ fB feq)
    hf.integrable_energy (fun x => by
      simp only [CoreJet.density, CoreJet.primary, sub_zero]
      exact add_le_add_left (add_le_add_right (min_le_left _ _) _) _)
  refine ⟨hb, threshold_projection ho hk chain b.bulkLaw h hl, hf.pointwise,
    hf.integrable_projection, hf.secondary_nonneg, ?_, he.1, ?_⟩
  · exact (((hd.integrable_gradQ.const_mul (L₁ / 2)).aestronglyMeasurable).add
      (h.bulk b).aestronglyMeasurable).add
        (hd.integrable_secondary L₂ L₃).aestronglyMeasurable
  · exact (EReal.coe_le_coe hf.global_bound).trans he.2

end Spectral
end Nematic
