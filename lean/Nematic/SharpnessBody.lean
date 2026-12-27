-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SharpnessTrials
public import Nematic.Mixed

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff NNReal ENNReal

namespace Nematic.Sharpness

variable {D B : Body}

/-- The flux of the first coordinate forces a nonzero boundary measure. -/
theorem Genuine.area_ne_zero (hD : Genuine D) : NeZero D.σ := by
  have hp := hD.isOpen.measure_pos volume hD.connected.nonempty
  have hf : volume D.region ≠ ⊤ := hD.bounded.measure_lt_top.ne
  have hvol := ENNReal.toReal_pos hp.ne' hf
  let p : Space →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he := hD.outward p p.contDiff 0
  have h1 : ∀ x, fderiv ℝ p x (EuclideanSpace.single 0 1) = 1 := by
    intro x
    rw [p.hasFDerivAt.fderiv]
    change (EuclideanSpace.single 0 (1 : ℝ) : Space) 0 = 1
    simp
  constructor
  intro hz
  simp only [h1, setIntegral_const, smul_eq_mul, mul_one, hz, integral_zero_measure] at he
  exact hvol.ne' he

/-- In particular, rescaling surface measure by one half cannot produce
another genuine body with the same region, regardless of the new normal. -/
theorem Genuine.surface_scale (hD : Genuine D) (hB : Genuine B)
    (hregion : B.region = D.region) {c : ℝ≥0∞} (hs : B.σ = c • D.σ) : c = 1 := by
  have he : c • D.σ = D.σ := by rw [← hs, hB.area, hregion, ← hD.area]
  have := hD.area_ne_zero
  have := hD.finite
  have hh := congrArg (fun μ : Measure Space => μ univ) he
  rw [smul_apply, smul_eq_mul] at hh
  exact (ENNReal.mul_left_inj (NeZero.ne (D.σ univ))
    (measure_ne_top D.σ univ)).mp
    (hh.trans (one_mul _).symm)

theorem area_ae_frontier (Ω : Set Space) : ∀ᵐ x ∂surfaceArea Ω, x ∈ frontier Ω := by
  exact Measure.ae_smul_measure (ae_restrict_mem isClosed_frontier.measurableSet) _

theorem Genuine.sobolev (hD : Genuine D) (f : Scalar) :
    f.H1 D ↔ SobolevTrace D.region D.ν f := by
  unfold Scalar.H1
  rw [hD.area]
  constructor
  · rintro ⟨hv, ht, hg, hi⟩
    refine ⟨hv, hg, ht, ?_, hi⟩
    intro φ hφ hs hsub i
    refine (hi φ hφ hs i).trans (integral_eq_zero_of_ae ?_)
    filter_upwards [area_ae_frontier D.region] with x hx
    have hn : x ∉ D.region := by
      rw [hD.isOpen.frontier_eq] at hx
      exact hx.2
    have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hsub h))
    simp [hz]
  · intro hf
    exact ⟨hf.value, hf.trace, hf.gradient, hf.green⟩

end Nematic.Sharpness
