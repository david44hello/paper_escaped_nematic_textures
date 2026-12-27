-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Stationary

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Stationary

/-- Price charged to the entire strain, leaving a positive surplus for D₃₃. -/
def price (c : Leslie) := min c.perp (c.ext/2)

variable {c : Leslie}

theorem price_pos (hc : c.Admissible) : 0 < price c :=
  lt_min hc.perp_pos (half_pos hc.ext_pos)

theorem price_lt (hc : c.Admissible) : price c < c.ext :=
  (min_le_right _ _).trans_lt (half_lt_self hc.ext_pos)

theorem price_formula (hc : c.Admissible) (ζ : ℝ) :
    enstrophyBound c ζ = ζ^2/(12*price c*(c.ext-price c)) := by
  unfold enstrophyBound price
  split
  next h => rw [min_eq_left (by linarith : c.perp ≤ c.ext/2)]
  next h =>
    rw [min_eq_right (by linarith : c.ext/2 ≤ c.perp)]
    congr 1
    ring

/-- A pointwise estimate with the full energy imbalance retained. -/
theorem pointwise_imbalance (hc : c.Admissible) (ζ : ℝ) (s : Strain) :
    s.phi c + 2*power c ζ s ≤ dissipationBound c ζ ∧
    2*s.Dsq + (price c)⁻¹ * power c ζ s ≤ enstrophyBound c ζ := by
  have hp := price_pos hc
  have hd := sub_pos.mpr (price_lt hc)
  have he := hc.ext_pos
  have hf := transverse_floor hc s
  have hR := s.residual_nonneg
  have hq := mul_le_mul_of_nonneg_right (min_le_left c.perp (c.ext/2)) hR
  change price c * _ ≤ _ at hq
  unfold power
  constructor
  · unfold dissipationBound
    have hw : ζ*s.D33*2 - 3*c.ext*s.D33^2 ≤ ζ^2/(3*c.ext) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (3*c.ext*s.D33-ζ)]
    linarith only [hw, hf, mul_nonneg hc.perp_pos.le hR]
  · rw [price_formula hc, s.split_sq]
    have hw : ζ*s.D33-3*(c.ext-price c)*s.D33^2 ≤ ζ^2/(12*(c.ext-price c)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (6*(c.ext-price c)*s.D33-ζ)]
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_add, mul_inv_cancel_left₀ hp.ne',
      show price c * (ζ^2 / (12*price c*(c.ext-price c))) =
        ζ^2/(12*(c.ext-price c)) by field_simp]
    linarith only [hw, hq, hf]

theorem window_bounds {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hc : c.Admissible) (ζ : ℝ) {s : X → Strain}
    (hf : Integrable (fun x => (s x).phi c) μ) (hz : Integrable (fun x => (s x).Dsq) μ)
    (ha : Integrable (fun x => (s x).D33) μ) :
    (∫ x, (s x).phi c ∂μ) + 2*(∫ x, power c ζ (s x) ∂μ) ≤ μ.real univ * dissipationBound c ζ ∧
    2*(∫ x, (s x).Dsq ∂μ) + (price c)⁻¹*(∫ x, power c ζ (s x) ∂μ) ≤
      μ.real univ * enstrophyBound c ζ := by
  have hp : Integrable (fun x => power c ζ (s x)) μ := hf.neg.add (ha.const_mul _)
  constructor
  · have h := integral_mono (hf.add (hp.const_mul 2)) (integrable_const (dissipationBound c ζ))
      (fun x => (pointwise_imbalance hc ζ (s x)).1)
    simp only [Pi.add_apply, integral_add hf (hp.const_mul 2), integral_const_mul, integral_const,
      smul_eq_mul] at h
    exact h
  · have h := integral_mono ((hz.const_mul 2).add (hp.const_mul (price c)⁻¹))
      (integrable_const (enstrophyBound c ζ)) (fun x => (pointwise_imbalance hc ζ (s x)).2)
    simp only [Pi.add_apply, integral_add (hz.const_mul 2) (hp.const_mul (price c)⁻¹),
      integral_const_mul, integral_const, smul_eq_mul] at h
    exact h

theorem window_mass {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (T : ℝ) (ht : 0 < T) :
    (window μ T).real univ = T * μ.real univ := by
  rw [window, ← univ_prod_univ, measureReal_prod_prod]
  simp [Measure.real, Real.volume_Ioc, ht.le]

end Stationary

end Nematic
