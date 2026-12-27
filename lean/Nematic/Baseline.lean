-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Materials
public import Nematic.PhysicalAverage

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Stationary

/-- The two-branch enstrophy estimate improves or equals the estimate
using the smallest viscosity alone. -/
theorem ceiling_comparison {c : Leslie} (hc : c.Admissible) (ζ : ℝ) :
    enstrophyBound c ζ ≤ ζ^2 / (3*c.least^2) := by
  have hp := price_pos hc
  have hm : 0 < c.least := lt_min hc.perp_pos hc.ext_pos
  have he : 2*price c ≤ c.ext := by
    linarith [show price c ≤ c.ext/2 from min_le_right _ _]
  have ht : c.least ≤ 2*price c := by
    unfold price
    rcases le_total c.perp (c.ext/2) with h|h
    · rw [min_eq_left h]
      linarith [show c.least ≤ c.perp from min_le_left _ _,hc.perp_pos]
    · rw [min_eq_right h]
      linarith [show c.least ≤ c.ext from min_le_right _ _]
  rw [price_formula hc]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  nlinarith only [mul_self_le_mul_self hm.le ht, mul_le_mul_of_nonneg_left he hp.le]

/-- The reference ceiling for the gain ratios, for an actual time average. -/
theorem baseline_limit {D : Body} {c : Leslie} {ζ : ℝ} {s : ℝ × Space → Strain}
    {E : ℝ → ℝ} {v : ℝ → Velocity} {Q : ℝ × Space → Frame}
    (hc : c.Admissible) (h : Evolution D c ζ s v Q E)
    (hs : Tendsto (imbalance D.μ E) atTop (𝓝 0)) {b : ℝ}
    (ht : Tendsto (mean D.μ (enstrophy v)) atTop (𝓝 b)) :
    b ≤ enstrophyBound c ζ ∧ enstrophyBound c ζ ≤ ζ^2/(3*c.least^2) :=
  ⟨(time_ceilings hc h hs).2.2.2 b ht, ceiling_comparison hc ζ⟩

end Stationary

end Nematic
