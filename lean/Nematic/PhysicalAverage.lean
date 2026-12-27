-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.NoSlip

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Stationary

variable {D : Body} {c : Leslie} {ζ : ℝ} {s : ℝ × Space → Strain}
  {E : ℝ → ℝ} {v : ℝ → Velocity} {Q : ℝ × Space → Frame}

theorem Evolution.history (h : Evolution D c ζ s v Q E) :
    History D.μ c ζ s E (enstrophy v) := by
  letI : IsFiniteMeasure D.μ := isFiniteMeasure_restrict.mpr h.bounded.measure_lt_top.ne
  refine ⟨h.positive,h.diss,h.square,h.axial,h.curl,?_,?_⟩
  · intro T ht
    have hp : Integrable (fun x => power c ζ (s x)) (window D.μ T) :=
      (h.diss T ht).neg.add ((h.axial T ht).const_mul ζ)
    rw [h.balance T ht, window, integral_prod _ hp]
  · intro T ht
    rw [window, integral_prod _ (h.curl T ht), integral_prod _ (h.square T ht),
      ← integral_const_mul]
    apply integral_congr_ae
    have ht' : Ioc 0 T ⊆ Ioi (0:ℝ) := fun _ hx => hx.1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset ht' h.velocity,
      ae_restrict_of_ae_restrict_of_subset ht' h.strain] with t hv hs
    have he : (∫ x, frob (symPart ((v t).grad x)) ∂D.μ) =
        ∫ x, (s (t,x)).Dsq ∂D.μ := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [← strain_in_frame (Q (t,x)), hx, Strain.frob_matrix]
    exact (hv.temam h.measurable h.bounded).2.trans (congrArg (2*·) he)

/-- Theorem 4(b). No convergence or separate upper bound on intermediate
moments of the axial strain is required for a long-time flow. -/
theorem time_ceilings (hc : c.Admissible) (h : Evolution D c ζ s v Q E)
    (hs : Tendsto (imbalance D.μ E) atTop (𝓝 0)) :
    (∀ a > dissipationBound c ζ, ∀ᶠ T in atTop, mean D.μ (fun x => (s x).phi c) T < a) ∧
    (∀ b > enstrophyBound c ζ, ∀ᶠ T in atTop, mean D.μ (enstrophy v) T < b) ∧
    (∀ a, Tendsto (mean D.μ (fun x => (s x).phi c)) atTop (𝓝 a) → a ≤ dissipationBound c ζ) ∧
    (∀ b, Tendsto (mean D.μ (enstrophy v)) atTop (𝓝 b) → b ≤ enstrophyBound c ζ) := by
  letI : IsFiniteMeasure D.μ := isFiniteMeasure_restrict.mpr h.bounded.measure_lt_top.ne
  exact h.history.stationary hc hs

end Stationary

end Nematic
