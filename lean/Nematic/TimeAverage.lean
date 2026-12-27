-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Window

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Stationary

variable {X : Type*} [MeasurableSpace X]

/-- Observables over an arbitrary finite time interval starting at zero.
The PDE enters through the integrated energy equality, including the
actual change of total energy. -/
structure History (μ : Measure X) (c : Leslie) (ζ : ℝ) (s : ℝ × X → Strain)
    (E : ℝ → ℝ) (Z : ℝ × X → ℝ) : Prop where
  volume : 0 < μ.real univ
  diss : ∀ T > 0, Integrable (fun x => (s x).phi c) (window μ T)
  strain : ∀ T > 0, Integrable (fun x => (s x).Dsq) (window μ T)
  axial : ∀ T > 0, Integrable (fun x => (s x).D33) (window μ T)
  curl : ∀ T > 0, Integrable Z (window μ T)
  balance : ∀ T > 0, E T - E 0 = ∫ x, power c ζ (s x) ∂window μ T
  temam : ∀ T > 0, (∫ x, Z x ∂window μ T) = 2*∫ x, (s x).Dsq ∂window μ T

variable {μ : Measure X} [IsFiniteMeasure μ] {c : Leslie} {ζ : ℝ} {s : ℝ × X → Strain}
  {E : ℝ → ℝ} {Z : ℝ × X → ℝ}

theorem History.finite_time (h : History μ c ζ s E Z) (hc : c.Admissible) (T : ℝ) (ht : 0 < T) :
    mean μ (fun x => (s x).phi c) T ≤ dissipationBound c ζ - 2 * imbalance μ E T ∧
    mean μ Z T ≤ enstrophyBound c ζ - (price c)⁻¹ * imbalance μ E T := by
  letI : IsFiniteMeasure (window μ T) := by unfold window; infer_instance
  obtain ⟨ha,hb⟩ := window_bounds hc ζ (h.diss T ht) (h.strain T ht) (h.axial T ht)
  rw [window_mass μ T ht, ← h.balance T ht] at ha hb
  have hv := mul_pos ht h.volume
  unfold mean imbalance
  rw [h.temam T ht]
  constructor
  · rw [le_sub_iff_add_le, ← mul_div_assoc, ← add_div, div_le_iff₀ hv, mul_comm (dissipationBound c ζ)]
    exact ha
  · rw [le_sub_iff_add_le, ← mul_div_assoc, ← add_div, div_le_iff₀ hv, mul_comm (enstrophyBound c ζ)]
    exact hb

/-- Theorem 4(b) for long-time averages. Only the energy imbalance must
converge. In particular the first and second moments of D₃₃ need not converge. -/
theorem History.stationary (h : History μ c ζ s E Z) (hc : c.Admissible)
    (hs : Tendsto (imbalance μ E) atTop (𝓝 0)) :
    (∀ a > dissipationBound c ζ, ∀ᶠ T in atTop, mean μ (fun x => (s x).phi c) T < a) ∧
    (∀ b > enstrophyBound c ζ, ∀ᶠ T in atTop, mean μ Z T < b) ∧
    (∀ a, Tendsto (mean μ (fun x => (s x).phi c)) atTop (𝓝 a) → a ≤ dissipationBound c ζ) ∧
    (∀ b, Tendsto (mean μ Z) atTop (𝓝 b) → b ≤ enstrophyBound c ζ) := by
  have ha : Tendsto (fun T => dissipationBound c ζ - 2*imbalance μ E T)
      atTop (𝓝 (dissipationBound c ζ)) := by
    simpa using (hs.const_mul 2).const_sub (dissipationBound c ζ)
  have hb : Tendsto (fun T => enstrophyBound c ζ - (price c)⁻¹*imbalance μ E T)
      atTop (𝓝 (enstrophyBound c ζ)) := by
    simpa using (hs.const_mul (price c)⁻¹).const_sub (enstrophyBound c ζ)
  have hw := (eventually_gt_atTop (0:ℝ)).mono fun T ht => h.finite_time hc T ht
  refine ⟨fun a hlt => ?_,fun b hlt => ?_,fun a hlim => ?_,fun b hlim => ?_⟩
  · exact (hw.and (ha.eventually (gt_mem_nhds hlt))).mono (fun _ h => h.1.1.trans_lt h.2)
  · exact (hw.and (hb.eventually (gt_mem_nhds hlt))).mono (fun _ h => h.1.2.trans_lt h.2)
  · exact le_of_tendsto_of_tendsto hlim ha (hw.mono fun _ h => h.1)
  · exact le_of_tendsto_of_tendsto hlim hb (hw.mono fun _ h => h.2)

end Stationary

end Nematic
