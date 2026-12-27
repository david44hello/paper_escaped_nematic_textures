-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Active
public import Nematic.Baseline
public import Nematic.GlobalFrame

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Active
open Stationary

variable {D : Body} {c : Leslie} {ζ : ℝ} {s : ℝ × Space → Strain}
  {E : ℝ → ℝ} {v : ℝ → Velocity} {Q : ℝ × Space → Frame}

theorem Kinematics.evolution (h : Kinematics D c s v Q)
    (he : Mechanical D c s v E (fun p => stress ζ (Q p).axis)) :
    Evolution D c ζ s v Q E := by
  refine ⟨h.measurable,h.bounded,h.positive,h.velocity,h.strain,
    h.diss,h.square,h.axial,h.curl,fun T ht => ?_⟩
  rw [he T ht]
  apply integral_congr_ae
  have ht' : Ioc 0 T ⊆ Ioi (0:ℝ) := fun _ hx => hx.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset ht' h.strain] with t hd
  apply integral_congr_ae
  filter_upwards [hd] with x hx
  rw [in_frame, hx]
  rfl

theorem EnergyData.finite {d : ℝ → Director} (h : EnergyData D v d) (S T k q : ℝ)
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun x => ∑ i, ((v t).u i).val x ^ 2) D.μ ∧
    Integrable (fun x => ((d t).jet x).energy S T k q) D.μ := by
  refine ⟨integrable_finsetSum _ fun i _ => (h.velocity t ht i).integrable_sq, ?_⟩
  simpa only [Global.reframe_energy] using
    (Global.reframe_finite (h.director t ht)).energy S T k q

/-- Theorem 4(b) with the active stress and total kinetic plus elastic
energy of the fields. The energy equality with extra stress is an input.
Both the work term and the enstrophy relation are derived. -/
theorem stationary (D : Body) (c : Leslie) (ζ : ℝ) (s : ℝ × Space → Strain)
    (v : ℝ → Velocity) (d : ℝ → Director) (ρ S T k q : ℝ)
    (hc : c.Admissible) (h : Kinematics D c s v (axes d)) (hf : EnergyData D v d)
    (he : Mechanical D c s v (total D v d ρ S T k q) (fun p => stress ζ ((d p.1).n p.2)))
    (hs : Tendsto (imbalance D.μ (total D v d ρ S T k q)) atTop (𝓝 0)) :
    (∀ t : ℝ, 0 ≤ t → Integrable (fun x => ∑ i, ((v t).u i).val x ^ 2) D.μ ∧
      Integrable (fun x => ((d t).jet x).energy S T k q) D.μ) ∧
    (∀ a > dissipationBound c ζ, ∀ᶠ t in atTop, mean D.μ (fun x => (s x).phi c) t < a) ∧
    (∀ b > enstrophyBound c ζ, ∀ᶠ t in atTop, mean D.μ (enstrophy v) t < b) ∧
    (∀ a, Tendsto (mean D.μ (fun x => (s x).phi c)) atTop (𝓝 a) → a ≤ dissipationBound c ζ) ∧
    (∀ b, Tendsto (mean D.μ (enstrophy v)) atTop (𝓝 b) → b ≤ enstrophyBound c ζ) :=
  ⟨hf.finite S T k q, time_ceilings hc (h.evolution (ζ := ζ) he) hs⟩

end Active

end Nematic
