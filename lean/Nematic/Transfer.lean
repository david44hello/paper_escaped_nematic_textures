-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.ActiveFlow
public import Nematic.PassiveStress

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped Matrix
namespace Active

open Stationary
variable {D : Body} {c : Leslie} {ζ : ℝ} {s : ℝ × Space → Strain}
  {v : ℝ → Velocity} {d : ℝ → Director} {ρ S T k q : ℝ}

theorem transfer {e : Frame} {G : Mat} {r : Strain} (hc : c.Admissible)
    (h : e.O.transpose * symPart G * e.O = r.matrix) (τ : Mat) (ζ : ℝ) :
    momentumPower c ζ r e G τ + directorPower c r e G τ =
      -r.phi c + work (stress ζ e.axis) G := by
  have he := PassiveStress.energy_cancellation hc h
  simp only [momentumPower, directorPower, work]
  linarith only [he]

variable {τ : ℝ × Space → Mat}

theorem Tested.mechanical (h : Tested D c ζ s v d ρ S T k q τ)
    (hc : c.Admissible) (hK : Kinematics D c s v (axes d)) :
    Mechanical D c s v (total D v d ρ S T k q) (fun p => stress ζ ((d p.1).n p.2)) := by
  intro t ht
  let : IsFiniteMeasure D.μ := isFiniteMeasure_restrict.mpr hK.bounded.measure_lt_top.ne
  obtain ⟨hk, h₁⟩ := h.momentum t ht
  obtain ⟨he, h₂⟩ := h.transport t ht
  rw [total, total, add_sub_add_comm, h₁, h₂, ← integral_add hk he, window]
  refine Eq.trans (integral_prod _ (hk.add he)) ?_
  apply integral_congr_ae
  have ht' : Ioc 0 t ⊆ Ioi (0:ℝ) := fun _ hx => hx.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset ht' hK.strain] with u hu
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  exact transfer hc hx (τ (u,x)) ζ

/-- Stationary ceilings from the two stress work identities, with all
six Leslie coefficients and arbitrary sign of the activity. -/
theorem ceilings (hc : c.Admissible) (h : Kinematics D c s v (axes d))
    (hf : EnergyData D v d) (hw : Tested D c ζ s v d ρ S T k q τ)
    (hs : Tendsto (imbalance D.μ (total D v d ρ S T k q)) atTop (𝓝 0)) :
    (∀ a > dissipationBound c ζ, ∀ᶠ t in atTop, mean D.μ (fun x => (s x).phi c) t < a) ∧
    (∀ b > enstrophyBound c ζ, ∀ᶠ t in atTop, mean D.μ (enstrophy v) t < b) ∧
    (∀ a, Tendsto (mean D.μ (fun x => (s x).phi c)) atTop (𝓝 a) → a ≤ dissipationBound c ζ) ∧
    (∀ b, Tendsto (mean D.μ (enstrophy v)) atTop (𝓝 b) → b ≤ enstrophyBound c ζ) :=
  (stationary D c ζ s v d ρ S T k q hc h hf (hw.mechanical hc h) hs).2

end Active

end Nematic
