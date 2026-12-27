-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Lifespan
public import Nematic.Molecular

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Molecular
open Decay

/-- Finite smooth lifespan with the director equation in variational form.
No continuation across the endpoints is assumed. -/
structure Interval (F : Flow) (B : Body) (p : Parameters) (a b : ℝ) : Prop where
  continuous : ContinuousOn (energy F B p) (Icc a b)
  director : ∀ t ∈ Ioo a b, C2 B (F t).d.n
  velocity : ∀ t ∈ Ioo a b, C2 B (F t).u
  equations : ∀ t ∈ Ioo a b, Equations F B p t
  balance : ∀ t ∈ Ioo a b, EnergyBalance F B p t

/-- Theorem 4(c) on any closed subinterval of existence. The projected
molecular field is derived at the interior times from the first variation. -/
theorem interval_stability {F : Flow} {B : Body} {p : Parameters} {a b : ℝ}
    (hp : p.Positive) (hb : Bornology.IsBounded B.region) (ho : IsOpen B.region)
    (hσ : ∀ᵐ x ∂B.σ, x ∉ B.region) (green : Green B) (pc : DirichletPoincare B p.lam)
    (h : Interval F B p a b) :
    (|p.ζ| ≤ p.critical →
      (∀ t ∈ Ioo a b, deriv (energy F B p) t ≤ 0) ∧ AntitoneOn (energy F B p) (Icc a b)) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → |p.ζ| ≤ (1-ε) * p.critical →
      0 < p.rate ε ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
        energy F B p v ≤ energy F B p u * Real.exp (-p.rate ε * (v-u))) :=
  Decay.stability hp hb green pc
    ⟨h.continuous, h.director, h.velocity,
      fun t ht => (h.equations t ht).toSlice hb ho hσ green (h.director t ht),
      fun t ht => (h.equations t ht).corotation, h.balance⟩

end Molecular

end Nematic
