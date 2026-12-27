-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Decay

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Decay

/-- Data on a closed time interval. Only continuity of energy is used at
the endpoints. Derivative equations are imposed on the open interval. -/
structure Lifespan (F : Flow) (B : Body) (p : Parameters) (a b : ℝ) : Prop where
  continuous : ContinuousOn (energy F B p) (Icc a b)
  director : ∀ t ∈ Ioo a b, C2 B (F t).d.n
  velocity : ∀ t ∈ Ioo a b, C2 B (F t).u
  equations : ∀ t ∈ Ioo a b, (F t).Equations B p
  corotation : ∀ t ∈ Ioo a b, Corotation F B t
  balance : ∀ t ∈ Ioo a b, EnergyBalance F B p t

/-- Finite-lifespan form of Theorem 4(c). -/
theorem stability {F : Flow} {B : Body} {p : Parameters} {a b : ℝ}
    (hp : p.Positive) (hb : Bornology.IsBounded B.region)
    (green : Green B) (pc : DirichletPoincare B p.lam) (h : Lifespan F B p a b) :
    (|p.ζ| ≤ p.critical →
      (∀ t ∈ Ioo a b, deriv (energy F B p) t ≤ 0) ∧ AntitoneOn (energy F B p) (Icc a b)) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → |p.ζ| ≤ (1-ε) * p.critical →
      0 < p.rate ε ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
        energy F B p v ≤ energy F B p u * Real.exp (-p.rate ε * (v-u))) := by
  have hs (t : ℝ) (ht : t ∈ Ioo a b) : AtTime F B p t := by
    have hn := h.director t ht
    have hu := h.velocity t ht
    exact ⟨h.equations t ht, h.corotation t ht,
      ⟨hb, hn, fun x hx i => hu.component i x hx⟩,
      green.integration_by_parts hb hn hu (h.equations t ht),
      ⟨pc.vector hb hn _,pc.vector hb hu _⟩, h.balance t ht⟩
  constructor
  · intro hz
    refine ⟨fun t ht => derivative_nonpos hp (hs t ht) hz, ?_⟩
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) h.continuous
    · rw [interior_Icc]
      exact fun t ht => (hs t ht).balance.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun t ht => derivative_nonpos hp (hs t ht) hz
  · intro ε he he' hz
    refine ⟨hp.rate he, ?_⟩
    intro u hu v hv huv
    exact exponential_on huv hp (h.continuous.mono (Icc_subset_Icc hu.1 hv.2))
      (fun t ht => hs t ⟨hu.1.trans_lt ht.1,ht.2.trans_le hv.2⟩) he.le he' hz

end Decay

end Nematic
