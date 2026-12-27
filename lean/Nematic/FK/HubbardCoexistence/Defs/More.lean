-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for this work by extracting declarations and adapting imports and module names.
module

public import Nematic.FK.HubbardCoexistence.Defs.All

/-! # Definitions that the compared statements do not use -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence

section Domains

open MeasureTheory

/-- The Faber--Krahn inequality: among bounded open sets of given volume the ball has the smallest
first Dirichlet eigenvalue. This is a classical theorem (G. Faber 1923, E. Krahn 1925 and 1926). It is proved in
`Phys/FaberKrahn.lean` and is not a hypothesis of any theorem in `Paper/`. -/
def FaberKrahn (d : ℕ) : Prop :=
  ∀ (Ω : Set (Space d)) (r : ℝ), IsOpen Ω → Bornology.IsBounded Ω → 0 < r →
    volume (Metric.ball (0 : Space d) r) = volume Ω →
    dirichletEig 1 (Metric.ball (0 : Space d) r) ≤ dirichletEig 1 Ω

end Domains

end HubbardCoexistence
