-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.GlobalWeak

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped Matrix
namespace Global

/-- Composition of the shifted whole-space field with a C¹ target function. -/
def CompactComposition : Prop :=
  ∀ (d : Director) (v : Coord) (K : Set Space), Global.Sobolev d v → IsCompact K →
    (∀ᵐ x, x ∉ K → d.n x = v) →
    ∀ (F : Coord → ℝ) (A : Coord → Coord), F 0 = 0 → Continuous A →
      (∀ y, HasFDerivAt F (Pullback.cov (A y)) y) →
      (MemLp (fun x => F (d.n x) - F v) 2) ∧
      ∀ j, MemLp (fun x => ((d.G x)ᵀ *ᵥ A (d.n x)) j) 2 ∧
        Global.WeakPartial (fun x => F (d.n x) - F v) (fun x => ((d.G x)ᵀ *ᵥ A (d.n x)) j) j

end Global

end Nematic
