-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Infimum

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped ContDiff
namespace LocalFlux

/-- Laboratory divergence, with the usual Cartesian basis. -/
def divergence (F : Space → Space) (x : Space) :=
  ∑ i : Fin 3, fderiv ℝ (fun y => F y i) x (Global.axisVector i)

/-- Open cylinder of radius and half-height a at height z. -/
def cell (z a : ℝ) : Set Space :=
  {x | Tubes.radius x < a ∧ z-a < x 2 ∧ x 2 < z+a}

/-- Test against a flux. -/
def pairing (J : Space → Space) (φ : Space → ℝ) :=
  ∫ x, fderiv ℝ φ x (J x)

/-- Localization of a distribution carried by a finite set. -/
def Isolated : Prop :=
  ∀ (J : Space → Space) (c : Charges), Integrable J → Function.Injective c.a →
    (∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ i, c.a i ∉ tsupport φ) → pairing J φ = 0) →
    (∀ i, ∀ χ : Space → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      (∀ᶠ x in 𝓝 (c.a i), χ x = 1) → (∀ j, j ≠ i → c.a j ∉ tsupport χ) →
      pairing J χ = -(4*π) * (c.d i : ℝ)) →
    ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      pairing J φ = -(4*π) * c.eval φ

/-- Divergence theorem in one coordinate chart, with arbitrary smooth
extension of the field through the interior of the cylinder. -/
def BoundaryFormula : Prop :=
  ∀ (m : Space → Coord) (F : Space → Space) (z a : ℝ), 0 < a → ContDiff ℝ ∞ F →
    (∀ x ∈ frontier (cell z a), ContDiffAt ℝ ∞ m x ∧ F x = Colloid.bcl m x) →
    (∫ x in cell z a, divergence F x) = 4*π*Tubes.closedFlux m z a

/-- Smooth calculus and rotation of the BCL current. -/
def Calculus : Prop :=
  (∀ (u : Space → Coord) (x : Space), ContDiffAt ℝ ∞ u x →
    (∀ y, Tubes.UnitVec (u y)) →
    ContDiffAt ℝ ∞ (Colloid.bcl u) x ∧ divergence (Colloid.bcl u) x = 0) ∧
  (∀ (u : Space → Coord) (Q : Frame) (o x : Space),
    ContDiffAt ℝ ∞ u (Pair.chart Q o x) →
    ContDiffAt ℝ ∞ (Pair.inChart Q o u) x ∧
    RigidMove.rotation Q (Colloid.bcl (Pair.inChart Q o u) x) =
      Colloid.bcl u (Pair.chart Q o x)) ∧
  (∀ (u : Space → Coord) (A : Set Space), A.Finite →
    (∀ y, Tubes.UnitVec (u y)) → ContDiffOn ℝ ∞ u Aᶜ →
    Integrable (fun x => frob (Colloid.derivativeMatrix u x)) → Integrable (Colloid.bcl u))

end LocalFlux

end Nematic
