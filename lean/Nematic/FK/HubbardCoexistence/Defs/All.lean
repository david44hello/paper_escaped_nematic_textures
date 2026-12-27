-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for this work by extracting declarations and adapting imports and module names.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The definitions, with the same text as in `RegistryChallenge.lean` -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence

/-! ## The model -/

/-! ## Fermionic Fock space and the Hubbard and projected `t-J` Hamiltonians (Section 1.1) -/

/-! ## Exchange density, Dirichlet eigenvalues and the one-hole constant (Sections 1.1 and 1.4) -/

section ContinuumPart

open scoped BigOperators ContDiff
open _root_.MeasureTheory

/-! ### The undoped exchange density -/

/-! ### Dirichlet eigenvalues -/

/-- Euclidean space of dimension `d`. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- Smooth functions with compact support inside `Ω`. -/
def IsTest (Ω : Set (Space d)) (u : Space d → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω

/-- Dirichlet energy `∫ |∇u|^2`. -/
def dirichletEnergy (u : Space d → ℝ) : ℝ := ∫ x, ‖fderiv ℝ u x‖ ^ 2

/-- `∫ u^2`. -/
def l2Mass (u : Space d → ℝ) : ℝ := ∫ x, u x ^ 2

/-- The min-max value of `-Δ` over `k`-dimensional spaces of test functions on `Ω`. For `k ≥ 1`, `d ≥ 1` and a
bounded nonempty open set `Ω`, such as a ball of positive radius, it is the `k`-th Dirichlet eigenvalue of `-Δ`
on `Ω`, counted with multiplicity. -/
def dirichletEig (k : ℕ) (Ω : Set (Space d)) : ℝ :=
  sInf {μ : ℝ | ∃ W : Submodule ℝ (Space d → ℝ), Module.finrank ℝ W = k ∧
    (∀ u ∈ W, IsTest Ω u) ∧ ∀ u ∈ W, dirichletEnergy u ≤ μ * l2Mass u}

end ContinuumPart

/-! ## Ground vectors, the pinned models and rescaled densities (Section 1.4) -/

/-! ## Local spin states on `ℤ^d` and translation-averaged limits (Section 1.2) -/

end HubbardCoexistence
