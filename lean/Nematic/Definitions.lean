-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real
namespace Nematic

noncomputable def pStar (Kmin K₃ u : ℝ) : ℝ :=
  Kmin * (1 + Kmin * u / weightW Kmin K₃ u)

noncomputable def rStar (Kmin K₃ u : ℝ) : ℝ :=
  2 * Kmin * K₃ / weightW Kmin K₃ u

noncomputable def derrickEnergy (E₂ E₁ E₀ lam : ℝ) : ℝ :=
  E₂ * lam⁻¹ + E₁ * (lam ^ 2)⁻¹ + E₀ * (lam ^ 3)⁻¹

noncomputable def derrickEnergyDeriv (E₂ E₁ E₀ lam : ℝ) : ℝ :=
  -E₂ * (lam ^ 2)⁻¹ - 2 * E₁ * (lam ^ 3)⁻¹ - 3 * E₀ * (lam ^ 4)⁻¹

noncomputable def derrickEnergySecondDeriv (E₂ E₁ E₀ lam : ℝ) : ℝ :=
  2 * E₂ * (lam ^ 3)⁻¹ + 6 * E₁ * (lam ^ 4)⁻¹ + 12 * E₀ * (lam ^ 5)⁻¹

end Nematic
