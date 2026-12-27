-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.PullbackMinors

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic
namespace Pullback
open Flux

/-- Pair an ordinary coordinate gradient with a tangent vector. -/
def cov (a : Coord) : Coord →L[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ a).toContinuousLinearMap

theorem cov_apply (a y : Coord) : cov a y = a ⬝ᵥ y := rfl

def Gradient (A : Coord → Coord) : Prop :=
  Continuous A ∧ ∃ F : Coord → ℝ, F 0 = 0 ∧ ∀ y, HasFDerivAt F (cov (A y)) y

theorem gradient_const (a : Coord) : Gradient (fun _ => a) :=
  ⟨continuous_const, cov a, map_zero _, fun _ => (cov a).hasFDerivAt⟩

theorem component_le {v : Coord} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1)
    (i : Fin 3) : |v i| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
  fin_cases i <;> simp only [one_pow, Fin.reduceFinMk] <;> linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

end Pullback
end Nematic
