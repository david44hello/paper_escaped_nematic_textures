-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Geometry

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

variable {D : Body} {d : Director}

theorem Director.grad_nonneg (d : Director) (D : Body) : 0 ≤ d.grad D :=
  integral_nonneg (fun _ => Jet.grad_nonneg _)

theorem Director.elastic_bound (hj : FiniteJet D.μ d.jet) (s t k q : ℝ) :
    kpw s t k q / 2 * d.grad D ≤ d.elastic D s t k q := by
  unfold grad elastic
  rw [← integral_const_mul]
  exact integral_mono (hj.grad.const_mul _) (hj.energy _ _ _ _)
    (fun _ => Jet.coercive _ _ _ _ _)

theorem energy_shift {X : Type*} [MeasurableSpace X] {μ : Measure X} {j : X → Jet}
    (hj : FiniteJet μ j) (s t k q r : ℝ) :
    (∫ x, (j x).energy s t k q ∂μ) =
      (∫ x, (j x).energy s t k r ∂μ) + (r-q)*(∫ x, (j x).det ∂μ) := by
  rw [← integral_const_mul, ← integral_add (hj.energy _ _ _ _) (hj.det.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  unfold Jet.energy
  ring

end Nematic
