-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Dipole

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

theorem weight_continuous (m b : ℝ) : Continuous (weightW m b) := by
  unfold weightW
  fun_prop

theorem cap_deriv (m b u : ℝ) : HasDerivAt (cap m b) (-weightW m b u) u := by
  have hc := weight_continuous m b
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable u 1)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem cap_continuous (m b : ℝ) : Continuous (cap m b) :=
  continuous_iff_continuousAt.mpr fun u => (cap_deriv m b u).continuousAt

theorem cap_nonnegative (m b u : ℝ) (hu : u ≤ 1) : 0 ≤ cap m b u :=
  intervalIntegral.integral_nonneg hu (fun _ _ => Real.sqrt_nonneg _)

private lemma weightW_neg (m b u : ℝ) : weightW m b (-u) = weightW m b u := by
  unfold weightW
  rw [neg_sq]

theorem keff_half (m b : ℝ) :
    keff m b = (1/2) * ∫ u in (-1:ℝ)..1, weightW m b u := by
  unfold keff
  have hsplit : (∫ u in (-1:ℝ)..0, weightW m b u) + (∫ u in (0:ℝ)..1, weightW m b u) =
      ∫ u in (-1:ℝ)..1, weightW m b u :=
    intervalIntegral.integral_add_adjacent_intervals
      ((weight_continuous m b).intervalIntegrable (-1) 0)
      ((weight_continuous m b).intervalIntegrable 0 1)
  have hneg : (∫ u in (-1:ℝ)..0, weightW m b u) = ∫ u in (0:ℝ)..1, weightW m b u := by
    have h1 : (∫ u in (0:ℝ)..1, weightW m b (-u)) = ∫ u in (-1:ℝ)..0, weightW m b u := by
      rw [intervalIntegral.integral_comp_neg, neg_zero]
    simp_rw [weightW_neg] at h1
    exact h1.symm
  linarith

end Nematic
