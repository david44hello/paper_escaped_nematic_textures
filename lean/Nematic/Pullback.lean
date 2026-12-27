-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.PointDefects
public import Nematic.PullbackPolynomial
public import Nematic.PullbackLimit

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic
namespace Pullback
open Flux

theorem axial_bound (d : Director) (e x : Space) (he : ‖e‖ = 1) :
    ‖d.ax e x‖ ≤ (d.jet x).mass := by
  simpa [Director.ax, Real.norm_eq_abs, he, norm_current] using
    abs_real_inner_le_norm e (current d x)

theorem transverse_bound (d : Director) (e x : Space) (he : ‖e‖ = 1) :
    ‖d.trans e x‖ ≤ ‖(d.jet x).det‖ + (d.jet x).mass := by
  apply (norm_sub_le _ _).trans
  apply add_le_add le_rfl
  rw [norm_mul]
  have hu : ‖d.u e x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    exact axis_mem d e x he
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (axial_bound d e x he)

end Pullback
end Nematic
