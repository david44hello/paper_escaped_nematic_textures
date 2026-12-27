-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.CompactSystemMixed

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic.CompactSystem

open Flux Nematic.Pullback Polynomial

/-! The polynomial decompositions only use vanishing for pairs of exact
forms. Uniform approximation then gives both continuous tests. -/

variable {D : Body} {d : Director}

private theorem transverse_polynomial (hpairs : ExactPairs D d)
    (e : Space) (he : ‖e‖ = 1) (p : ℝ[X]) :
    Vanishes D (fun x => p.eval (d.u e x) * d.trans e x) := by
  have hv (i : Fin 3) : Vanishes D (fun x =>
      p.eval (d.u e x) * (d.n x i - d.u e x * e i) * current d x i) := by
    apply (hpairs (gradient_latitude e.ofLp p)
      (gradient_const (basis i ⨯₃ e.ofLp)) i).congr
    intro x
    rw [transverse_form _ _ (axis_dot_self he), dot_axis]
  apply (Vanishes.sum _ hv).congr
  intro x
  unfold Director.trans
  rw [← dot_det, ← dot_ax, dotProduct_comm (current d x).ofLp]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem axial_coordinate (hpairs : ExactPairs D d)
    (e : Space) (he : ‖e‖ = 1) (p : ℝ[X]) (hp : (∫ u in (-1:ℝ)..1, p.eval u) = 0)
    (j : Fin 3) : Vanishes D (fun x => p.eval (d.u e x) * current d x j) := by
  obtain ⟨q, hq⟩ := factor_primitive p hp
  have hv := fun i => hpairs (gradient_product e.ofLp (basis i) q)
    (gradient_const (e.ofLp ⨯₃ basis i)) j
  apply (Vanishes.sum _ hv).congr
  intro x
  rw [← Finset.sum_mul, axial_form _ _ (axis_dot_self he) (unit_dot d x), dot_axis, hq]

private theorem axial_polynomial (hpairs : ExactPairs D d)
    (e : Space) (he : ‖e‖ = 1) (p : ℝ[X]) (hp : (∫ u in (-1:ℝ)..1, p.eval u) = 0) :
    Vanishes D (fun x => p.eval (d.u e x) * d.ax e x) := by
  have hv := fun i => (axial_coordinate hpairs e he p hp i).mul (e i)
  apply (Vanishes.sum _ hv).congr
  intro x
  rw [← dot_ax, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Null pullbacks from mixed minors and square-integrable jets. -/
theorem nullPullbacks (hpairs : ExactPairs D d) (hj : FiniteJet D.μ d.jet) :
    NullPullbacks D d := by
  constructor
  · intro e he f hf hz
    exact continuous_tests (fun x => axis_mem d e x he) (mass_integrable hj)
      (fun x => axial_bound d e x he) f hf
      (fun p hp => axial_polynomial hpairs e he p (hp.trans hz))
  · intro e he f hf
    exact continuous_tests (fun x => axis_mem d e x he) (hj.det.norm.add (mass_integrable hj))
      (fun x => transverse_bound d e x he) f hf
      (fun p _ => transverse_polynomial hpairs e he p)

end Nematic.CompactSystem
