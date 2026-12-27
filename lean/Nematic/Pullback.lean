-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.PointDefects
public import Nematic.PullbackPolynomial
public import Nematic.PullbackLimit

@[expose] public section

noncomputable section
/-!
# Null pullbacks for constant-trace directors

We work first with polynomial weights. In the axial case the primitive
vanishes at both poles, so it factors as (u² − 1) q(u). The product rule
for three weighted target coordinates realizes its derivative by pairs
of exact differentials. A single primitive suffices for each transverse
component. In both cases the lab-frame adjugate identifies these pairs
with scalar gradient minors, to which Green’s identity applies. Uniform
approximation preserving the integral then gives all continuous tests.
-/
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

/-- The null-pullback tests for point defects. The only analytic inputs on
the domain are Green's identity for constant traces and the ordinary
Sobolev chain rule with trace. No charge or energy assumption is required. -/
theorem nullPullbacks {D : Body} {d : Director} {nFar : Coord}
    (hd : d.H1 D) (hj : FiniteJet D.μ d.jet) (hwall : ∀ᵐ x ∂D.σ, d.tr x = nFar)
    (hg : Published.ConstantTraceMinors D) (hc : ChainRule D) :
    NullPullbacks D d := by
  constructor
  · intro e he f hf hz
    exact continuous_tests (fun x => axis_mem d e x he) (mass_integrable hj)
      (fun x => axial_bound d e x he) f hf
      (fun p hp => axial_polynomial hd hwall hg hc e he p (hp.trans hz))
  · intro e he f hf
    exact continuous_tests (fun x => axis_mem d e x he) (hj.det.norm.add (mass_integrable hj))
      (fun x => transverse_bound d e x he) f hf
      (fun p _ => transverse_polynomial hd hwall hg hc e he p)

end Pullback
end Nematic
