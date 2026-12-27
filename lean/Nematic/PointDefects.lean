-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Rotate

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped InnerProductSpace
open Flux

/-- Tests for exact two-forms on the target sphere and their pullbacks.
In the coordinates of a unit axis, longitudinal weights have zero mean
when their one-dimensional integral vanishes. For transverse coordinates
the azimuthal integral is zero. Both test classes are independent of the
elastic coefficients. -/
structure NullPullbacks (D : Body) (d : Director) : Prop where
  axial : ∀ (e : Space), ‖e‖ = 1 → ∀ f : ℝ → ℝ, ContinuousOn f (Icc (-1) 1) →
    (∫ u in (-1:ℝ)..1, f u) = 0 →
    Integrable (fun x => f (d.u e x)*d.ax e x) D.μ ∧
      (∫ x, f (d.u e x)*d.ax e x ∂D.μ) = 0
  transverse : ∀ (e : Space), ‖e‖ = 1 → ∀ f : ℝ → ℝ, ContinuousOn f (Icc (-1) 1) →
    Integrable (fun x => f (d.u e x)*d.trans e x) D.μ ∧
      (∫ x, f (d.u e x)*d.trans e x ∂D.μ) = 0

theorem weight_positive {m k u : ℝ} (hm : 0 < m) (hk : 0 < k) (hu : u ∈ Icc (-1:ℝ) 1) :
    0 < weightW m k u := by
  apply Real.sqrt_pos.mpr
  exact weightW_arg_pos _ _ _ hm hk (by nlinarith [hu.1, hu.2])

theorem coeff_cont {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (q : ℝ) :
    ContinuousOn (transverseCoeff m k q) (Icc (-1) 1) := by
  exact continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div
    (weight_continuous m k).continuousOn (fun _ hu => (weight_positive hm hk hu).ne'))

/-- Integral form of the pointwise estimate. No boundary assumption on the
director is used here. -/
theorem integrate_calibration (D : Body) (d : Director)
    (e : Space) (he : ‖e‖ = 1) (s t k q ε : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hk : 0 < k) (hε : ε=1 ∨ ε= -1) (hj : FiniteJet D.μ d.jet)
    (hT : Integrable (fun x => transverseCoeff (min s t) k q (ε*d.u e x)*d.trans e x) D.μ)
    (hA : Integrable (fun x => (ε*weightW (min s t) k (d.u e x) +
      (min s t-q)*d.u e x)*d.ax e x) D.μ) :
    (∫ x, transverseCoeff (min s t) k q (ε*d.u e x)*d.trans e x ∂D.μ) +
      (∫ x, (ε*weightW (min s t) k (d.u e x)+(min s t-q)*d.u e x)*d.ax e x ∂D.μ) ≤
        d.elastic D s t k q := by
  rw [← integral_add hT hA]
  exact integral_mono (hT.add hA) (hj.energy s t k q)
    (fun x => general_calibration d e x he s t k q ε hs ht hk hε)

theorem point_projection {D : Body} {d : Director} {c : Charges}
    (hc : Published.ChargeTest D d c) (hp : NullPullbacks D d)
    (e : Space) (he : ‖e‖ = 1) (m k : ℝ) :
    Integrable (fun x => weightW m k (d.u e x) * d.ax e x) D.μ ∧
    (∫ x, weightW m k (d.u e x) * d.ax e x ∂D.μ) =
      -(4*π)*keff m k*⟪e,c.moment⟫_ℝ := by
  have hw := weight_continuous m k
  have hz : (∫ u in (-1:ℝ)..1, weightW m k u - keff m k) = 0 := by
    rw [intervalIntegral.integral_sub (hw.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    linarith [keff_half m k]
  obtain ⟨hi, ho⟩ := hp.axial e he (fun u => weightW m k u - keff m k)
    (hw.sub continuous_const).continuousOn hz
  obtain ⟨hi', heq⟩ := affine_charge hc e he
  have hv : Integrable (fun x => weightW m k (d.u e x) * d.ax e x) D.μ := by
    refine (hi.add (hi'.const_mul (keff m k))).congr ?_
    filter_upwards with x
    simp only [Director.ax, Pi.add_apply]
    ring
  refine ⟨hv, ?_⟩
  unfold Director.ax at hv
  simp only [sub_mul, Director.ax] at ho
  rw [integral_sub hv (hi'.const_mul _), integral_const_mul, heq] at ho
  unfold Director.ax
  linarith

end Nematic
