-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Rotate
public import Nematic.Hyperbolic
public import Nematic.Circular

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

/-- Theorem 1(a) on a domain carrying the constant extension and the charges.
The same argument applies on a ball containing the support of the gradient.
The axis is chosen from the physical dipole moment, including the zero case. -/
theorem point_defects {D : Body} {d : Director} {c : Charges} {nFar : Coord}
    (hd : d.H1 D) (hj : FiniteJet D.μ d.jet) (hwall : ∀ᵐ x ∂D.σ, d.tr x = nFar)
    (hg : Published.ConstantTraceMinors D) (hc : Published.ChargeTest D d c)
    (hp : NullPullbacks D d) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, d.elastic D s t k q = d.elastic D s t k r) ∧
    4*π*keff (min s t) k*‖c.moment‖ ≤ d.elastic D s t k q ∧
    4*π*min (min s t) (√(min s t*k))*c.length ≤ d.elastic D s t k q := by
  let m := min s t
  have hz := constant_total_det hd hwall hg
  have shiftq (r : ℝ) : d.elastic D s t k q = d.elastic D s t k r := by
    unfold Director.elastic
    rw [energy_shift hj s t k q r, hz, mul_zero, add_zero]
  refine ⟨shiftq, ?_, (connections hj hc hz s t k q hs ht hk).2⟩
  obtain ⟨e, he, he'⟩ := opposing_axis c.moment
  obtain ⟨hi, ho⟩ := hp.transverse e he _ (coeff_cont (lt_min hs ht) hk m)
  obtain ⟨hi', ho'⟩ := point_projection hc hp e he m k
  rw [he'] at ho'
  rw [shiftq m]
  have hc' := integrate_calibration D d e he s t k m 1 hs ht hk (Or.inl rfl) hj
    (by simpa only [one_mul] using hi)
    (by simpa only [m, one_mul, sub_self, zero_mul, add_zero] using hi')
  dsimp only [m] at hc' ho ho'
  simp only [one_mul, sub_self, zero_mul, add_zero, ho, ho', zero_add] at hc'
  linarith only [hc']

theorem pair_energy_limit (m L : ℝ) (hm : 0 < m) (hl : 0 < L) :
    Tendsto (fun k => 4*π*keff m k*L) (𝓝[>] 0) (𝓝 (2*π*m*L)) ∧ 0 < 2*π*m*L := by
  exact ⟨by convert ((keff_soft m hm).const_mul (4*π)).mul_const L using 2; ring, by positivity⟩

theorem keff_closed (m k : ℝ) (hm : 0 < m) (hk : 0 < k) :
    keff m k = if k < m then
      1/2 * √m * (√m + k / √(m-k) * Real.arsinh (√((m-k)/k)))
      else if k = m then m else
      1/2 * √m * (√m + k / √(k-m) * Real.arcsin (√((k-m)/k))) := by
  split
  · exact keff_of_lt _ _ hk ‹_›
  · split
    · subst k
      exact keff_equal _ hm
    · exact keff_of_gt _ _ hm (by grind)

end Nematic
