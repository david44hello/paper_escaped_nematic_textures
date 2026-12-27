-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.GlobalBall
public import Nematic.GlobalMollify

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic.Global

open Flux

variable {d : Director} {c : Charges} {K : Set Space} {v : Coord}

/-- Place a smooth cutoff outside both supports. -/
theorem Distributional.smooth (hc : Distributional d c)
    (hK : IsCompact K) (hz : ∀ᵐ x, x ∉ K → current d x = 0)
    (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) :
    (∫ x, fderiv ℝ f x (current d x)) = -(4*π)*c.eval f := by
  obtain ⟨R, hr, hi⟩ := (hK.union (finite_range c.a).isCompact).isBounded.subset_ball_lt 0 0
  let B : ContDiffBump (0 : Space) := ⟨R, R+1, hr, by linarith⟩
  let φ := fun x => B x * f x
  have heq (x : Space) (hx : x ∈ K ∪ range c.a) : φ =ᶠ[𝓝 x] f := by
    filter_upwards [B.eventuallyEq_one_of_mem_ball (hi hx)] with y hy
    exact (congrArg (· * f y) hy).trans (one_mul _)
  have he : c.eval φ = c.eval f := by
    exact Finset.sum_congr rfl (fun i _ => congrArg ((c.d i : ℝ) * ·)
      (heq _ (Or.inr (mem_range_self i))).eq_of_nhds)
  rw [← he, ← hc φ (B.contDiff.mul hf) (B.hasCompactSupport.mul_right (f' := f))]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  by_cases h : x ∈ K
  · rw [(heq x (Or.inl h)).fderiv_eq]
  · simp [hx h]

private theorem measurable_pairing (hi : Integrable (current d)) (f : Space → ℝ) :
    AEStronglyMeasurable (fun x => fderiv ℝ f x (current d x)) volume := by
  have h : Continuous (fun p : (Space →L[ℝ] ℝ) × Space => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact h.comp_aestronglyMeasurable
    ((measurable_fderiv ℝ f).aestronglyMeasurable.prodMk hi.aestronglyMeasurable)

private theorem norm_pairing {L : Space →L[ℝ] ℝ} (hl : ‖L‖ ≤ 1) (x : Space) :
    ‖L x‖ ≤ ‖x‖ := (L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hl)

/-- Global testing by one-Lipschitz potentials follows from the smooth
compactly supported tests. No charge information at infinity is required. -/
theorem Distributional.test (hc : Distributional d c)
    (hi : Integrable (current d)) (hK : IsCompact K)
    (hz : ∀ᵐ x, x ∉ K → current d x = 0) : ChargeTest d c := by
  intro f hf
  have hdf (x : Space) : ‖fderiv ℝ f x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hf
  refine ⟨gradient f, Eventually.of_forall ?_, ?_, ?_, ?_⟩
  · intro x
    simpa only [gradient, LinearIsometryEquiv.norm_map] using hdf x
  · filter_upwards [hf.ae_differentiableAt (μ := volume)] with x hx
    exact hx.hasGradientAt.hasFDerivAt
  · simp_rw [inner_gradient_left]
    exact hi.norm.mono' (measurable_pairing hi f)
      (Eventually.of_forall fun x => norm_pairing (hdf x) _)
  · simp_rw [inner_gradient_left]
    obtain ⟨u, hu, hb, ht, ht'⟩ := smooth_tests hf
    have hl : Tendsto (fun i => ∫ x, fderiv ℝ (u i) x (current d x)) atTop
        (𝓝 (∫ x, fderiv ℝ f x (current d x))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖current d x‖)
        (fun i => measurable_pairing hi (u i)) hi.norm
        (fun i => Eventually.of_forall fun x => norm_pairing (hb i x) _)
        ?_
      filter_upwards [ht'] with x hx
      have h : Continuous (fun L : Space →L[ℝ] ℝ => L (current d x)) :=
        continuous_id.clm_apply continuous_const
      exact (h.tendsto _).comp hx
    have hr : Tendsto (fun i => -(4*π)*c.eval (u i)) atTop (𝓝 (-(4*π)*c.eval f)) := by
      apply tendsto_const_nhds.mul
      exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (ht (c.a j))
    exact tendsto_nhds_unique hl (hr.congr fun i => (hc.smooth hK hz (u i) (hu i)).symm)

theorem point_defects_dist (hb : BallFacts) (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hc : Distributional d c) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, energy d s t k q = energy d s t k r) ∧
    4*π*keff (min s t) k*‖c.moment‖ ≤ energy d s t k q ∧
    4*π*min (min s t) (√(min s t*k))*c.length ≤ energy d s t k q := by
  apply point_defects hb hd hK hv _ s t k q hs ht hk
  apply hc.test (hd.integrable hb hK hv).1 hK
  exact (hd.gradient_zero hK hv).mono fun _ hx h => current_zero (hx h)

end Nematic.Global
