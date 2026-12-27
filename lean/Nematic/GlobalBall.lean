-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.GlobalFrame
public import Nematic.Mixed
public import Nematic.GlobalWeak

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic.Global

open Flux

/-- Whole-space testing of the charge equation. There are no boundary
conditions on the potential. -/
def ChargeTest (d : Director) (c : Charges) : Prop :=
  ∀ f : Space → ℝ, LipschitzWith 1 f →
    ∃ g : Space → Space, (∀ᵐ x, ‖g x‖ ≤ 1) ∧
      (∀ᵐ x, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
      Integrable (fun x => ⟪g x, current d x⟫_ℝ) ∧
      (∫ x, ⟪g x, current d x⟫_ℝ) = -(4*π)*c.eval f

variable {d : Director} {v : Coord} {K : Set Space} {D : Body} {c : Charges}

theorem current_zero {x : Space} (h : d.G x = 0) : current d x = 0 := by
  apply WithLp.ofLp_injective
  have he := Pullback.adj_lab d x (d.n x)
  rw [Pullback.unit_dot, one_smul, h] at he
  rw [← he]
  simp

theorem energy_zero {x : Space} (h : d.G x = 0) (s t k q : ℝ) :
    (d.jet x).energy s t k q = 0 := by
  simp [energy_lab, h, frob, nullTerm]

/-- Any observable vanishing at zero lab gradient has the same integral
on a large ball and on all of space. -/
theorem integral_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hz : ∀ᵐ x, x ∉ K → d.G x = 0) (hi : K ⊆ D.region)
    {F : Space → E} (hF : ∀ x, d.G x = 0 → F x = 0) :
    (∫ x, F x ∂D.μ) = ∫ x, F x := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hz] with x hx h
  exact hF x (hx (mt (@hi x) h))

theorem integrable_of_restrict {E : Type*} [NormedAddCommGroup E]
    (hz : ∀ᵐ x, x ∉ K → d.G x = 0) (hi : K ⊆ D.region) (hm : MeasurableSet D.region)
    {F : Space → E} (hF : ∀ x, d.G x = 0 → F x = 0) (h : Integrable F D.μ) :
    Integrable F := by
  refine ((integrable_indicator_iff hm).mpr h).congr ?_
  filter_upwards [hz] with x hx
  by_cases hx' : x ∈ D.region
  · exact indicator_of_mem hx' _
  · rw [indicator_of_notMem hx', hF x (hx (mt (@hi x) hx'))]

theorem ChargeTest.restrict (hc : ChargeTest d c)
    (hz : ∀ᵐ x, x ∉ K → d.G x = 0) (hi : K ⊆ D.region) :
    Published.ChargeTest D d c := by
  intro f hf
  obtain ⟨g, hg, he, hint, heq⟩ := hc f hf
  refine ⟨g, ae_restrict_of_ae hg, ae_restrict_of_ae he, hint.restrict, ?_⟩
  refine Eq.trans (integral_restrict hz hi ?_) heq
  intro x hx
  rw [current_zero hx, inner_zero_right]

/-- On a body with constant trace, the lab-frame Sobolev condition alone
suffices for the two bounds. -/
theorem on_body (hd : d.H1 D) (hw : ∀ᵐ x ∂D.σ, d.tr x = v)
    (hg : Published.ConstantTraceMinors D) (hch : Pullback.ChainRule D)
    (hc : Published.ChargeTest D d c) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, d.elastic D s t k q = d.elastic D s t k r) ∧
    4*π*keff (min s t) k*‖c.moment‖ ≤ d.elastic D s t k q ∧
    4*π*min (min s t) (√(min s t*k))*c.length ≤ d.elastic D s t k q := by
  have hd' := reframe_H1 hd
  have hj := reframe_finite hd
  have hw' : ∀ᵐ x ∂D.σ, (reframe d).tr x = v := hw
  have hc' : Published.ChargeTest D (reframe d) c := by
    simpa only [Published.ChargeTest, reframe_current] using hc
  have hp := Pullback.nullPullbacks hd' hj hw' hg hch
  simpa only [Director.elastic, reframe_energy] using
    Nematic.point_defects hd' hj hw' hg hc' hp s t k q hs ht hk

/-- Choose one ball for the field and any further compact set of interest
(such as the support of the charge measure). -/
theorem Sobolev.ball (hd : Sobolev d v) (hb : BallFacts)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v) {L : Set Space} (hL : IsCompact L) :
    ∃ D : Body, (∃ R : ℝ, 0 < R ∧ D.region = Metric.ball (0 : Space) R) ∧
      K ∪ L ⊆ D.region ∧ (traced d v).H1 D ∧ Published.ConstantTraceMinors D ∧
      Pullback.ChainRule D := by
  obtain ⟨R, hr, hi⟩ := (hK.union hL).isBounded.subset_ball_lt 0 0
  obtain ⟨D, hD, hconst, hch⟩ := hb R hr
  have hg := Mixed.minor_law D (by rw [hD]; exact measurableSet_ball)
    (by rw [hD]; exact Metric.isBounded_ball) hconst
  rw [← hD] at hi
  exact ⟨D, ⟨R, hr, hD⟩, hi, hd.restrict hK hv (subset_union_left.trans hi) hconst, hg, hch⟩

/-- Integrability on the whole space is a consequence of the physical
hypotheses, also when the original director frame is nonmeasurable. -/
theorem Sobolev.integrable (hd : Sobolev d v) (hb : BallFacts)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v) :
    Integrable (current d) ∧
      ∀ s t k q : ℝ, Integrable (fun x => (d.jet x).energy s t k q) := by
  obtain ⟨D, ⟨R, _, hD⟩, hi, h1, _⟩ := hd.ball hb hK hv isCompact_empty
  have hm : MeasurableSet D.region := hD.symm ▸ measurableSet_ball
  have hz := hd.gradient_zero hK hv
  have hi' : K ⊆ D.region := subset_union_left.trans hi
  have hj := reframe_finite h1
  constructor
  · apply integrable_of_restrict hz hi' hm (fun _ => current_zero)
    change Integrable (current (traced d v)) D.μ
    rw [← reframe_current]
    have hnorm : Integrable (fun x => ‖current (reframe (traced d v)) x‖) D.μ := by
      simpa only [norm_current] using mass_integrable hj
    have hn : AEMeasurable (traced d v).n D.μ :=
      aemeasurable_pi_iff.mpr fun i => (h1.1 i).1.aemeasurable
    have hG : AEMeasurable (fun x => fun i j => (traced d v).G x i j) D.μ :=
      aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
        ((h1.1 i).2.2.1 j).aemeasurable
    have hcont : Continuous (fun p : (Fin 3 → Fin 3 → ℝ) × Coord =>
        (WithLp.toLp 2 ((Matrix.of p.1).adjugate *ᵥ p.2) : Space)) := by
      exact (PiLp.continuous_toLp 2 _).comp
        (continuous_fst.matrixOf.matrix_adjugate.matrix_mulVec continuous_snd)
    have heq : (fun x => WithLp.toLp 2 (((traced d v).G x).adjugate *ᵥ (traced d v).n x)) =
        current (reframe (traced d v)) := by
      rw [reframe_current]
      funext x
      rw [Pullback.adj_lab, Pullback.unit_dot, one_smul]
    apply (integrable_norm_iff ?_).mp hnorm
    rw [← heq]
    exact (hcont.measurable.comp_aemeasurable (hG.prodMk hn)).aestronglyMeasurable
  · intro s t k q
    apply integrable_of_restrict hz hi' hm (fun _ hx => energy_zero hx s t k q)
    change Integrable (fun x => ((traced d v).jet x).energy s t k q) D.μ
    simpa only [reframe_energy] using hj.energy s t k q

theorem energy_restrict (hz : ∀ᵐ x, x ∉ K → d.G x = 0) (hi : K ⊆ D.region)
    (s t k q : ℝ) : d.elastic D s t k q = energy d s t k q :=
  integral_restrict hz hi (fun _ hx => energy_zero hx s t k q)

/-- Theorem 1(a,c). The trace and the measurable choice of frame used in
the auxiliary ball disappear from the conclusion. The unshifted coefficient
q is arbitrary. The charges can have zero moment. -/
theorem point_defects (hb : BallFacts) (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hc : ChargeTest d c) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, energy d s t k q = energy d s t k r) ∧
    4*π*keff (min s t) k*‖c.moment‖ ≤ energy d s t k q ∧
    4*π*min (min s t) (√(min s t*k))*c.length ≤ energy d s t k q := by
  obtain ⟨D, _, hi, h1, hg, hch⟩ := hd.ball hb hK hv (finite_range c.a).isCompact
  have hi' : K ⊆ D.region := subset_union_left.trans hi
  have hz := hd.gradient_zero hK hv
  have hw : ∀ᵐ x ∂D.σ, (traced d v).tr x = v := Eventually.of_forall fun _ => rfl
  have hc' : Published.ChargeTest D (traced d v) c := hc.restrict hz hi'
  have he (r : ℝ) : (traced d v).elastic D s t k r = energy d s t k r :=
    energy_restrict hz hi' _ _ _ _
  simpa only [he] using on_body h1 hw hg hch hc' s t k q hs ht hk

theorem det_restrict (hz : ∀ᵐ x, x ∉ K → d.G x = 0) (hi : K ⊆ D.region) :
    (∫ x, (d.jet x).det ∂D.μ) = ∫ x, (d.jet x).det := by
  apply integral_restrict hz hi
  intro x hx
  rw [← Pullback.dot_det, current_zero hx]
  simp

theorem mass_restrict (hz : ∀ᵐ x, x ∉ K → d.G x = 0) (hi : K ⊆ D.region) :
    (∫ x, (d.jet x).mass ∂D.μ) = ∫ x, (d.jet x).mass := by
  apply integral_restrict hz hi
  intro x hx
  rw [← norm_current, current_zero hx, norm_zero]

theorem Sobolev.total_det (hd : Sobolev d v) (hb : BallFacts)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v) : (∫ x, (d.jet x).det) = 0 := by
  obtain ⟨D, _, hi, h1, hg, _⟩ := hd.ball hb hK hv isCompact_empty
  have hw : ∀ᵐ x ∂D.σ, (traced d v).tr x = v := Eventually.of_forall fun _ => rfl
  have hi' : K ⊆ D.region := subset_union_left.trans hi
  rw [← det_restrict (hd.gradient_zero hK hv) hi']
  exact constant_total_det (d := traced d v) h1 hw hg

/-- The full-space connection bound before multiplication by the optimal
pointwise ratio. -/
theorem connection_bound (hb : BallFacts) (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v) (hc : ChargeTest d c) :
    4*π*c.length ≤ ∫ x, (d.jet x).mass := by
  obtain ⟨D, _, hi, h1, _⟩ := hd.ball hb hK hv (finite_range c.a).isCompact
  have hz := hd.gradient_zero hK hv
  have hi' : K ⊆ D.region := subset_union_left.trans hi
  have hc' : Published.ChargeTest D (traced d v) c := hc.restrict hz hi'
  have hc'' : Published.ChargeTest D (reframe (traced d v)) c := by
    simpa only [Published.ChargeTest, reframe_current] using hc'
  rw [← mass_restrict hz hi']
  have h := Nematic.connection_bound (reframe_finite h1) hc''
  simp_rw [← norm_current, reframe_current, norm_current] at h
  exact h

end Nematic.Global
