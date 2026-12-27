-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.CompactSystemFrame
public import Nematic.CompactWeightedLocality
public import Nematic.Weighted
public import Nematic.CompositionProof

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic.CompactSystem

open Global (compactComposition Sobolev LocalSobolev Distributional)
open Flux Nematic.Pullback

/-! # Weighted distributional Jacobians for compact perturbations

Restrict shifted target potentials to the compact set on which the director
can vary. Their weak equations hold for ambient tests, so `cross_test` applies
without a surface measure, a trace formula or any boundary regularity.
-/

variable {d : Director} {v : Coord} {K : Set Space} {ζ : Space → ℝ} {c : Charges}

private theorem shifted_potential (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    {A : Coord → Coord} (hA : Gradient A) :
    ∃ f : Space → ℝ, Box.Dirichlet K f (fun x => (d.G x)ᵀ *ᵥ A (d.n x)) 0 := by
  obtain ⟨ha, F, h0, hF⟩ := hA
  obtain ⟨hf, hg⟩ := compactComposition d v K hd hK hv F A h0 ha hF
  refine ⟨_, hf.restrict _, fun j => (hg j).1.restrict _, ?_⟩
  intro φ hφ hs j
  simp only [sub_zero]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  · exact (hg j).2 φ hφ hs
  · filter_upwards [hv, hd.gradient_zero hK hv] with x hx hG h
    simp [hx h, hG h]

private theorem exact_pair_test (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    {A B : Coord → Coord} (hA : Gradient A) (hB : Gradient B) :
    Vanishes ⟨K, 0, 0⟩ (fun x => (d.n x ⬝ᵥ (A (d.n x) ⨯₃ B (d.n x))) *
      fderiv ℝ ζ x (current d x)) := by
  obtain ⟨f, hf⟩ := shifted_potential hd hK hv hA
  obtain ⟨g, hg⟩ := shifted_potential hd hK hv hB
  apply (cross_test (D := ⟨K, 0, 0⟩) hK.measurableSet hK.isBounded hf hg hζ hs).congr
  intro x
  rw [cross_gradient]
  exact map_smul (fderiv ℝ ζ x) _ (current d x)

private theorem pairing_integrable (hd : Sobolev d v)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ) :
    Integrable (fun x => fderiv ℝ ζ x (current d x)) := by
  have hc := hζ.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous hc
  exact (ContinuousLinearMap.id ℝ (Space →L[ℝ] ℝ)).integrable_of_bilin_of_bdd_left
    C hc.aestronglyMeasurable (Eventually.of_forall hC) (current_integrable hd)

/-- A continuous latitude weight with integral zero gives a divergence-free
current. The restriction to K in the proof of the mixed identities can be
removed because the lab gradient vanishes almost everywhere off K. -/
theorem zero_mean_pairing (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (e : Space) (he : ‖e‖ = 1) (F : ℝ → ℝ) (hF : ContinuousOn F (Icc (-1) 1))
    (hz : (∫ t in (-1:ℝ)..1, F t) = 0) :
    Integrable (fun x => F (d.u e x) * fderiv ℝ ζ x (current d x)) ∧
    (∫ x, F (d.u e x) * fderiv ℝ ζ x (current d x)) = 0 := by
  let D : Body := ⟨K, 0, 0⟩
  have hi : K ⊆ D.region := Subset.rfl
  have hzero (x : Space) (hx : d.G x = 0) :
      F (d.u e x) * fderiv ℝ ζ x (current d x) = 0 := by
    rw [Global.current_zero hx, map_zero, mul_zero]
  have h : Vanishes D (fun x => F (d.u e x) * fderiv ℝ ζ x (current d x)) := by
    refine continuous_tests (fun x => axis_mem d e x he)
      (pairing_integrable hd hζ hs).norm.restrict (fun _ => le_rfl) F hF ?_
    intro p hp
    obtain ⟨q, hq⟩ := factor_primitive p (hp.trans hz)
    have ht := fun i => exact_pair_test hd hK hv hζ hs
      (gradient_product e.ofLp (basis i) q) (gradient_const (e.ofLp ⨯₃ basis i))
    apply (Vanishes.sum _ ht).congr
    intro x
    rw [← Finset.sum_mul, axial_form _ _ (axis_dot_self he) (unit_dot d x), dot_axis, hq]
  have hG := hd.gradient_zero hK hv
  exact ⟨Global.integrable_of_restrict hG hi hK.measurableSet hzero h.1,
    (Global.integral_restrict hG hi hzero).symm.trans h.2⟩

/-- The whole-space pairing scales by the spherical average of the weight.
This identity and integrability hold without any charge hypothesis. -/
theorem weighted_pairing (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (e : Space) (he : ‖e‖ = 1) (F : ℝ → ℝ) (hF : ContinuousOn F (Icc (-1) 1)) :
    Integrable (fun x => F (d.u e x) * fderiv ℝ ζ x (current d x)) ∧
    (∫ x, F (d.u e x) * fderiv ℝ ζ x (current d x)) =
      ((∫ t in (-1:ℝ)..1, F t) / 2) * ∫ x, fderiv ℝ ζ x (current d x) := by
  let a := (∫ t in (-1:ℝ)..1, F t) / 2
  have hz : (∫ t in (-1:ℝ)..1, F t - a) = 0 := by
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable_of_Icc (by norm_num))
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    unfold a
    ring
  obtain ⟨hi, ho⟩ := zero_mean_pairing hd hK hv hζ hs e he (fun t => F t - a)
    (hF.sub continuousOn_const) hz
  have ha := (pairing_integrable hd hζ hs).const_mul a
  have decompose (x : Space) : F (d.u e x) * fderiv ℝ ζ x (current d x) =
      (F (d.u e x) - a) * fderiv ℝ ζ x (current d x) + a * fderiv ℝ ζ x (current d x) := by
    rw [sub_mul, sub_add_cancel]
  simp_rw [decompose]
  exact ⟨hi.add ha, by rw [integral_add hi ha, ho, zero_add, integral_const_mul]⟩

/-- A continuous latitude weight multiplies every signed charge by the
same spherical average. -/
theorem weighted_jacobian (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v) (hc : Distributional d c)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (e : Space) (he : ‖e‖ = 1) (F : ℝ → ℝ) (hF : ContinuousOn F (Icc (-1) 1)) :
    (∫ x, F (d.u e x) * fderiv ℝ ζ x (current d x)) =
      -(4*π)*((∫ t in (-1:ℝ)..1, F t) / 2)*c.eval ζ := by
  rw [(weighted_pairing hd hK hv hζ hs e he F hF).2, hc ζ hζ hs]
  ring

/-- Step 1.4 of Theorem 1 with the calibration weight and prescribed charges. -/
theorem PhiStar_jacobian (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v) (hc : Distributional d c)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (e : Space) (he : ‖e‖ = 1) {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    (∫ x, PhiStar m k (d.u e x) * fderiv ℝ ζ x (current d x)) =
      -(4*π)*keff m k*c.eval ζ := by
  rw [weighted_jacobian hd hK hv hc hζ hs e he _ (PhiStar_continuousOn hm hk),
    PhiStar_integral hm hk, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

variable {Ω : Set Space}

/-- Bounded-region version for the locally Sobolev constant extension.
The charge equation is imposed on that extension in all of space. In
particular, tests may cross the boundary of the region. -/
theorem weighted_jacobian_on (hd : LocalSobolev d)
    (hΩ : Bornology.IsBounded Ω) (hv : ∀ᵐ x, x ∉ Ω → d.n x = v) (hc : Distributional d c)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (e : Space) (he : ‖e‖ = 1) (F : ℝ → ℝ) (hF : ContinuousOn F (Icc (-1) 1)) :
    (∫ x in Ω, F (d.u e x) * fderiv ℝ ζ x (current d x)) =
      -(4*π)*((∫ t in (-1:ℝ)..1, F t) / 2)*c.eval ζ := by
  have hK := hΩ.isCompact_closure
  have hv' : ∀ᵐ x, x ∉ closure Ω → d.n x = v :=
    hv.mono fun _ hx h => hx (fun hmem => h (subset_closure hmem))
  have hd' := hd.global hK hv'
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  · exact weighted_jacobian hd' hK hv' hc hζ hs e he F hF
  · filter_upwards [hv, gradient_zero_of_eq compactComposition hd' hK hv'] with x hx hG h
    rw [Global.current_zero (hG (hx h)), map_zero, mul_zero]

/-- Step 1.4 on a bounded region with the charge of the constant extension. -/
theorem PhiStar_jacobian_on (hd : LocalSobolev d)
    (hΩ : Bornology.IsBounded Ω) (hv : ∀ᵐ x, x ∉ Ω → d.n x = v) (hc : Distributional d c)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (e : Space) (he : ‖e‖ = 1) {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    (∫ x in Ω, PhiStar m k (d.u e x) * fderiv ℝ ζ x (current d x)) =
      -(4*π)*keff m k*c.eval ζ := by
  rw [weighted_jacobian_on hd hΩ hv hc hζ hs e he _ (PhiStar_continuousOn hm hk),
    PhiStar_integral hm hk, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end Nematic.CompactSystem
