-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.GlobalTesting
public import Nematic.Phi

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic
open Flux

/-!
# Weighted distributional Jacobians in Step 1.4 of Theorem 1

To test a pair of exact differentials, multiply one zero-trace potential
by each partial derivative of the test function. In the cyclic sum of
the three mixed identities the Hessian terms cancel by symmetry.
The polynomial decomposition in `axial_form` and uniform approximation
with fixed integral then apply to the pairing with the test gradient.
The test need not vanish on the boundary of the body.
-/

namespace Pullback
open Box (Dirichlet diff diff_smooth diff_support diff_comm)

variable {D : Body} {d : Director} {c : Coord} {ζ : Space → ℝ}

theorem Vanishes.add {f g : Space → ℝ} (hf : Vanishes D f) (hg : Vanishes D g) :
    Vanishes D (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2, zero_add]⟩

private theorem mul_test_L2 {μ : Measure Space} {f φ : Space → ℝ}
    (hf : MemLp f 2 μ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    MemLp (fun x => f x * φ x) 2 μ := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hφ.continuous
  apply hf.of_le_mul (c := C) (hf.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- The weak product rule for a compact smooth multiplier on a zero extension. -/
private theorem mul_test (U : Mixed.Domain) {f φ : Space → ℝ} {g : Space → Coord} {a : ℝ}
    (hf : Dirichlet U.region f g a) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    Dirichlet U.region (fun x => (f x - a) * φ x)
      (fun x i => g x i * φ x + (f x - a) * diff φ i x) 0 := by
  have h0 := Mixed.offset_sq (D := U) hf
  refine ⟨mul_test_L2 h0 hφ hs, fun i => (mul_test_L2 (hf.2.1 i) hφ hs).add
    (mul_test_L2 h0 (diff_smooth hφ i) (diff_support hs i)), ?_⟩
  intro ψ hψ _ i
  refine Eq.trans (integral_congr_ae ?_) (hf.2.2 (φ * ψ) (hφ.mul hψ) hs.mul_right i)
  filter_upwards with x
  change ((f x - a) * φ x - 0) * diff ψ i x +
    (g x i * φ x + (f x - a) * diff φ i x) * ψ x =
    (f x - a) * diff (φ * ψ) i x + g x i * (φ * ψ) x
  rw [Box.diff_mul hφ hψ, Pi.mul_apply]
  ring

private theorem eval_coord (ζ : Space → ℝ) (x : Space) (w : Coord) :
    fderiv ℝ ζ x (WithLp.toLp 2 w) =
      w 0 * diff ζ 0 x + w 1 * diff ζ 1 x + w 2 * diff ζ 2 x := by
  have hw : WithLp.toLp 2 w = w 0 • Box.basis 0 + w 1 • Box.basis 1 + w 2 • Box.basis 2 := by
    ext i
    fin_cases i <;> simp [Box.basis, EuclideanSpace.single]
  rw [hw, map_add, map_add, map_smul, map_smul, map_smul]
  rfl

/-- The cross product of two weak gradients with constant boundary values
annihilates every compact smooth gradient, including tests crossing the boundary. -/
theorem cross_test (hm : MeasurableSet D.region) (hb : Bornology.IsBounded D.region)
    {f g : Space → ℝ} {df dg : Space → Coord} {a b : ℝ}
    (hf : Dirichlet D.region f df a) (hg : Dirichlet D.region g dg b)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ) :
    Vanishes D (fun x => fderiv ℝ ζ x (WithLp.toLp 2 (df x ⨯₃ dg x))) := by
  let U : Mixed.Domain := ⟨D.region, hm, hb⟩
  -- A k is the weak gradient of the product (g - b) ∂ₖζ.
  let A := fun (k : Fin 3) (x : Space) (j : Fin 3) =>
    dg x j * diff ζ k x + (g x - b) * diff (diff ζ k) j x
  have hv (k i j : Fin 3) :
      Vanishes D (fun x => df x i * A k x j - df x j * A k x i) := by
    have hp := mul_test U hg (diff_smooth hζ k) (diff_support hs k)
    have hi (l r : Fin 3) : Integrable (fun x => df x l * A k x r) D.μ :=
      (hf.2.1 l).integrable_mul (hp.2.1 r)
    refine ⟨(hi i j).sub (hi j i), ?_⟩
    rw [integral_sub (hi i j) (hi j i), sub_eq_zero]
    exact Mixed.mixed_ibp (D := U) hf hp i j
  apply (((hv 0 1 2).add (hv 1 2 0)).add (hv 2 0 1)).congr
  intro x
  rw [eval_coord]
  simp [A, cross_apply, diff_comm hζ 1 0, diff_comm hζ 2 0, diff_comm hζ 2 1]
  ring

/-- The chain rule already gives the scalar constant Green formula. The
polynomial in the squared radius equals a on the sphere, has zero differential
there, and vanishes at the origin as required by the chain rule. -/
theorem ChainRule.constants (hc : ChainRule D) (hd : d.H1 D) : Mixed.Constants D := by
  intro a
  let T := fun y : Coord => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2
  let F := fun y : Coord => a * (1 - (T y - 1) * (T y - 1))
  let A := fun y : Coord => (-4*a*(T y - 1)) • y
  have hT (y : Coord) : HasFDerivAt T ((2:ℝ) • cov y) y := by
    have h (i : Fin 3) := (cov (basis i)).hasFDerivAt (x := y)
    convert (((h 0).mul (h 0)).add ((h 1).mul (h 1))).add ((h 2).mul (h 2)) using 1
    · funext z
      simp [T, cov_apply, basis, sq]
    · ext z
      simp [cov_apply, basis, dotProduct, Fin.sum_univ_three, Pi.single_apply]
      ring
  have hF (y : Coord) : HasFDerivAt F (cov (A y)) y := by
    have h := (hT y).sub_const 1
    convert (((h.mul h).const_sub 1).const_mul a) using 1
    ext z
    simp [A, cov_apply, smul_dotProduct]
    ring
  have h := hc d.component hd.1 1
    (Eventually.of_forall fun x => component_le (d.frame x).unit)
    (hd.2.mono fun _ hx => component_le hx) F A (by simp [F, T])
    (by unfold A T; fun_prop) hF
  have hval : (compose d.component F A).val = fun _ => a := by
    funext x
    change F (d.n x) = a
    simp [F, show T (d.n x) = 1 from (d.frame x).unit]
  have hg : (compose d.component F A).g = fun _ _ => 0 := by
    funext x
    change (d.G x)ᵀ *ᵥ A (d.n x) = 0
    simp [A, show T (d.n x) = 1 from (d.frame x).unit]
  have ht : (compose d.component F A).tr =ᵐ[D.σ] fun _ => a := by
    filter_upwards [hd.2] with x hx
    change F (d.tr x) = a
    simp [F, show T (d.tr x) = 1 from hx]
  unfold Scalar.H1 at h ⊢
  rw [hval, hg] at h
  refine ⟨h.1, h.2.1.ae_eq ht, h.2.2.1, fun φ hφ hs i => (h.2.2.2 φ hφ hs i).trans ?_⟩
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  rw [hx]

/-- Distributional version of `exact_pair` for exact target one-forms. -/
theorem exact_pair_test (hm : MeasurableSet D.region) (hb : Bornology.IsBounded D.region)
    (hd : d.H1 D) (ht : ∀ᵐ x ∂D.σ, d.tr x = c) (hc : ChainRule D)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    {A B : Coord → Coord} (hA : Gradient A) (hB : Gradient B) :
    Vanishes D (fun x => (d.n x ⬝ᵥ (A (d.n x) ⨯₃ B (d.n x))) *
      fderiv ℝ ζ x (current d x)) := by
  obtain ⟨f, hf, ⟨a, ha⟩, gf⟩ := realize hd ht hc hA
  obtain ⟨g, hg, ⟨b, hb'⟩, gg⟩ := realize hd ht hc hB
  have hconst := hc.constants hd
  have hf' := Mixed.dirichlet hf (hconst a) ha
  have hg' := Mixed.dirichlet hg (hconst b) hb'
  apply (cross_test hm hb hf' hg' hζ hs).congr
  intro x
  rw [gf, gg, cross_gradient]
  exact map_smul (fderiv ℝ ζ x) _ (current d x)

open Polynomial

/-- A latitude polynomial of mean zero gives an exact two-form on the sphere. -/
theorem axial_test (hm : MeasurableSet D.region) (hb : Bornology.IsBounded D.region)
    (hd : d.H1 D) (ht : ∀ᵐ x ∂D.σ, d.tr x = c) (hc : ChainRule D)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (e : Space) (he : ‖e‖ = 1) (p : ℝ[X]) (hp : (∫ u in (-1:ℝ)..1, p.eval u) = 0) :
    Vanishes D (fun x => p.eval (d.u e x) * fderiv ℝ ζ x (current d x)) := by
  obtain ⟨q, hq⟩ := factor_primitive p hp
  have hv := fun i => exact_pair_test hm hb hd ht hc hζ hs
    (gradient_product e.ofLp (basis i) q) (gradient_const (e.ofLp ⨯₃ basis i))
  apply (Vanishes.sum _ hv).congr
  intro x
  rw [← Finset.sum_mul, axial_form _ _ (axis_dot_self he) (unit_dot d x), dot_axis, hq]

/-- Recover integrability of the unweighted pairing from the three linear
latitude tests using the unit-length constraint. This avoids any measurability
assumption on the chosen frame. -/
theorem test_integrable (hm : MeasurableSet D.region) (hb : Bornology.IsBounded D.region)
    (hd : d.H1 D) (ht : ∀ᵐ x ∂D.σ, d.tr x = c) (hc : ChainRule D)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ) :
    Integrable (fun x => fderiv ℝ ζ x (current d x)) D.μ := by
  let J := fun x => fderiv ℝ ζ x (current d x)
  have hi (i : Fin 3) : Integrable (fun x => d.n x i * J x) D.μ := by
    have hv := axial_test hm hb hd ht hc hζ hs (Box.basis i) (by simp [Box.basis])
      X (by simp only [eval_X]; rw [integral_id]; norm_num)
    refine hv.1.congr (Eventually.of_forall fun x => ?_)
    simp only [eval_X, ← dot_axis]
    change (d.n x ⬝ᵥ Pi.single i 1) * J x = _
    simp
  have hi' (i : Fin 3) : Integrable (fun x => d.n x i * (d.n x i * J x)) D.μ := by
    refine (hi i).bdd_mul (hd.1 i).1.aestronglyMeasurable (c := 1) ?_
    filter_upwards with x
    exact component_le (d.frame x).unit i
  refine (integrable_finsetSum Finset.univ (fun i _ => hi' i)).congr ?_
  filter_upwards with x
  simp only [← mul_assoc, ← Finset.sum_mul]
  change (d.n x ⬝ᵥ d.n x) * J x = J x
  rw [unit_dot, one_mul]

/-- A continuous weight of mean zero makes the weighted current divergence free. -/
theorem zero_mean_test (hm : MeasurableSet D.region) (hb : Bornology.IsBounded D.region)
    (hd : d.H1 D) (ht : ∀ᵐ x ∂D.σ, d.tr x = c) (hc : ChainRule D)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (e : Space) (he : ‖e‖ = 1) (F : ℝ → ℝ) (hF : ContinuousOn F (Icc (-1) 1))
    (hz : (∫ t in (-1:ℝ)..1, F t) = 0) :
    Vanishes D (fun x => F (d.u e x) * fderiv ℝ ζ x (current d x)) :=
  continuous_tests (fun x => axis_mem d e x he) (test_integrable hm hb hd ht hc hζ hs).norm
    (fun _ => le_rfl) F hF (fun p hp => axial_test hm hb hd ht hc hζ hs e he p (hp.trans hz))

/-- Testing the weighted Jacobian on a bounded body with constant trace.
The multiplier is the spherical average of the latitude weight. -/
theorem weighted_jacobian (hm : MeasurableSet D.region) (hb : Bornology.IsBounded D.region)
    (hd : d.H1 D) (ht : ∀ᵐ x ∂D.σ, d.tr x = c) (hc : ChainRule D)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (e : Space) (he : ‖e‖ = 1) (F : ℝ → ℝ) (hF : ContinuousOn F (Icc (-1) 1)) :
    Integrable (fun x => F (d.u e x) * fderiv ℝ ζ x (current d x)) D.μ ∧
    (∫ x, F (d.u e x) * fderiv ℝ ζ x (current d x) ∂D.μ) =
      ((∫ t in (-1:ℝ)..1, F t) / 2) * ∫ x, fderiv ℝ ζ x (current d x) ∂D.μ := by
  let a := (∫ t in (-1:ℝ)..1, F t) / 2
  have hz : (∫ t in (-1:ℝ)..1, F t - a) = 0 := by
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable_of_Icc (by norm_num))
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    unfold a
    ring
  obtain ⟨hi, ho⟩ := zero_mean_test hm hb hd ht hc hζ hs e he (fun t => F t - a)
    (hF.sub continuousOn_const) hz
  have ha := (test_integrable hm hb hd ht hc hζ hs).const_mul a
  have hw : Integrable (fun x => F (d.u e x) * fderiv ℝ ζ x (current d x)) D.μ := by
    refine (hi.add ha).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, sub_mul, sub_add_cancel]
  simp only [sub_mul] at ho
  rw [integral_sub hw ha, integral_const_mul, sub_eq_zero] at ho
  exact ⟨hw, ho⟩

/-- Step 1.4 on a body, with the calibration weight of Step 1.3. -/
theorem PhiStar_jacobian (hm : MeasurableSet D.region) (hb : Bornology.IsBounded D.region)
    (hd : d.H1 D) (ht : ∀ᵐ x ∂D.σ, d.tr x = c) (hc : ChainRule D)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (e : Space) (he : ‖e‖ = 1) {m k : ℝ} (hm' : 0 < m) (hk : 0 < k) :
    Integrable (fun x => PhiStar m k (d.u e x) * fderiv ℝ ζ x (current d x)) D.μ ∧
    (∫ x, PhiStar m k (d.u e x) * fderiv ℝ ζ x (current d x) ∂D.μ) =
      keff m k * ∫ x, fderiv ℝ ζ x (current d x) ∂D.μ := by
  have h := weighted_jacobian hm hb hd ht hc hζ hs e he _ (PhiStar_continuousOn hm' hk)
  rwa [PhiStar_integral hm' hk, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h

end Pullback

namespace Global

variable {d : Director} {v : Coord} {K : Set Space} {ζ : Space → ℝ} {c : Charges}

/-- Restriction to a ball and extension of the integrals by zero give the
weighted distributional identity on all of space, with no charge hypothesis. -/
theorem Sobolev.weighted_jacobian (hd : Sobolev d v) (hb : BallFacts)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (e : Space) (he : ‖e‖ = 1) (F : ℝ → ℝ) (hF : ContinuousOn F (Icc (-1) 1)) :
    Integrable (fun x => F (d.u e x) * fderiv ℝ ζ x (current d x)) ∧
    (∫ x, F (d.u e x) * fderiv ℝ ζ x (current d x)) =
      ((∫ t in (-1:ℝ)..1, F t) / 2) * ∫ x, fderiv ℝ ζ x (current d x) := by
  obtain ⟨D, ⟨R, _, hD⟩, hi, h1, _, hc⟩ := hd.ball hb hK hv isCompact_empty
  have hmeas : MeasurableSet D.region := hD.symm ▸ measurableSet_ball
  have hbd : Bornology.IsBounded D.region := hD.symm ▸ Metric.isBounded_ball
  have ht : ∀ᵐ x ∂D.σ, (traced d v).tr x = v := Eventually.of_forall fun _ => rfl
  obtain ⟨hw, heq⟩ := Pullback.weighted_jacobian hmeas hbd h1 ht hc hζ hs e he F hF
  have hsub : K ⊆ D.region := subset_union_left.trans hi
  have hz := hd.gradient_zero hK hv
  have hJ (x : Space) (hx : d.G x = 0) : fderiv ℝ ζ x (current d x) = 0 := by
    rw [current_zero hx, map_zero]
  have hW (x : Space) (hx : d.G x = 0) :
      F (d.u e x) * fderiv ℝ ζ x (current d x) = 0 := by rw [hJ x hx, mul_zero]
  refine ⟨integrable_of_restrict hz hsub hmeas hW hw, ?_⟩
  rw [← integral_restrict hz hsub hW, ← integral_restrict hz hsub hJ]
  exact heq

/-- Whole-space specialization of the latitude formula to Φ★. -/
theorem Sobolev.PhiStar_jacobian (hd : Sobolev d v) (hb : BallFacts)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (e : Space) (he : ‖e‖ = 1) {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    Integrable (fun x => PhiStar m k (d.u e x) * fderiv ℝ ζ x (current d x)) ∧
    (∫ x, PhiStar m k (d.u e x) * fderiv ℝ ζ x (current d x)) =
      keff m k * ∫ x, fderiv ℝ ζ x (current d x) := by
  have h := hd.weighted_jacobian hb hK hv hζ hs e he _ (PhiStar_continuousOn hm hk)
  rwa [PhiStar_integral hm hk, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h

/-- A continuous latitude weight scales each distributional charge by the
same spherical mean. The minus sign comes from testing a divergence. -/
theorem Distributional.weighted_jacobian (hcharge : Distributional d c)
    (hd : Sobolev d v) (hb : BallFacts) (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (e : Space) (he : ‖e‖ = 1) (F : ℝ → ℝ) (hF : ContinuousOn F (Icc (-1) 1)) :
    (∫ x, F (d.u e x) * fderiv ℝ ζ x (current d x)) =
      -(4*π)*((∫ t in (-1:ℝ)..1, F t) / 2)*c.eval ζ := by
  rw [(hd.weighted_jacobian hb hK hv hζ hs e he F hF).2, hcharge ζ hζ hs]
  ring

/-- Step 1.4 with the signed charges and the calibration weight. -/
theorem Distributional.PhiStar_jacobian (hcharge : Distributional d c)
    (hd : Sobolev d v) (hb : BallFacts) (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (e : Space) (he : ‖e‖ = 1) {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    (∫ x, PhiStar m k (d.u e x) * fderiv ℝ ζ x (current d x)) =
      -(4*π)*keff m k*c.eval ζ := by
  rw [hcharge.weighted_jacobian hd hb hK hv hζ hs e he _ (PhiStar_continuousOn hm hk),
    PhiStar_integral hm hk, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end Global

end Nematic
