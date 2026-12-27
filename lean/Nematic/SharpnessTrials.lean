-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Minimizers
public import Nematic.FK.HubbardCoexistence.Phys.FreeDomain.Eig

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Real Topology

namespace Nematic.Sharpness

open HubbardCoexistence (IsTest l2Mass dirichletEnergy)
open HubbardCoexistence.Phys.FreeDomain

/-- A compactly supported test on the interior, with zero boundary trace. -/
def testScalar (u : Space → ℝ) : Scalar :=
  ⟨u, fun x i => fderiv ℝ u x (EuclideanSpace.single i 1), fun _ => 0⟩

variable {D : Body} {u : Space → ℝ}

theorem testScalar_H1 (hu : IsTest D.region u) : (testScalar u).H1 D := by
  have hc (v : Space) : Continuous fun x => fderiv ℝ u x v :=
    (test_fderiv_cont hu.1).clm_apply continuous_const
  refine ⟨?_, MemLp.zero', ?_, ?_⟩
  · exact (hu.1.continuous.memLp_of_hasCompactSupport hu.2.1 (μ := volume) (p := 2)).restrict _
  · intro i
    let v : Space := EuclideanSpace.single i 1
    exact ((hc v).memLp_of_hasCompactSupport (hu.2.1.fderiv_apply ℝ v)
      (μ := volume) (p := 2)).restrict _
  intro φ hφ hs i
  let v : Space := EuclideanSpace.single i 1
  have h₁ : Integrable (fun x => fderiv ℝ u x v * φ x) :=
    ((hc v).mul hφ.continuous).integrable_of_hasCompactSupport (hs.mul_left)
  have h₂ : Integrable (fun x => u x * fderiv ℝ φ x v) :=
    Continuous.integrable_of_hasCompactSupport
      (hu.1.continuous.mul ((test_fderiv_cont hφ).clm_apply (continuous_const (y := v))))
      hu.2.1.mul_right
  have h₃ : Integrable (fun x => u x * φ x) :=
    (hu.1.continuous.mul hφ.continuous).integrable_of_hasCompactSupport (hs.mul_left)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    h₁ h₂ h₃ (fun x _ => test_diff hu.1 x) (fun x _ => test_diff hφ x)
  simp only [Body.μ, testScalar, zero_mul, integral_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_add h₂ h₁, hibp, neg_add_cancel]
  intro x hx
  have h : x ∉ tsupport u := fun hx' => hx (hu.2.2 hx')
  simp [image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport ℝ h]

theorem testScalar_mass (hu : IsTest D.region u) : (testScalar u).mass D = l2Mass u := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h : x ∉ tsupport u := fun hx' => hx (hu.2.2 hx')
  simp [testScalar, image_eq_zero_of_notMem_tsupport h]

theorem testScalar_cost (hu : IsTest D.region u) :
    (testScalar u).cost D = dirichletEnergy u := by
  have hp (x : Space) : (testScalar u).grad x = ‖fderiv ℝ u x‖ ^ 2 := by
    obtain ⟨w, hw⟩ := (InnerProductSpace.toDual ℝ Space).surjective (fderiv ℝ u x)
    simp [Scalar.grad, testScalar, ← hw, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_right, EuclideanSpace.real_norm_sq_eq]
  simp only [Scalar.cost, Body.μ, hp, dirichletEnergy]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h : x ∉ tsupport u := fun hx' => hx (hu.2.2 hx')
  simp [fderiv_of_notMem_tsupport ℝ h]

/-- A nonempty open region contains a genuine nonzero test function. -/
theorem exists_test {Ω : Set Space} (ho : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u, IsTest Ω u ∧ u ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x hx
  let φ : ContDiffBump x := ⟨r/4, r/2, by positivity, by linarith⟩
  refine ⟨φ, ⟨φ.contDiff, φ.hasCompactSupport, ?_⟩, ?_⟩
  · rw [φ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show r/2 < r by linarith)).trans hsub
  · intro he
    have hv : φ x = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    exact one_ne_zero (hv.symm.trans (congrFun he x))

private theorem eigSet_nonempty {Ω : Set Space} (ho : IsOpen Ω) (hne : Ω.Nonempty) :
    (eigSet 1 Ω).Nonempty := by
  obtain ⟨v, hv, hv0⟩ := exists_test ho hne
  have hm := l2Mass_pos hv hv0
  refine ⟨dirichletEnergy v / l2Mass v, Submodule.span ℝ {v}, finrank_span_singleton hv0,
    isTest_span (by simpa using hv), ?_⟩
  intro w hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [dirichletEnergy_smul c (test_diff hv.1), l2Mass_smul]
  exact le_of_eq (by field_simp)

/-- Rayleigh quotients arbitrarily close to the first Dirichlet value,
with the scalar weak derivatives and trace used by the director problem. -/
theorem dirichlet_test (ho : IsOpen D.region) (hne : D.region.Nonempty)
    {r : ℝ} (hr : firstDirichlet D.region < r) :
    ∃ f : Scalar, f.H1 D ∧ 0 < f.mass D ∧ (∀ᵐ x ∂D.σ, f.tr x = 0) ∧
      f.cost D < r * f.mass D := by
  obtain ⟨b, ⟨V, hV, ht, he⟩, hb⟩ :=
    exists_lt_of_csInf_lt (eigSet_nonempty ho hne) hr
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero_of_finrank le_rfl hV
  have hv' := ht v hv
  have hm := l2Mass_pos hv' hv0
  refine ⟨testScalar v, testScalar_H1 hv', ?_, Eventually.of_forall fun _ => rfl, ?_⟩
  · rwa [testScalar_mass hv']
  · rw [testScalar_mass hv', testScalar_cost hv']
    exact (he v hv).trans_lt (mul_lt_mul_of_pos_right hb hm)

private theorem robin_nonempty (ho : IsOpen D.region) (hne : D.region.Nonempty) (β : ℝ) :
    {r : ℝ | ∃ f : Scalar, f.H1 D ∧ 0 < f.mass D ∧
      r = (f.cost D + β * f.wall D) / f.mass D}.Nonempty := by
  obtain ⟨u, hu, hu0⟩ := exists_test ho hne
  refine ⟨_, testScalar u, testScalar_H1 hu, ?_, rfl⟩
  rw [testScalar_mass hu]
  exact l2Mass_pos hu hu0

theorem robin_nonneg (D : Body) {β : ℝ} (hb : 0 ≤ β) : 0 ≤ firstRobin D β := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨f, _, hm, rfl⟩
  exact div_nonneg (add_nonneg (f.cost_nonneg D) (mul_nonneg hb (f.wall_nonneg D))) hm.le

/-- Use the tilt argument at a test function's own Rayleigh quotient.
No attainment of the variational infimum is required. -/
theorem trial_instability (hc : Published.Chain D) {K W h : ℝ} (hk : 0 < K)
    {f : Scalar} (hf : f.H1 D) (hm : 0 < f.mass D)
    (strong : Prop) (ht : strong → ∀ᵐ x ∂D.σ, f.tr x = 0)
    (hlt : (f.cost D + W/K * f.wall D) / f.mass D < h/K) :
    ∃ d ∈ weakClass D, (strong → d.strong D) ∧ d.total D K K K K W h < 0 := by
  have hb := (lt_div_iff₀' hk).mp hlt
  have he := tilt_instability K W h _ hk hb strong hc
    ⟨f, hf, hm, ht, (div_mul_cancel₀ _ hm.ne').symm⟩
  obtain ⟨d, hd, hj, hs, hn⟩ := he
  exact ⟨d, ⟨hd, hj⟩, hs, hn⟩

/-- Supercritical directors obtained from the two infima alone. -/
theorem variational_trials (ho : IsOpen D.region) (hne : D.region.Nonempty)
    (hc : Published.Chain D) {K : ℝ} (hk : 0 < K) (W h : ℝ) :
    (K * firstDirichlet D.region < h →
      ∃ d ∈ strongClass D, d.total D K K K K 0 h < 0) ∧
    (K * firstRobin D (W/K) < h →
      ∃ d ∈ weakClass D, d.total D K K K K W h < 0) := by
  constructor
  · intro hh
    obtain ⟨f, hf, hm, ht, he⟩ := dirichlet_test ho hne ((lt_div_iff₀' hk).mpr hh)
    obtain ⟨d, hd, hs, hn⟩ := trial_instability (W := 0) (h := h)
      hc hk hf hm True (fun _ => ht) (by simpa using (div_lt_iff₀ hm).mpr he)
    exact ⟨d, ⟨hd.1, hd.2, hs trivial⟩, hn⟩
  · intro hh
    obtain ⟨_, ⟨f, hf, hm, rfl⟩, he⟩ := exists_lt_of_csInf_lt
      (robin_nonempty ho hne (W/K)) ((lt_div_iff₀' hk).mpr hh)
    obtain ⟨d, hd, _, hn⟩ := trial_instability hc hk hf hm False False.elim he
    exact ⟨d, hd, hn⟩

/-- Quantitative fourth-order error in the squared sine, including both
signs of the tilt. -/
theorem sine_error (z : ℝ) : |Real.sin z ^ 2 - z ^ 2| ≤ z ^ 4 / 3 := by
  have hb : |Real.sin z| ≤ |z| := Real.abs_sin_le_abs
  have hp : |z| - |Real.sin z| ≤ |z| ^ 3 / 6 := by
    rcases (abs_nonneg z).eq_or_lt with h|h
    · simp [abs_eq_zero.mp h.symm]
    have hs : Real.sin |z| ≤ |Real.sin z| := by
      rcases le_total 0 z with hz|hz
      · rw [abs_of_nonneg hz]
        exact le_abs_self _
      · rw [abs_of_nonpos hz, Real.sin_neg]
        exact neg_le_abs _
    linarith [Real.sin_gt_sub_cube h]
  have hsq : Real.sin z ^ 2 ≤ z ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [abs_of_nonpos (sub_nonpos.mpr hsq)]
  calc
    _ = (|z| - |Real.sin z|) * (|z| + |Real.sin z|) := by
      rw [mul_comm, ← sq_sub_sq, sq_abs, sq_abs]; ring
    _ ≤ (|z|^3 / 6) * (2 * |z|) :=
      mul_le_mul hp (by linarith) (by positivity) (by positivity)
    _ = z^4 / 3 := by
      rw [← show |z|^4 = z^4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
      ring

private theorem integral_sine_error (μ : Measure Space) (v : Space → ℝ) (a : ℝ)
    (hs : Integrable (fun x => Real.sin (a * v x) ^ 2) μ)
    (h₂ : Integrable (fun x => v x ^ 2) μ) (h₄ : Integrable (fun x => v x ^ 4) μ) :
    |(∫ x, Real.sin (a * v x) ^ 2 ∂μ) - a^2 * (∫ x, v x ^ 2 ∂μ)| ≤
      (a^4/3) * (∫ x, v x ^ 4 ∂μ) := by
  rw [← integral_const_mul, ← integral_sub hs (h₂.const_mul _), ← Real.norm_eq_abs,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le (h₄.const_mul _)
  filter_upwards with x
  rw [Real.norm_eq_abs, ← mul_pow]
  exact (sine_error _).trans_eq (by ring)

/-- The actual O(a⁴) remainder of Step 3.1. Only this quantitative version
uses fourth moments. The onset results use square integrability alone. -/
theorem tilt_expansion (hc : Published.Chain D) {f : Scalar} (hf : f.H1 D)
    (hvol : Integrable (fun x => f.val x ^ 4) D.μ)
    (hwall : Integrable (fun x => f.tr x ^ 4) D.σ)
    {K W h lam : ℝ} (hk : 0 < K) (hw : 0 ≤ W) (hh : 0 ≤ h)
    (he : f.cost D + W/K * f.wall D = lam * f.mass D) (a : ℝ) :
    |(tilted f a).total D K K K K W h - (a^2/2)*(K*lam-h)*f.mass D| ≤
      a^4/6 * (W * (∫ x, f.tr x ^ 4 ∂D.σ) + h * (∫ x, f.val x ^ 4 ∂D.μ)) := by
  have hs := (hc _ hf a).1
  have hv := integral_sine_error D.μ f.val a hs.1.integrable_sq hf.1.integrable_sq hvol
  have ht := integral_sine_error D.σ f.tr a hs.2.1.integrable_sq hf.2.1.integrable_sq hwall
  have he' := congrArg (K * ·) he
  rw [mul_add, ← mul_assoc K (W/K), mul_div_cancel₀ _ hk.ne'] at he'
  rw [tilt_total]
  have hid : K/2 * (a^2 * f.cost D) + W/2 * (∫ x, Real.sin (a*f.tr x)^2 ∂D.σ) -
      h/2 * (∫ x, Real.sin (a*f.val x)^2 ∂D.μ) - a^2/2 * (K*lam-h) * f.mass D =
      W/2 * ((∫ x, Real.sin (a*f.tr x)^2 ∂D.σ) - a^2 * f.wall D) -
      h/2 * ((∫ x, Real.sin (a*f.val x)^2 ∂D.μ) - a^2 * f.mass D) := by
    linear_combination a^2/2 * he'
  rw [hid]
  apply (abs_sub _ _).trans
  have hW2 : 0 ≤ W/2 := by positivity
  have hh2 : 0 ≤ h/2 := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hW2, abs_of_nonneg hh2]
  exact (add_le_add (mul_le_mul_of_nonneg_left ht hW2)
    (mul_le_mul_of_nonneg_left hv hh2)).trans_eq (by ring)

end Nematic.Sharpness
