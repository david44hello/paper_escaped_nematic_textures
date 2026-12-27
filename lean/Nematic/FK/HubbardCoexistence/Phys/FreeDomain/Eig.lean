-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified for this work by extracting declarations and adapting imports and module names.
module

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Nematic.FK.HubbardCoexistence.Defs.More

/-! # Test functions and Dirichlet eigenvalues: scaling, positivity, the ball constant -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.FreeDomain

open scoped BigOperators ContDiff Pointwise
open _root_.MeasureTheory

variable {d : ℕ}

/-! ### Test functions -/

theorem isTest_zero (Ω : Set (Space d)) : IsTest Ω (0 : Space d → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩

theorem isTest_add {Ω : Set (Space d)} {u v : Space d → ℝ} (hu : IsTest Ω u) (hv : IsTest Ω v) :
    IsTest Ω (u + v) :=
  ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, (tsupport_add u v).trans (Set.union_subset hu.2.2 hv.2.2)⟩

theorem isTest_smul {Ω : Set (Space d)} {u : Space d → ℝ} (c : ℝ) (hu : IsTest Ω u) :
    IsTest Ω (c • u) := by
  refine ⟨hu.1.const_smul c, hu.2.1.smul_left (f := fun _ => c), ?_⟩
  exact (closure_mono (Function.support_const_smul_subset c u)).trans hu.2.2

theorem isTest_span {Ω : Set (Space d)} {s : Set (Space d → ℝ)} (hs : ∀ u ∈ s, IsTest Ω u) :
    ∀ u ∈ Submodule.span ℝ s, IsTest Ω u := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact isTest_zero Ω
  | add x y _ _ hx hy => exact isTest_add hx hy
  | smul c x _ hx => exact isTest_smul c hx

theorem test_diff {u : Space d → ℝ} (h1 : ContDiff ℝ ∞ u) : Differentiable ℝ u :=
  h1.differentiable (by simp)

theorem test_fderiv_cont {u : Space d → ℝ} (h1 : ContDiff ℝ ∞ u) : Continuous (fderiv ℝ u) :=
  h1.continuous_fderiv (by simp)

theorem integrable_sq {u : Space d → ℝ} (h1 : ContDiff ℝ ∞ u) (h2 : HasCompactSupport u) :
    Integrable fun x => u x ^ 2 := by
  have hc : HasCompactSupport fun x => u x ^ 2 :=
    h2.mono fun x hx => by
      simp only [Function.mem_support] at hx ⊢
      intro h; exact hx (by simp [h])
  exact Continuous.integrable_of_hasCompactSupport (h1.continuous.pow 2) hc

theorem integrable_energy {u : Space d → ℝ} (h1 : ContDiff ℝ ∞ u) (h2 : HasCompactSupport u) :
    Integrable fun x => ‖fderiv ℝ u x‖ ^ 2 := by
  have hc : HasCompactSupport fun x => ‖fderiv ℝ u x‖ ^ 2 :=
    (h2.fderiv ℝ).mono fun x hx => by
      simp only [Function.mem_support] at hx ⊢
      intro h; exact hx (by simp [h])
  exact Continuous.integrable_of_hasCompactSupport ((test_fderiv_cont h1).norm.pow 2) hc

theorem dirichletEnergy_nonneg (u : Space d → ℝ) : 0 ≤ dirichletEnergy u :=
  integral_nonneg fun _ => by positivity

theorem l2Mass_pos {Ω : Set (Space d)} {u : Space d → ℝ} (hu : IsTest Ω u) (h0 : u ≠ 0) :
    0 < l2Mass u := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact (hu.1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hu.2.1.comp_left (g := fun t : ℝ => t ^ 2) (by simp)) (fun y => sq_nonneg _)
    (x := x) (pow_ne_zero 2 hx)

/-! ### The min-max set -/

/-- The set of admissible bounds in the min-max principle. -/
def eigSet (k : ℕ) (Ω : Set (Space d)) : Set ℝ :=
  {μ : ℝ | ∃ W : Submodule ℝ (Space d → ℝ), Module.finrank ℝ W = k ∧
    (∀ u ∈ W, IsTest Ω u) ∧ ∀ u ∈ W, dirichletEnergy u ≤ μ * l2Mass u}

theorem exists_ne_zero_of_finrank {k : ℕ} (hk : 1 ≤ k) {W : Submodule ℝ (Space d → ℝ)}
    (hW : Module.finrank ℝ W = k) : ∃ u ∈ W, u ≠ 0 := by
  have : 0 < Module.finrank ℝ W := by omega
  have := Module.finite_of_finrank_pos this
  have := Module.finrank_pos_iff_exists_ne_zero.1 ‹0 < Module.finrank ℝ W›
  obtain ⟨⟨u, hu⟩, h0⟩ := this
  exact ⟨u, hu, fun h => h0 (Subtype.ext h)⟩

/-- A Poincaré-type inequality on `Ω` bounds the min-max set below. -/
theorem eigSet_lower {k : ℕ} (hk : 1 ≤ k) {Ω : Set (Space d)} {c : ℝ}
    (hc : ∀ u, IsTest Ω u → c * l2Mass u ≤ dirichletEnergy u) : ∀ μ ∈ eigSet k Ω, c ≤ μ := by
  rintro μ ⟨W, hW, hT, hE⟩
  obtain ⟨u, hu, h0⟩ := exists_ne_zero_of_finrank hk hW
  exact le_of_mul_le_mul_right ((hc u (hT u hu)).trans (hE u hu)) (l2Mass_pos (hT u hu) h0)

theorem eigSet_bddBelow {k : ℕ} (hk : 1 ≤ k) (Ω : Set (Space d)) : BddBelow (eigSet k Ω) :=
  ⟨0, fun μ hμ => eigSet_lower hk (fun u _ => by simpa using dirichletEnergy_nonneg u) μ hμ⟩

theorem dirichletEig_nonneg {k : ℕ} (hk : 1 ≤ k) (Ω : Set (Space d)) : 0 ≤ dirichletEig k Ω :=
  Real.sInf_nonneg fun μ hμ =>
    eigSet_lower hk (fun u _ => by simpa using dirichletEnergy_nonneg u) μ hμ

theorem dirichletEnergy_smul (c : ℝ) {u : Space d → ℝ} (hu : Differentiable ℝ u) :
    dirichletEnergy (c • u) = c ^ 2 * dirichletEnergy u := by
  unfold dirichletEnergy
  rw [← integral_const_mul]
  congr 1; ext x
  rw [fderiv_const_smul (hu x), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem l2Mass_smul (c : ℝ) (u : Space d → ℝ) : l2Mass (c • u) = c ^ 2 * l2Mass u := by
  unfold l2Mass
  rw [← integral_const_mul]
  congr 1; ext x
  simp [mul_pow]

/-- The first eigenvalue is a lower bound for the Rayleigh quotient of every test function. -/
theorem eig_one_mul_le {Ω : Set (Space d)} {u : Space d → ℝ} (hu : IsTest Ω u) :
    dirichletEig 1 Ω * l2Mass u ≤ dirichletEnergy u := by
  by_cases h0 : u = 0
  · subst h0
    simpa [l2Mass] using dirichletEnergy_nonneg (0 : Space d → ℝ)
  have hm := l2Mass_pos hu h0
  rw [← le_div_iff₀ hm]
  refine csInf_le (eigSet_bddBelow le_rfl Ω) ⟨Submodule.span ℝ {u}, finrank_span_singleton h0, ?_, ?_⟩
  · exact isTest_span (by simpa using hu)
  · intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [dirichletEnergy_smul c (test_diff hu.1), l2Mass_smul]
    refine le_of_eq ?_
    field_simp

/-! ### Scaling -/

theorem l2Mass_scale {c : ℝ} (hc : 0 < c) (u : Space d → ℝ) :
    l2Mass (fun x => u (c • x)) = (c ^ d)⁻¹ * l2Mass u := by
  unfold l2Mass
  have := Measure.integral_comp_smul (volume : Measure (Space d)) (fun x => u x ^ 2) c
  rw [this, finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul]

theorem dirichletEnergy_scale {c : ℝ} (hc : 0 < c) (u : Space d → ℝ) :
    dirichletEnergy (fun x => u (c • x)) = c ^ 2 * ((c ^ d)⁻¹ * dirichletEnergy u) := by
  unfold dirichletEnergy
  have := Measure.integral_comp_smul (volume : Measure (Space d)) (fun x => ‖fderiv ℝ u x‖ ^ 2) c
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity : (0:ℝ) < (c ^ d)⁻¹), smul_eq_mul] at this
  rw [← this, ← integral_const_mul]
  congr 1; ext x
  rw [fderiv_comp_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-! ### Positivity -/

/-! ### Volumes and the scalar minimum -/

theorem volume_ball_toReal (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : Space d) r)).toReal =
      r ^ d * (volume (Metric.ball (0 : Space d) 1)).toReal := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Measure.addHaar_ball _ _ hr, ENNReal.toReal_mul, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity)]

theorem volume_unit_ball_pos : 0 < (volume (Metric.ball (0 : Space d) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- Any bounded open set with positive volume has the volume of a ball. -/
theorem exists_ball_volume (hd : 1 ≤ d) {Ω : Set (Space d)} (h0 : volume Ω ≠ 0) (h1 : volume Ω ≠ ⊤) :
    ∃ r : ℝ, 0 < r ∧ volume (Metric.ball (0 : Space d) r) = volume Ω := by
  have hκ := volume_unit_ball_pos (d := d)
  set κ := (volume (Metric.ball (0 : Space d) 1)).toReal
  have hV : 0 < (volume Ω).toReal := ENNReal.toReal_pos h0 h1
  set V := (volume Ω).toReal
  have hr : 0 < (V / κ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨_, hr, ?_⟩
  rw [← ENNReal.toReal_eq_toReal_iff' measure_ball_lt_top.ne h1, volume_ball_toReal hd hr.le,
    Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  change V / κ * κ = V
  field_simp

end HubbardCoexistence.Phys.FreeDomain
