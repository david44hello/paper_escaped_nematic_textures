-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Field

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

private lemma energy_deriv_near (A B C : ℝ) :
    deriv (derrickEnergy A B C) =ᶠ[𝓝 1] derrickEnergyDeriv A B C := by
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
  have hn : t ≠ 0 := ne_of_gt ht
  have v := (((hasDerivAt_inv hn).const_mul A).add
    (((hasDerivAt_pow 2 t).inv (pow_ne_zero _ hn)).const_mul B)).add
    (((hasDerivAt_pow 3 t).inv (pow_ne_zero _ hn)).const_mul C)
  change deriv (fun x => A * x⁻¹ + B * (x^2)⁻¹ + C * (x^3)⁻¹) t = _
  refine v.deriv.trans ?_
  unfold derrickEnergyDeriv
  norm_num
  field_simp
  ring

private lemma energy_second_near (A B C : ℝ) :
    deriv (derrickEnergyDeriv A B C) =ᶠ[𝓝 1] derrickEnergySecondDeriv A B C := by
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
  have hn : t ≠ 0 := ne_of_gt ht
  have v := ((((hasDerivAt_pow 2 t).inv (pow_ne_zero _ hn)).const_mul (-A)).sub
    (((hasDerivAt_pow 3 t).inv (pow_ne_zero _ hn)).const_mul (2*B))).sub
    (((hasDerivAt_pow 4 t).inv (pow_ne_zero _ hn)).const_mul (3*C))
  change deriv (fun x => -A * (x^2)⁻¹ - 2*B * (x^3)⁻¹ - 3*C * (x^4)⁻¹) t = _
  refine v.deriv.trans ?_
  unfold derrickEnergySecondDeriv
  norm_num
  field_simp
  ring

theorem energy_factor (A B C t : ℝ) (ht : 0 < t) (hv : A + 3*C = -2*B) :
    derrickEnergy A B C t - derrickEnergy A B C 1 =
    (t-1)^2 * ((C-A)*t+2*C) / (2*t^3) := by
  rw [show B = -(A + 3*C)/2 by linarith]
  unfold derrickEnergy
  field_simp
  ring

/-- At the cubic endpoint even a one-sided increase in dilation lowers the energy.
Below the endpoint the stationary dilation is a strict local minimum. -/
theorem stability_sign (A B C : ℝ) (hv : A + 3*C = -2*B) (hA : 0 < A) :
    (3*C ≤ A → ∀ t > (1:ℝ), derrickEnergy A B C t < derrickEnergy A B C 1) ∧
    (A < 3*C → ∀ᶠ t in 𝓝[≠] (1:ℝ), derrickEnergy A B C 1 < derrickEnergy A B C t) := by
  constructor
  · intro h t ht
    have ht0 : 0 < t := by linarith
    apply sub_neg.mp
    rw [energy_factor _ _ _ _ ht0 hv]
    have hf : (C-A)*t+2*C < 0 := by
      nlinarith [mul_neg_of_neg_of_pos (show C-A < 0 by linarith) (sub_pos.mpr ht)]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.ne')) hf) (by positivity)
  · intro h
    have hc : Continuous (fun t : ℝ => (C-A)*t+2*C) := by fun_prop
    have hp : ∀ᶠ t in 𝓝 (1:ℝ), 0 < (C-A)*t+2*C :=
      hc.continuousAt.eventually (lt_mem_nhds (by change 0 < (C-A)*1+2*C; linarith))
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds,
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ t in 𝓝 (1:ℝ), 0 < t).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hf ht hne
    apply sub_pos.mp
    rw [energy_factor _ _ _ _ ht hv]
    exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hf) (by positivity)

/-- The virial and all three actual derivatives of any energy agreeing with the
dilation formula near one. The stationary point is not assumed to minimize. -/
theorem virial (A B C : ℝ) (F : ℝ → ℝ) (hA : 0 < A) (hC : 0 ≤ C)
    (he : F =ᶠ[𝓝 1] derrickEnergy A B C) (hs : HasDerivAt F 0 1) :
    A + 3*C = -2*B ∧ F 1 = (A-C)/2 ∧ B < 0 ∧
    deriv (deriv F) 1 = 3*C - A ∧
    (0 ≤ deriv (deriv F) 1 ↔ A ≤ 3*C) ∧
    (A ≤ 3*C ↔ A ≤ |B|) ∧ (A ≤ 3*C ↔ F 1 ≤ C) ∧
    (A = 3*C → deriv (deriv (deriv F)) 1 = -2*A ∧ -2*A < 0) ∧
    (F 1 < 0 → A < C ∧ 2*A < |B|) := by
  obtain ⟨hd, hstep⟩ := chiral_derrick_scaling_first_deriv A B C
  have hzero := hd.unique (hs.congr_of_eventuallyEq he.symm)
  obtain ⟨hv, hF⟩ := hstep hzero
  have hneg : B < 0 := by linarith
  have hdd := he.deriv.trans (energy_deriv_near A B C)
  have h2 : deriv (deriv F) 1 = 3*C - A := by
    rw [hdd.deriv_eq, (chiral_derrick_scaling_second_deriv A B C).deriv]
    linarith
  have hddd := hdd.deriv.trans (energy_second_near A B C)
  rw [he.eq_of_nhds, hF, h2, abs_of_neg hneg]
  refine ⟨hv, rfl, hneg, rfl, sub_nonneg, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro <;> linarith
  · constructor <;> intro <;> linarith
  · intro heq
    obtain ⟨d, r⟩ := hopfion_degenerate_inflection_third_deriv A B C
    rw [hddd.deriv_eq, d.deriv]
    exact ⟨(r hv heq hA).1, by linarith⟩
  · intro
    constructor <;> linarith

/-- A nonzero stationary example at the cubic endpoint. -/
theorem virial_example : HasDerivAt (derrickEnergy 3 (-3) 1) 0 1 ∧
    ∀ t > (1:ℝ), derrickEnergy 3 (-3) 1 t < derrickEnergy 3 (-3) 1 1 := by
  constructor
  · convert (chiral_derrick_scaling_first_deriv 3 (-3) 1).1 using 1
    norm_num
  · exact (stability_sign _ _ _ (by norm_num) (by norm_num)).1 (by norm_num)

end Nematic
