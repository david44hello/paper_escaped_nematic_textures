-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Virial

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

theorem scale_integral (f : EuclideanSpace ℝ (Fin 3) → ℝ) (a : ℝ) (ha : 0 < a) (k : ℕ) :
    (∫ x, a^k * f (a • x)) = (a^k / a^3) * ∫ x, f x := by
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg]
  · rw [finrank_euclideanSpace_fin, smul_eq_mul]
    rw [div_eq_mul_inv]
    ring
  · linarith

theorem dilation_unstable (A B C : ℝ) (hA : 0 < A) (_hC : 0 ≤ C)
    (h : A + 3*C = -2*B) (hn : 3*C ≤ A) :
    ¬ IsLocalMin (derrickEnergy A B C) 1 := by
  intro hmin
  change ∀ᶠ a in 𝓝 (1 : ℝ), derrickEnergy A B C 1 ≤ derrickEnergy A B C a at hmin
  have hev : ∀ᶠ a in 𝓝[>] (1 : ℝ), derrickEnergy A B C 1 ≤ derrickEnergy A B C a :=
    hmin.filter_mono nhdsWithin_le_nhds
  have hgt : ∀ᶠ a in 𝓝[>] (1 : ℝ), (1 : ℝ) < a := self_mem_nhdsWithin
  obtain ⟨a, ha, hle⟩ := (hgt.and hev).exists
  exact (not_lt_of_ge hle) ((stability_sign A B C h hA).1 hn a ha)

end Nematic
