-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Definitions

@[expose] public section

namespace Nematic

theorem of_pointwise_coercivity
    (K₁ K₂ K₃ K24 S T Δ_sq B_sq : ℝ)
    (hΔ : 0 ≤ Δ_sq) (hB : 0 ≤ B_sq) :
    let k_pw := min (2 * K₁ - K24) (min (2 * K₂ - K24) (min K24 K₃))
    ((2 * K₁ - K24) / 4) * S ^ 2 + ((2 * K₂ - K24) / 4) * T ^ 2 +
      (K24 / 2) * Δ_sq + (K₃ / 2) * B_sq ≥
      (k_pw / 2) * (S ^ 2 / 2 + T ^ 2 / 2 + Δ_sq + B_sq) := by
  intro k_pw
  have h1 : k_pw ≤ 2 * K₁ - K24 := min_le_left _ _
  have h2 : k_pw ≤ 2 * K₂ - K24 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h3 : k_pw ≤ K24 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have h4 : k_pw ≤ K₃ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have t1 : (k_pw / 4) * S ^ 2 ≤ ((2 * K₁ - K24) / 4) * S ^ 2 := by nlinarith [sq_nonneg S]
  have t2 : (k_pw / 4) * T ^ 2 ≤ ((2 * K₂ - K24) / 4) * T ^ 2 := by nlinarith [sq_nonneg T]
  have t3 : (k_pw / 2) * Δ_sq ≤ (K24 / 2) * Δ_sq := by nlinarith
  have t4 : (k_pw / 2) * B_sq ≤ (K₃ / 2) * B_sq := by nlinarith
  linarith

theorem freedericksz_strong_and_weak_energy_floor
    (E_F k_eff lam1 χ_a H I_nx : ℝ)
    (hInx : 0 ≤ I_nx) (hthresh : χ_a * H ^ 2 < k_eff * lam1)
    (hvar : E_F ≥ (k_eff * lam1 / 2) * I_nx - (χ_a * H ^ 2 / 2) * I_nx) :
    E_F ≥ ((k_eff * lam1 - χ_a * H ^ 2) / 2) * I_nx ∧ 0 ≤ E_F := by
  have h1 : ((k_eff * lam1 - χ_a * H ^ 2) / 2) * I_nx =
      (k_eff * lam1 / 2) * I_nx - (χ_a * H ^ 2 / 2) * I_nx := by ring
  have hnn : 0 ≤ ((k_eff * lam1 - χ_a * H ^ 2) / 2) * I_nx := by nlinarith
  exact ⟨by linarith, by linarith⟩

theorem chiral_derrick_scaling_first_deriv (E₂ E₁ E₀ : ℝ) :
    HasDerivAt (derrickEnergy E₂ E₁ E₀) (-E₂ - 2 * E₁ - 3 * E₀) 1 ∧
    ((-E₂ - 2 * E₁ - 3 * E₀ = 0) →
      E₂ + 3 * E₀ = -2 * E₁ ∧ derrickEnergy E₂ E₁ E₀ 1 = (E₂ - E₀) / 2) := by
  constructor
  · unfold derrickEnergy
    have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(1 ^ 2)⁻¹) 1 := hasDerivAt_inv one_ne_zero
    have h2p : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℕ) * 1 ^ (2 - 1)) 1 := hasDerivAt_pow 2 1
    have h2 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-((2 : ℕ) * 1 ^ (2 - 1)) / (1 ^ 2) ^ 2) 1 :=
      h2p.inv (by norm_num)
    have h3p : HasDerivAt (fun x : ℝ => x ^ 3) ((3 : ℕ) * 1 ^ (3 - 1)) 1 := hasDerivAt_pow 3 1
    have h3 : HasDerivAt (fun x : ℝ => (x ^ 3)⁻¹) (-((3 : ℕ) * 1 ^ (3 - 1)) / (1 ^ 3) ^ 2) 1 :=
      h3p.inv (by norm_num)
    have hcomb := ((h1.const_mul E₂).add (h2.const_mul E₁)).add (h3.const_mul E₀)
    convert hcomb using 1
    norm_num; ring
  · intro hstat
    constructor
    · linarith
    · unfold derrickEnergy; norm_num; linarith

theorem chiral_derrick_scaling_second_deriv (E₂ E₁ E₀ : ℝ) :
    HasDerivAt (derrickEnergyDeriv E₂ E₁ E₀) (2 * E₂ + 6 * E₁ + 12 * E₀) 1 := by
  unfold derrickEnergyDeriv
  have h2p : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℕ) * 1 ^ (2 - 1)) 1 := hasDerivAt_pow 2 1
  have h2 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-((2 : ℕ) * 1 ^ (2 - 1)) / (1 ^ 2) ^ 2) 1 :=
    h2p.inv (by norm_num)
  have h3p : HasDerivAt (fun x : ℝ => x ^ 3) ((3 : ℕ) * 1 ^ (3 - 1)) 1 := hasDerivAt_pow 3 1
  have h3 : HasDerivAt (fun x : ℝ => (x ^ 3)⁻¹) (-((3 : ℕ) * 1 ^ (3 - 1)) / (1 ^ 3) ^ 2) 1 :=
    h3p.inv (by norm_num)
  have h4p : HasDerivAt (fun x : ℝ => x ^ 4) ((4 : ℕ) * 1 ^ (4 - 1)) 1 := hasDerivAt_pow 4 1
  have h4 : HasDerivAt (fun x : ℝ => (x ^ 4)⁻¹) (-((4 : ℕ) * 1 ^ (4 - 1)) / (1 ^ 4) ^ 2) 1 :=
    h4p.inv (by norm_num)
  have hcomb := ((h2.const_mul (-E₂)).sub (h3.const_mul (2 * E₁))).sub (h4.const_mul (3 * E₀))
  convert hcomb using 1
  norm_num; ring

theorem hopfion_radial_stability_iff (E₂ E₁ E₀ : ℝ) (hvir : E₂ + 3 * E₀ = -2 * E₁) :
    (0 ≤ 2 * E₂ + 6 * E₁ + 12 * E₀ ↔ E₂ ≤ 3 * E₀) ∧
    (E₀ = 0 → 0 < E₂ → 2 * E₂ + 6 * E₁ + 12 * E₀ < 0) := by
  have hrew : 2 * E₂ + 6 * E₁ + 12 * E₀ = 3 * E₀ - E₂ := by linarith
  rw [hrew]
  constructor
  · constructor <;> intro h <;> linarith
  · intro h0 h2; linarith

theorem hopfion_degenerate_inflection_third_deriv (E₂ E₁ E₀ : ℝ) :
    HasDerivAt (derrickEnergySecondDeriv E₂ E₁ E₀) (-6 * E₂ - 24 * E₁ - 60 * E₀) 1 ∧
    ((E₂ + 3 * E₀ = -2 * E₁) → (E₂ = 3 * E₀) → (0 < E₂) →
      -6 * E₂ - 24 * E₁ - 60 * E₀ = -2 * E₂ ∧ -6 * E₂ - 24 * E₁ - 60 * E₀ < 0) := by
  constructor
  · unfold derrickEnergySecondDeriv
    have h3p : HasDerivAt (fun x : ℝ => x ^ 3) ((3 : ℕ) * 1 ^ (3 - 1)) 1 := hasDerivAt_pow 3 1
    have h3 : HasDerivAt (fun x : ℝ => (x ^ 3)⁻¹) (-((3 : ℕ) * 1 ^ (3 - 1)) / (1 ^ 3) ^ 2) 1 :=
      h3p.inv (by norm_num)
    have h4p : HasDerivAt (fun x : ℝ => x ^ 4) ((4 : ℕ) * 1 ^ (4 - 1)) 1 := hasDerivAt_pow 4 1
    have h4 : HasDerivAt (fun x : ℝ => (x ^ 4)⁻¹) (-((4 : ℕ) * 1 ^ (4 - 1)) / (1 ^ 4) ^ 2) 1 :=
      h4p.inv (by norm_num)
    have h5p : HasDerivAt (fun x : ℝ => x ^ 5) ((5 : ℕ) * 1 ^ (5 - 1)) 1 := hasDerivAt_pow 5 1
    have h5 : HasDerivAt (fun x : ℝ => (x ^ 5)⁻¹) (-((5 : ℕ) * 1 ^ (5 - 1)) / (1 ^ 5) ^ 2) 1 :=
      h5p.inv (by norm_num)
    have hcomb := ((h3.const_mul (2 * E₂)).add (h4.const_mul (6 * E₁))).add (h5.const_mul (12 * E₀))
    convert hcomb using 1
    norm_num; ring
  · intro hvir hdeg hE2
    constructor <;> linarith

theorem hopfion_energy_lowering_bound (E₂ E₁ E₀ : ℝ)
    (_hE2 : 0 < E₂) (hvir : E₂ + 3 * E₀ = -2 * E₁) :
    (E₂ + E₁ + E₀ < 0 ↔ E₂ < E₀) ∧ (E₂ + E₁ + E₀ < 0 → -E₁ > 2 * E₂) := by
  have hE : E₂ + E₁ + E₀ = (E₂ - E₀) / 2 := by linarith
  rw [hE]
  constructor
  · constructor <;> intro h <;> linarith
  · intro h; linarith

end Nematic
