-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Definitions

@[expose] public section

namespace Nematic

lemma weightW_arg_pos (Kmin K₃ u : ℝ) (hKm : 0 < Kmin) (hK3 : 0 < K₃)
    (hu : u ^ 2 ≤ 1) :
    0 < Kmin * (K₃ + (Kmin - K₃) * u ^ 2) := by
  have h1 : K₃ + (Kmin - K₃) * u ^ 2 = K₃ * (1 - u ^ 2) + Kmin * u ^ 2 := by ring
  rw [h1]
  have h2 : 0 < K₃ * (1 - u ^ 2) + Kmin * u ^ 2 := by
    by_cases hu0 : u ^ 2 = 0
    · rw [hu0]; linarith
    · have hu_pos : 0 < u ^ 2 := lt_of_le_of_ne (sq_nonneg u) (Ne.symm hu0)
      have h1mu : 0 ≤ 1 - u ^ 2 := by linarith
      nlinarith
  exact mul_pos hKm h2

theorem schur_block_nonneg_of_feasible
    (K₁ K₂ K₃ p r sθ A11 A22 B1 A12 A21 B2 : ℝ)
    (hK1 : 0 < K₁) (hK2 : 0 < K₂) (hK3 : 0 < K₃)
    (_hp0 : 0 ≤ p) (_hp_top : p ≤ 2 * min K₁ K₂)
    (hschur : sθ ^ 2 * r ^ 2 ≤ (4 * K₃ / min K₁ K₂) * p * (2 * min K₁ K₂ - p)) :
    (K₁ / 2) * (A11 + A22) ^ 2 + (K₂ / 2) * (A21 - A12) ^ 2 +
      (K₃ / 2) * (B1 ^ 2 + B2 ^ 2) -
      p * (A11 * A22 - A12 * A21) +
      (1 / 2) * sθ * r * (A22 * B1 - A12 * B2) ≥ 0 := by
  set Kmin := min K₁ K₂
  have hKm_pos : 0 < Kmin := lt_min hK1 hK2
  have hKm_le1 : Kmin ≤ K₁ := min_le_left K₁ K₂
  have hKm_le2 : Kmin ≤ K₂ := min_le_right K₁ K₂
  -- Monotonicity of p (2 K - p) / K = 2 p - p² / K in K > 0
  have hmono1 : p * (2 * Kmin - p) / Kmin ≤ p * (2 * K₁ - p) / K₁ := by
    rw [div_le_div_iff₀ hKm_pos hK1]
    nlinarith [sq_nonneg p]
  have hmono2 : p * (2 * Kmin - p) / Kmin ≤ p * (2 * K₂ - p) / K₂ := by
    rw [div_le_div_iff₀ hKm_pos hK2]
    nlinarith [sq_nonneg p]
  have hschur1 : sθ ^ 2 * r ^ 2 ≤ (4 * K₃ / K₁) * p * (2 * K₁ - p) := by
    have hrew : (4 * K₃ / Kmin) * p * (2 * Kmin - p) = 4 * K₃ * (p * (2 * Kmin - p) / Kmin) := by
      field_simp [ne_of_gt hKm_pos]
    have hrew1 : (4 * K₃ / K₁) * p * (2 * K₁ - p) = 4 * K₃ * (p * (2 * K₁ - p) / K₁) := by
      field_simp [ne_of_gt hK1]
    rw [hrew] at hschur
    rw [hrew1]
    nlinarith
  have hschur2 : sθ ^ 2 * r ^ 2 ≤ (4 * K₃ / K₂) * p * (2 * K₂ - p) := by
    have hrew : (4 * K₃ / Kmin) * p * (2 * Kmin - p) = 4 * K₃ * (p * (2 * Kmin - p) / Kmin) := by
      field_simp [ne_of_gt hKm_pos]
    have hrew2 : (4 * K₃ / K₂) * p * (2 * K₂ - p) = 4 * K₃ * (p * (2 * K₂ - p) / K₂) := by
      field_simp [ne_of_gt hK2]
    rw [hrew] at hschur
    rw [hrew2]
    nlinarith
  have hdet1 : 0 ≤ 4 * K₃ * p * (2 * K₁ - p) - K₁ * sθ ^ 2 * r ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hschur1 (le_of_lt hK1)
    have hsimp : K₁ * ((4 * K₃ / K₁) * p * (2 * K₁ - p)) = 4 * K₃ * p * (2 * K₁ - p) := by
      field_simp [ne_of_gt hK1]
    linarith
  have hdet2 : 0 ≤ 4 * K₃ * p * (2 * K₂ - p) - K₂ * sθ ^ 2 * r ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left hschur2 (le_of_lt hK2)
    have hsimp : K₂ * ((4 * K₃ / K₂) * p * (2 * K₂ - p)) = 4 * K₃ * p * (2 * K₂ - p) := by
      field_simp [ne_of_gt hK2]
    linarith
  -- Explicit sum-of-squares decomposition of each 3×3 block
  have hblk1 :
      (K₁ / 2) * (A11 + A22) ^ 2 + (K₃ / 2) * B1 ^ 2 - p * A11 * A22 +
        (1 / 2) * sθ * r * A22 * B1 =
      (1 / (2 * K₁)) * (K₁ * A11 + (K₁ - p) * A22) ^ 2 +
      (K₃ / 2) * (B1 + (sθ * r / (2 * K₃)) * A22) ^ 2 +
      ((4 * K₃ * p * (2 * K₁ - p) - K₁ * sθ ^ 2 * r ^ 2) / (8 * K₁ * K₃)) * A22 ^ 2 := by
    field_simp [ne_of_gt hK1, ne_of_gt hK3]
    ring
  have hblk2 :
      (K₂ / 2) * (A21 - A12) ^ 2 + (K₃ / 2) * B2 ^ 2 + p * A12 * A21 -
        (1 / 2) * sθ * r * A12 * B2 =
      (1 / (2 * K₂)) * (K₂ * A21 - (K₂ - p) * A12) ^ 2 +
      (K₃ / 2) * (B2 - (sθ * r / (2 * K₃)) * A12) ^ 2 +
      ((4 * K₃ * p * (2 * K₂ - p) - K₂ * sθ ^ 2 * r ^ 2) / (8 * K₂ * K₃)) * A12 ^ 2 := by
    field_simp [ne_of_gt hK2, ne_of_gt hK3]
    ring
  have hsplit :
      (K₁ / 2) * (A11 + A22) ^ 2 + (K₂ / 2) * (A21 - A12) ^ 2 +
        (K₃ / 2) * (B1 ^ 2 + B2 ^ 2) -
        p * (A11 * A22 - A12 * A21) +
        (1 / 2) * sθ * r * (A22 * B1 - A12 * B2) =
      ((K₁ / 2) * (A11 + A22) ^ 2 + (K₃ / 2) * B1 ^ 2 - p * A11 * A22 +
        (1 / 2) * sθ * r * A22 * B1) +
      ((K₂ / 2) * (A21 - A12) ^ 2 + (K₃ / 2) * B2 ^ 2 + p * A12 * A21 -
        (1 / 2) * sθ * r * A12 * B2) := by
    ring
  rw [hsplit, hblk1, hblk2]
  positivity

theorem optimal_calibration_saturates_schur
    (Kmin K₃ u : ℝ) (hKm : 0 < Kmin) (hK3 : 0 < K₃) (hu : u ^ 2 ≤ 1) :
    0 ≤ pStar Kmin K₃ u ∧
    pStar Kmin K₃ u ≤ 2 * Kmin ∧
    (1 - u ^ 2) * (rStar Kmin K₃ u) ^ 2 =
      (4 * K₃ / Kmin) * pStar Kmin K₃ u * (2 * Kmin - pStar Kmin K₃ u) := by
  have harg : 0 < Kmin * (K₃ + (Kmin - K₃) * u ^ 2) := weightW_arg_pos Kmin K₃ u hKm hK3 hu
  have hW_pos : 0 < weightW Kmin K₃ u := Real.sqrt_pos.mpr harg
  have hW2 : weightW Kmin K₃ u ^ 2 = Kmin * (K₃ + (Kmin - K₃) * u ^ 2) :=
    Real.sq_sqrt (le_of_lt harg)
  have hbound_sq : (Kmin * u) ^ 2 ≤ weightW Kmin K₃ u ^ 2 := by
    rw [hW2]
    have hdiff : Kmin * (K₃ + (Kmin - K₃) * u ^ 2) - (Kmin * u) ^ 2 =
        Kmin * K₃ * (1 - u ^ 2) := by ring
    have h1mu : 0 ≤ 1 - u ^ 2 := by linarith
    have hnn : 0 ≤ Kmin * K₃ * (1 - u ^ 2) := by positivity
    linarith
  have habs : |Kmin * u| ≤ weightW Kmin K₃ u := by
    nlinarith [sq_abs (Kmin * u), abs_nonneg (Kmin * u)]
  have hle1 : -weightW Kmin K₃ u ≤ Kmin * u := neg_le_of_abs_le habs
  have hle2 : Kmin * u ≤ weightW Kmin K₃ u := le_of_abs_le habs
  refine ⟨?_, ?_, ?_⟩
  · unfold pStar
    have : -1 ≤ Kmin * u / weightW Kmin K₃ u := by
      rw [le_div_iff₀ hW_pos]; linarith
    nlinarith
  · unfold pStar
    have : Kmin * u / weightW Kmin K₃ u ≤ 1 := by
      rw [div_le_iff₀ hW_pos]; linarith
    nlinarith
  · unfold pStar rStar
    field_simp [ne_of_gt hKm, ne_of_gt hW_pos]
    nlinarith [hW2]

theorem optimal_calibration_integrand_identity
    (Kmin K₃ u : ℝ) (hKm : 0 < Kmin) (hK3 : 0 < K₃) (hu : u ^ 2 ≤ 1) :
    2 * u * pStar Kmin K₃ u + (1 - u ^ 2) * rStar Kmin K₃ u =
      2 * Kmin * u + 2 * weightW Kmin K₃ u := by
  have harg : 0 < Kmin * (K₃ + (Kmin - K₃) * u ^ 2) := weightW_arg_pos Kmin K₃ u hKm hK3 hu
  have hW_pos : 0 < weightW Kmin K₃ u := Real.sqrt_pos.mpr harg
  have hW2 : weightW Kmin K₃ u ^ 2 = Kmin * (K₃ + (Kmin - K₃) * u ^ 2) :=
    Real.sq_sqrt (le_of_lt harg)
  unfold pStar rStar
  field_simp [ne_of_gt hW_pos]
  nlinarith [hW2]

end Nematic
