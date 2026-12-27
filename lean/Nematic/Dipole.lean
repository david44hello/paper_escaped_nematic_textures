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

theorem bloch_bogomolnyi_lower_bound
    (K₂ K₃ θdot θ : ℝ) (hK2 : 0 < K₂) (hK3 : 0 < K₃) :
    K₂ * θdot ^ 2 + (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * Real.sin θ ^ 2 ≥
      2 * |θdot| * |Real.sin θ| * Real.sqrt (K₂ * (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2)) := by
  have hA : 0 ≤ K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2 := by positivity
  have hrad : 0 ≤ K₂ * (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) := by positivity
  have hsq :
      (Real.sqrt K₂ * |θdot| -
        Real.sqrt (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |Real.sin θ|) ^ 2 ≥ 0 :=
    sq_nonneg _
  have hmul : Real.sqrt K₂ * Real.sqrt (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) =
      Real.sqrt (K₂ * (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2)) := by
    rw [← Real.sqrt_mul (le_of_lt hK2)]
  have h1 : Real.sqrt K₂ ^ 2 = K₂ := Real.sq_sqrt (le_of_lt hK2)
  have h2 : Real.sqrt (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) ^ 2 =
      K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2 := Real.sq_sqrt hA
  have h3 : |θdot| ^ 2 = θdot ^ 2 := sq_abs θdot
  have h4 : |Real.sin θ| ^ 2 = Real.sin θ ^ 2 := sq_abs (Real.sin θ)
  have hexp :
      (Real.sqrt K₂ * |θdot| -
        Real.sqrt (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |Real.sin θ|) ^ 2 =
      K₂ * θdot ^ 2 + (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * Real.sin θ ^ 2 -
      2 * |θdot| * |Real.sin θ| * Real.sqrt (K₂ * (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2)) := by
    have ha : (Real.sqrt K₂ * |θdot|) ^ 2 = K₂ * θdot ^ 2 := by rw [mul_pow, h1, h3]
    have hb : (Real.sqrt (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |Real.sin θ|) ^ 2 =
        (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * Real.sin θ ^ 2 := by rw [mul_pow, h2, h4]
    have hc : 2 * (Real.sqrt K₂ * |θdot|) *
        (Real.sqrt (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |Real.sin θ|) =
        2 * |θdot| * |Real.sin θ| * Real.sqrt (K₂ * (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2)) := by
      calc 2 * (Real.sqrt K₂ * |θdot|) *
            (Real.sqrt (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |Real.sin θ|)
          = 2 * |θdot| * |Real.sin θ| *
            (Real.sqrt K₂ * Real.sqrt (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2)) := by ring
        _ = 2 * |θdot| * |Real.sin θ| *
            Real.sqrt (K₂ * (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2)) := by rw [hmul]
    linarith [show (Real.sqrt K₂ * |θdot| -
        Real.sqrt (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |Real.sin θ|) ^ 2 =
        (Real.sqrt K₂ * |θdot|) ^ 2 +
        (Real.sqrt (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |Real.sin θ|) ^ 2 -
        2 * (Real.sqrt K₂ * |θdot|) *
        (Real.sqrt (K₂ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |Real.sin θ|) by ring]
  linarith

theorem neel_bogomolnyi_lower_bound
    (K₁ K₃ θdot θ : ℝ) (hK1 : 0 < K₁) (hK3 : 0 < K₃) :
    (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * θdot ^ 2 + K₁ * Real.sin θ ^ 2 ≥
      2 * |θdot| * |Real.sin θ| * Real.sqrt (K₁ * (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2)) := by
  have hA : 0 ≤ K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2 := by positivity
  have hsq :
      (Real.sqrt (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |θdot| -
        Real.sqrt K₁ * |Real.sin θ|) ^ 2 ≥ 0 :=
    sq_nonneg _
  have hmul : Real.sqrt K₁ * Real.sqrt (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) =
      Real.sqrt (K₁ * (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2)) := by
    rw [← Real.sqrt_mul (le_of_lt hK1)]
  have h1 : Real.sqrt K₁ ^ 2 = K₁ := Real.sq_sqrt (le_of_lt hK1)
  have h2 : Real.sqrt (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) ^ 2 =
      K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2 := Real.sq_sqrt hA
  have h3 : |θdot| ^ 2 = θdot ^ 2 := sq_abs θdot
  have h4 : |Real.sin θ| ^ 2 = Real.sin θ ^ 2 := sq_abs (Real.sin θ)
  have hexp :
      (Real.sqrt (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |θdot| -
        Real.sqrt K₁ * |Real.sin θ|) ^ 2 =
      (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * θdot ^ 2 + K₁ * Real.sin θ ^ 2 -
      2 * |θdot| * |Real.sin θ| * Real.sqrt (K₁ * (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2)) := by
    have ha : (Real.sqrt (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |θdot|) ^ 2 =
        (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * θdot ^ 2 := by rw [mul_pow, h2, h3]
    have hb : (Real.sqrt K₁ * |Real.sin θ|) ^ 2 = K₁ * Real.sin θ ^ 2 := by rw [mul_pow, h1, h4]
    have hc : 2 * (Real.sqrt (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |θdot|) *
        (Real.sqrt K₁ * |Real.sin θ|) =
        2 * |θdot| * |Real.sin θ| * Real.sqrt (K₁ * (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2)) := by
      calc 2 * (Real.sqrt (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |θdot|) *
            (Real.sqrt K₁ * |Real.sin θ|)
          = 2 * |θdot| * |Real.sin θ| *
            (Real.sqrt K₁ * Real.sqrt (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2)) := by ring
        _ = 2 * |θdot| * |Real.sin θ| *
            Real.sqrt (K₁ * (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2)) := by rw [hmul]
    linarith [show (Real.sqrt (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |θdot| -
        Real.sqrt K₁ * |Real.sin θ|) ^ 2 =
        (Real.sqrt (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |θdot|) ^ 2 +
        (Real.sqrt K₁ * |Real.sin θ|) ^ 2 -
        2 * (Real.sqrt (K₁ * Real.cos θ ^ 2 + K₃ * Real.sin θ ^ 2) * |θdot|) *
        (Real.sqrt K₁ * |Real.sin θ|) by ring]
  linarith

theorem isotropic_calibration_amgm_bound
    (Kmin K₃ K24 P R u : ℝ) (hKm : 0 < Kmin) (hK3 : 0 < K₃)
    (hP : 0 < P) (hR : 0 < R) (hu : u ^ 2 ≤ 1) :
    (Kmin / 2) * (P / R) + ((K₃ + (Kmin - K₃) * u ^ 2) / 2) * (R / P) + (Kmin - K24) * u ≥
      weightW Kmin K₃ u + (Kmin - K24) * u := by
  have harg : 0 < Kmin * (K₃ + (Kmin - K₃) * u ^ 2) := weightW_arg_pos Kmin K₃ u hKm hK3 hu
  have hC : 0 < K₃ + (Kmin - K₃) * u ^ 2 := by
    have : 0 < Kmin * (K₃ + (Kmin - K₃) * u ^ 2) := harg
    nlinarith
  have hsq : (Real.sqrt (Kmin * (P / R)) - Real.sqrt ((K₃ + (Kmin - K₃) * u ^ 2) * (R / P))) ^ 2 ≥ 0 :=
    sq_nonneg _
  have h1 : Real.sqrt (Kmin * (P / R)) ^ 2 = Kmin * (P / R) := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt ((K₃ + (Kmin - K₃) * u ^ 2) * (R / P)) ^ 2 =
      (K₃ + (Kmin - K₃) * u ^ 2) * (R / P) := Real.sq_sqrt (by positivity)
  have hprod : Real.sqrt (Kmin * (P / R)) * Real.sqrt ((K₃ + (Kmin - K₃) * u ^ 2) * (R / P)) =
      weightW Kmin K₃ u := by
    unfold weightW
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [ne_of_gt hP, ne_of_gt hR]
  nlinarith [hsq, h1, h2, hprod]

theorem isotropic_calibration_optimal_lambda
    (Kmin K₃ u lam : ℝ) (hKm : 0 < Kmin) (_hK3 : 0 < K₃) (hu : u ^ 2 ≤ 1) :
    min Kmin (Real.sqrt (Kmin * K₃)) ≤ weightW Kmin K₃ u ∧
    min (2 * Kmin - lam) lam ≤ Kmin := by
  constructor
  · unfold weightW
    have hu0 : 0 ≤ u ^ 2 := sq_nonneg u
    have h1mu : 0 ≤ 1 - u ^ 2 := by linarith
    by_cases hcmp : Kmin ≤ K₃
    · apply le_trans (min_le_left _ _)
      have hdiff : Kmin * (K₃ + (Kmin - K₃) * u ^ 2) - Kmin * Kmin =
          Kmin * (K₃ - Kmin) * (1 - u ^ 2) := by ring
      have hnn : 0 ≤ Kmin * (K₃ - Kmin) * (1 - u ^ 2) := by
        have : 0 ≤ K₃ - Kmin := by linarith
        positivity
      have hsq : Kmin * Kmin ≤ Kmin * (K₃ + (Kmin - K₃) * u ^ 2) := by linarith
      calc Kmin = Real.sqrt (Kmin * Kmin) := (Real.sqrt_mul_self (le_of_lt hKm)).symm
        _ ≤ Real.sqrt (Kmin * (K₃ + (Kmin - K₃) * u ^ 2)) := Real.sqrt_le_sqrt hsq
    · push Not at hcmp
      apply le_trans (min_le_right _ _)
      apply Real.sqrt_le_sqrt
      have hdiff : Kmin * (K₃ + (Kmin - K₃) * u ^ 2) - Kmin * K₃ =
          Kmin * (Kmin - K₃) * u ^ 2 := by ring
      have hnn : 0 ≤ Kmin * (Kmin - K₃) * u ^ 2 := by
        have : 0 ≤ Kmin - K₃ := by linarith
        positivity
      linarith
  · by_cases hlam : lam ≤ Kmin
    · exact le_trans (min_le_right _ _) hlam
    · apply le_trans (min_le_left _ _)
      linarith

end Nematic
