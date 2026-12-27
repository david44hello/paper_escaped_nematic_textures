-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Definitions

@[expose] public section

namespace Nematic

theorem el_schur_complement_dissipation
    (α₁ α₄ α₅ α₆ γ₁ γ₂ D11 D22 D33 D12 d1 d2 N1 N2 : ℝ)
    (hγ1 : γ₁ ≠ 0) (hincomp : D11 + D22 + D33 = 0) :
    let h1 := γ₁ * N1 + γ₂ * d1
    let h2 := γ₁ * N2 + γ₂ * d2
    let η_M3 := α₄ / 2
    let η_ext := (α₁ + (3 / 2) * α₄ + α₅ + α₆) / 3
    let η_bf := (2 * α₄ + α₅ + α₆ - γ₂ ^ 2 / γ₁) / 4
    let D_sq := D11 ^ 2 + D22 ^ 2 + D33 ^ 2 + 2 * D12 ^ 2 + 2 * d1 ^ 2 + 2 * d2 ^ 2
    let Dn_sq := d1 ^ 2 + d2 ^ 2 + D33 ^ 2
    α₁ * D33 ^ 2 + α₄ * D_sq + (α₅ + α₆) * Dn_sq +
      2 * γ₂ * (N1 * d1 + N2 * d2) + γ₁ * (N1 ^ 2 + N2 ^ 2) =
    (1 / γ₁) * (h1 ^ 2 + h2 ^ 2) +
    2 * η_M3 * ((D11 - D22) ^ 2 / 2 + 2 * D12 ^ 2) +
    3 * η_ext * D33 ^ 2 +
    4 * η_bf * (d1 ^ 2 + d2 ^ 2) := by
  intro h1 h2 η_M3 η_ext η_bf D_sq Dn_sq
  have hD33 : D33 = -(D11 + D22) := by linarith
  dsimp [h1, h2, η_M3, η_ext, η_bf, D_sq, Dn_sq]
  rw [hD33]
  field_simp [hγ1]
  ring

theorem miesowicz_parodi_backflow_identity
    (α₂ α₃ α₄ α₅ α₆ : ℝ) (hγ1 : α₃ - α₂ ≠ 0) (hparodi : α₆ - α₅ = α₂ + α₃) :
    let γ₁ := α₃ - α₂
    let γ₂ := α₂ + α₃
    let η_M1 := (α₃ + α₄ + α₆) / 2
    let η_M2 := (-α₂ + α₄ + α₅) / 2
    let η_bf := (2 * α₄ + α₅ + α₆ - γ₂ ^ 2 / γ₁) / 4
    η_bf = η_M1 - α₃ ^ 2 / γ₁ ∧ η_bf = η_M2 - α₂ ^ 2 / γ₁ := by
  intro γ₁ γ₂ η_M1 η_M2 η_bf
  have hα6 : α₆ = α₅ + α₂ + α₃ := by linarith
  constructor <;> (dsimp [γ₁, γ₂, η_M1, η_M2, η_bf]; rw [hα6]; field_simp [hγ1]; ring)

theorem el_dissipation_isotropic_floor
    (γ₁ η_M3 η_ext η_bf h_sq D11 D22 D33 D12 d1 d2 : ℝ)
    (hincomp : D11 + D22 + D33 = 0) :
    let η_perp := min η_M3 η_bf
    let η_min := min η_perp η_ext
    let D_sq := D11 ^ 2 + D22 ^ 2 + D33 ^ 2 + 2 * D12 ^ 2 + 2 * d1 ^ 2 + 2 * d2 ^ 2
    (1 / γ₁) * h_sq + 2 * η_M3 * ((D11 - D22) ^ 2 / 2 + 2 * D12 ^ 2) +
      3 * η_ext * D33 ^ 2 + 4 * η_bf * (d1 ^ 2 + d2 ^ 2) ≥
    (1 / γ₁) * h_sq + 2 * η_min * D_sq := by
  intro η_perp η_min D_sq
  have hD_decomp : 2 * D_sq = 2 * ((D11 - D22) ^ 2 / 2 + 2 * D12 ^ 2) +
      3 * D33 ^ 2 + 4 * (d1 ^ 2 + d2 ^ 2) := by
    have hD33 : D33 = -(D11 + D22) := by linarith
    dsimp [D_sq]; rw [hD33]; ring
  have hM3 : η_min ≤ η_M3 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hbf : η_min ≤ η_bf := le_trans (min_le_left _ _) (min_le_right _ _)
  have hext : η_min ≤ η_ext := min_le_right _ _
  have t1 : 2 * η_min * ((D11 - D22) ^ 2 / 2 + 2 * D12 ^ 2) ≤
      2 * η_M3 * ((D11 - D22) ^ 2 / 2 + 2 * D12 ^ 2) := by
    nlinarith [sq_nonneg (D11 - D22), sq_nonneg D12]
  have t2 : 3 * η_min * D33 ^ 2 ≤ 3 * η_ext * D33 ^ 2 := by nlinarith [sq_nonneg D33]
  have t3 : 4 * η_min * (d1 ^ 2 + d2 ^ 2) ≤ 4 * η_bf * (d1 ^ 2 + d2 ^ 2) := by
    nlinarith [sq_nonneg d1, sq_nonneg d2]
  have hrew : 2 * η_min * D_sq = η_min * (2 * D_sq) := by ring
  rw [hrew, hD_decomp]
  linarith

theorem active_dissipation_ceiling
    (Φ_avg ζ D33_avg D33_sq_avg η_ext : ℝ)
    (hη : 0 < η_ext) (hbal : Φ_avg = ζ * D33_avg)
    (hfloor : Φ_avg ≥ 3 * η_ext * D33_sq_avg)
    (hcs : D33_avg ^ 2 ≤ D33_sq_avg) :
    Φ_avg ≤ ζ ^ 2 / (3 * η_ext) := by
  have h1 : 3 * η_ext * D33_avg ^ 2 ≤ Φ_avg := by nlinarith
  have h2 : 9 * η_ext ^ 2 * D33_avg ^ 2 ≤ 3 * η_ext * Φ_avg := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 3 * η_ext)
    linarith
  have hsq : 0 ≤ (3 * η_ext * D33_avg - ζ) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ (by linarith : 0 < 3 * η_ext)]
  nlinarith [hbal, h2, hsq]

theorem active_enstrophy_ceiling_high_ext
    (ζ η_perp η_ext a : ℝ) (hperp : 0 < η_perp) (hbranch : 2 * η_perp ≤ η_ext) :
    (ζ / η_perp) * a - 3 * (η_ext / η_perp - 1) * a ^ 2 ≤
      ζ ^ 2 / (12 * η_perp * (η_ext - η_perp)) := by
  have hdiff : 0 < η_ext - η_perp := by linarith
  have hsq : 0 ≤ (3 * (η_ext - η_perp) / η_perp) * (a - ζ / (6 * (η_ext - η_perp))) ^ 2 := by
    positivity
  have hid :
      ζ ^ 2 / (12 * η_perp * (η_ext - η_perp)) -
      ((ζ / η_perp) * a - 3 * (η_ext / η_perp - 1) * a ^ 2) =
      (3 * (η_ext - η_perp) / η_perp) * (a - ζ / (6 * (η_ext - η_perp))) ^ 2 := by
    field_simp [ne_of_gt hperp, ne_of_gt hdiff]
    ring
  linarith

theorem active_enstrophy_ceiling_low_ext
    (ζ η_perp η_ext a : ℝ) (hperp : 0 < η_perp) (hext : 0 < η_ext)
    (hbranch : η_ext < 2 * η_perp) (ha0 : 0 ≤ a) (ha_max : a ≤ |ζ| / (3 * η_ext)) :
    (|ζ| / η_perp) * a - 3 * (η_ext / η_perp - 1) * a ^ 2 ≤
      ζ ^ 2 / (3 * η_ext ^ 2) := by
  set amax := |ζ| / (3 * η_ext)
  have hdiff_nn : 0 ≤ amax - a := by linarith
  have hval_amax :
      (|ζ| / η_perp) * amax - 3 * (η_ext / η_perp - 1) * amax ^ 2 =
      ζ ^ 2 / (3 * η_ext ^ 2) := by
    dsimp [amax]
    have habs2 : |ζ| ^ 2 = ζ ^ 2 := sq_abs ζ
    field_simp [ne_of_gt hperp, ne_of_gt hext]
    nlinarith [habs2]
  have hfactor :
      ((|ζ| / η_perp) * amax - 3 * (η_ext / η_perp - 1) * amax ^ 2) -
      ((|ζ| / η_perp) * a - 3 * (η_ext / η_perp - 1) * a ^ 2) =
      (amax - a) * (|ζ| / η_perp - 3 * (η_ext / η_perp - 1) * (amax + a)) := by
    ring
  have hslope_nn : 0 ≤ |ζ| / η_perp - 3 * (η_ext / η_perp - 1) * (amax + a) := by
    by_cases hcmp : η_perp ≤ η_ext
    · have hcoef : 0 ≤ 3 * (η_ext / η_perp - 1) := by
        have : 1 ≤ η_ext / η_perp := (one_le_div hperp).mpr hcmp
        linarith
      have hsum_le : amax + a ≤ 2 * amax := by linarith
      have hstep : 3 * (η_ext / η_perp - 1) * (amax + a) ≤ 3 * (η_ext / η_perp - 1) * (2 * amax) :=
        mul_le_mul_of_nonneg_left hsum_le hcoef
      have hbound : |ζ| / η_perp - 3 * (η_ext / η_perp - 1) * (2 * amax) =
          (|ζ| / (η_perp * η_ext)) * (2 * η_perp - η_ext) := by
        dsimp [amax]
        field_simp [ne_of_gt hperp, ne_of_gt hext]
        ring
      have hpos_rhs : 0 ≤ (|ζ| / (η_perp * η_ext)) * (2 * η_perp - η_ext) := by
        have : 0 ≤ |ζ| := abs_nonneg ζ
        have : 0 < 2 * η_perp - η_ext := by linarith
        positivity
      linarith
    · push Not at hcmp
      have hcoef : 3 * (η_ext / η_perp - 1) < 0 := by
        have : η_ext / η_perp < 1 := (div_lt_one hperp).mpr hcmp
        linarith
      have hsum_nn : 0 ≤ amax + a := by
        have : 0 ≤ amax := by dsimp [amax]; positivity
        linarith
      have : 0 ≤ |ζ| / η_perp := by positivity
      nlinarith
  have hprod_nn : 0 ≤ (amax - a) * (|ζ| / η_perp - 3 * (η_ext / η_perp - 1) * (amax + a)) :=
    mul_nonneg hdiff_nn hslope_nn
  linarith

theorem active_spontaneous_flow_decay
    (dEdt Φ ζ K c₀ lam1 η_min γ₁ ε H_norm G_norm S_norm D_norm U_norm : ℝ)
    (hK : 0 < K) (hc0 : 0 < c₀) (hlam : 0 < lam1) (hη : 0 < η_min) (hγ : 0 < γ₁)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hH : 0 ≤ H_norm) (hG : 0 ≤ G_norm) (_hS : 0 ≤ S_norm) (hD : 0 ≤ D_norm) (_hU : 0 ≤ U_norm)
    (hbal : dEdt ≤ -Φ + |ζ| * Real.sqrt 2 * S_norm * D_norm)
    (hΦ : Φ ≥ (1 / γ₁) * H_norm ^ 2 + 2 * η_min * D_norm ^ 2)
    (hcoerc : H_norm ≥ K * c₀ * Real.sqrt lam1 * G_norm)
    (hpoinc_n : G_norm ≥ Real.sqrt lam1 * S_norm)
    (hpoinc_u : 2 * D_norm ^ 2 ≥ lam1 * U_norm ^ 2)
    (hzeta : |ζ| = (1 - ε) * (2 * K * c₀ * lam1 * Real.sqrt (η_min / γ₁))) :
    dEdt ≤ -ε * ((K ^ 2 * c₀ ^ 2 * lam1 / γ₁) * G_norm ^ 2 + η_min * lam1 * U_norm ^ 2) ∧
    dEdt ≤ 0 := by
  have hsqlam : Real.sqrt lam1 ^ 2 = lam1 := Real.sq_sqrt (le_of_lt hlam)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_ratio : Real.sqrt (η_min / γ₁) ^ 2 = η_min / γ₁ := Real.sq_sqrt (by positivity)
  have hH_ge_S : H_norm ≥ K * c₀ * lam1 * S_norm := by
    have h1 : K * c₀ * Real.sqrt lam1 * G_norm ≥ K * c₀ * Real.sqrt lam1 * (Real.sqrt lam1 * S_norm) :=
      mul_le_mul_of_nonneg_left hpoinc_n (by positivity)
    have h2 : K * c₀ * Real.sqrt lam1 * (Real.sqrt lam1 * S_norm) = K * c₀ * lam1 * S_norm := by
      calc K * c₀ * Real.sqrt lam1 * (Real.sqrt lam1 * S_norm)
          = K * c₀ * (Real.sqrt lam1 ^ 2) * S_norm := by ring
        _ = K * c₀ * lam1 * S_norm := by rw [hsqlam]
    linarith
  -- AM-GM: 2 √2 √(η_min/γ₁) H_norm D_norm ≤ (1/γ₁) H_norm² + 2 η_min D_norm²
  have hamgm : 2 * Real.sqrt 2 * Real.sqrt (η_min / γ₁) * H_norm * D_norm ≤
      (1 / γ₁) * H_norm ^ 2 + 2 * η_min * D_norm ^ 2 := by
    have hsq : (H_norm / Real.sqrt γ₁ - Real.sqrt (2 * η_min) * D_norm) ^ 2 ≥ 0 := sq_nonneg _
    have hsqγ_pos : 0 < Real.sqrt γ₁ := Real.sqrt_pos.mpr hγ
    have hsqγ : Real.sqrt γ₁ ^ 2 = γ₁ := Real.sq_sqrt (le_of_lt hγ)
    have hsq2η : Real.sqrt (2 * η_min) ^ 2 = 2 * η_min := Real.sq_sqrt (by positivity)
    have hcross : Real.sqrt (2 * η_min) / Real.sqrt γ₁ = Real.sqrt 2 * Real.sqrt (η_min / γ₁) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (le_of_lt hη)]
      ring
    have h1 : (H_norm / Real.sqrt γ₁) ^ 2 = (1 / γ₁) * H_norm ^ 2 := by
      rw [div_pow, hsqγ]; ring
    have h2 : (Real.sqrt (2 * η_min) * D_norm) ^ 2 = 2 * η_min * D_norm ^ 2 := by
      rw [mul_pow, hsq2η]
    have h3 : 2 * (H_norm / Real.sqrt γ₁) * (Real.sqrt (2 * η_min) * D_norm) =
        2 * Real.sqrt 2 * Real.sqrt (η_min / γ₁) * H_norm * D_norm := by
      calc 2 * (H_norm / Real.sqrt γ₁) * (Real.sqrt (2 * η_min) * D_norm)
          = 2 * (Real.sqrt (2 * η_min) / Real.sqrt γ₁) * H_norm * D_norm := by ring
        _ = 2 * (Real.sqrt 2 * Real.sqrt (η_min / γ₁)) * H_norm * D_norm := by rw [hcross]
        _ = 2 * Real.sqrt 2 * Real.sqrt (η_min / γ₁) * H_norm * D_norm := by ring
    have hexp : (H_norm / Real.sqrt γ₁ - Real.sqrt (2 * η_min) * D_norm) ^ 2 =
        (H_norm / Real.sqrt γ₁) ^ 2 -
        2 * (H_norm / Real.sqrt γ₁) * (Real.sqrt (2 * η_min) * D_norm) +
        (Real.sqrt (2 * η_min) * D_norm) ^ 2 := by ring
    linarith
  have hact_le : |ζ| * Real.sqrt 2 * S_norm * D_norm ≤
      (1 - ε) * ((1 / γ₁) * H_norm ^ 2 + 2 * η_min * D_norm ^ 2) := by
    rw [hzeta]
    have hstep1 :
        (1 - ε) * (2 * K * c₀ * lam1 * Real.sqrt (η_min / γ₁)) * Real.sqrt 2 * S_norm * D_norm =
        (1 - ε) * (2 * Real.sqrt 2 * Real.sqrt (η_min / γ₁) * (K * c₀ * lam1 * S_norm) * D_norm) := by
      ring
    rw [hstep1]
    have hfac_nn : 0 ≤ (1 - ε) * (2 * Real.sqrt 2 * Real.sqrt (η_min / γ₁) * D_norm) := by positivity
    have hmul1 : (1 - ε) * (2 * Real.sqrt 2 * Real.sqrt (η_min / γ₁) * (K * c₀ * lam1 * S_norm) * D_norm) ≤
        (1 - ε) * (2 * Real.sqrt 2 * Real.sqrt (η_min / γ₁) * H_norm * D_norm) := by
      have hrearr1 : (1 - ε) * (2 * Real.sqrt 2 * Real.sqrt (η_min / γ₁) * (K * c₀ * lam1 * S_norm) * D_norm) =
          ((1 - ε) * (2 * Real.sqrt 2 * Real.sqrt (η_min / γ₁) * D_norm)) * (K * c₀ * lam1 * S_norm) := by ring
      have hrearr2 : (1 - ε) * (2 * Real.sqrt 2 * Real.sqrt (η_min / γ₁) * H_norm * D_norm) =
          ((1 - ε) * (2 * Real.sqrt 2 * Real.sqrt (η_min / γ₁) * D_norm)) * H_norm := by ring
      rw [hrearr1, hrearr2]
      exact mul_le_mul_of_nonneg_left hH_ge_S hfac_nn
    have hmul2 : (1 - ε) * (2 * Real.sqrt 2 * Real.sqrt (η_min / γ₁) * H_norm * D_norm) ≤
        (1 - ε) * ((1 / γ₁) * H_norm ^ 2 + 2 * η_min * D_norm ^ 2) :=
      mul_le_mul_of_nonneg_left hamgm (by linarith)
    linarith
  have hH_sq : (1 / γ₁) * H_norm ^ 2 ≥ (K ^ 2 * c₀ ^ 2 * lam1 / γ₁) * G_norm ^ 2 := by
    have hsq : H_norm ^ 2 ≥ (K * c₀ * Real.sqrt lam1 * G_norm) ^ 2 := by
      have hnn : 0 ≤ K * c₀ * Real.sqrt lam1 * G_norm := by positivity
      nlinarith
    have hrhs : (K * c₀ * Real.sqrt lam1 * G_norm) ^ 2 = K ^ 2 * c₀ ^ 2 * lam1 * G_norm ^ 2 := by
      calc (K * c₀ * Real.sqrt lam1 * G_norm) ^ 2
          = K ^ 2 * c₀ ^ 2 * (Real.sqrt lam1 ^ 2) * G_norm ^ 2 := by ring
        _ = K ^ 2 * c₀ ^ 2 * lam1 * G_norm ^ 2 := by rw [hsqlam]
    have hdiv : (1 / γ₁) * (K ^ 2 * c₀ ^ 2 * lam1 * G_norm ^ 2) =
        (K ^ 2 * c₀ ^ 2 * lam1 / γ₁) * G_norm ^ 2 := by ring
    nlinarith [div_pos (one_pos) hγ]
  have hD_sq : 2 * η_min * D_norm ^ 2 ≥ η_min * lam1 * U_norm ^ 2 := by nlinarith
  have hdecay : dEdt ≤ -ε * ((K ^ 2 * c₀ ^ 2 * lam1 / γ₁) * G_norm ^ 2 + η_min * lam1 * U_norm ^ 2) := by
    have hstep : dEdt ≤ -ε * ((1 / γ₁) * H_norm ^ 2 + 2 * η_min * D_norm ^ 2) := by linarith
    have hsum : (K ^ 2 * c₀ ^ 2 * lam1 / γ₁) * G_norm ^ 2 + η_min * lam1 * U_norm ^ 2 ≤
        (1 / γ₁) * H_norm ^ 2 + 2 * η_min * D_norm ^ 2 := by linarith
    nlinarith
  have hnonpos : -ε * ((K ^ 2 * c₀ ^ 2 * lam1 / γ₁) * G_norm ^ 2 + η_min * lam1 * U_norm ^ 2) ≤ 0 := by
    have : 0 ≤ (K ^ 2 * c₀ ^ 2 * lam1 / γ₁) * G_norm ^ 2 + η_min * lam1 * U_norm ^ 2 := by positivity
    nlinarith
  exact ⟨hdecay, by linarith⟩

end Nematic
