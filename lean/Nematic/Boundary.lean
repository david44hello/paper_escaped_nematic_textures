-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Dipole

@[expose] public section

namespace Nematic

theorem odd_parity_capillary_degree (d_plus d_minus : ℤ) (hrel : d_plus - d_minus = 1) :
    1 ≤ |d_plus + d_minus| := by
  have hsum : d_plus + d_minus = 2 * d_minus + 1 := by omega
  rw [hsum]
  by_cases h : 0 ≤ d_minus
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_neg (by omega)]; omega

theorem weak_anchoring_endpoint_limit (Kmin K₃ K24 : ℝ) (hKm : 0 < Kmin) (_hK3 : 0 < K₃) :
    pStar Kmin K₃ 1 - K24 = 2 * Kmin - K24 := by
  unfold pStar weightW
  have hW : Real.sqrt (Kmin * (K₃ + (Kmin - K₃) * 1 ^ 2)) = Kmin := by
    have hsimp : Kmin * (K₃ + (Kmin - K₃) * 1 ^ 2) = Kmin * Kmin := by ring
    rw [hsimp, Real.sqrt_mul_self (le_of_lt hKm)]
  rw [hW]
  field_simp [ne_of_gt hKm]
  ring

theorem weak_anchoring_southern_cap_dominance
    (Kmin K₃ uR W_uR J₀ h_uR h_neg_uR I_Phi0 I_r0 : ℝ)
    (hKm : 0 < Kmin) (hK3 : 0 < K₃) (huR : 0 ≤ uR) (hW : 0 ≤ W_uR) (hJ : 0 ≤ J₀)
    (hodd : h_neg_uR - h_uR = -2 * (h_uR - Kmin))
    (hPhi : 4 * I_Phi0 = 2 * (h_uR - Kmin) + 2 * I_r0)
    (hODE : (h_uR - Kmin) * uR ^ 2 = uR * W_uR - Kmin * K₃ * J₀)
    (hr : I_r0 = 2 * Kmin * K₃ * J₀) :
    4 * I_Phi0 + (h_neg_uR - h_uR) * (1 - uR ^ 2) = 2 * uR * W_uR + 2 * Kmin * K₃ * J₀ ∧
    0 ≤ 4 * I_Phi0 + (h_neg_uR - h_uR) * (1 - uR ^ 2) := by
  have hid : 4 * I_Phi0 + (h_neg_uR - h_uR) * (1 - uR ^ 2) = 2 * uR * W_uR + 2 * Kmin * K₃ * J₀ := by
    rw [hPhi, hodd, hr]
    have h1 : 2 * (h_uR - Kmin) + 2 * (2 * Kmin * K₃ * J₀) + -2 * (h_uR - Kmin) * (1 - uR ^ 2) =
        2 * ((h_uR - Kmin) * uR ^ 2) + 4 * Kmin * K₃ * J₀ := by ring
    rw [h1, hODE]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  positivity

theorem handlebody_minkowski_envelope
    (E F₀ K24 lam N H_int c_cal L_ext : ℝ)
    (hE : E = F₀ + (K24 / 2) * N)
    (hN : N = 2 * H_int)
    (hF0 : 0 ≤ F₀)
    (hcal : F₀ + (lam / 2) * N ≥ 4 * Real.pi * c_cal * L_ext) :
    E ≥ K24 * H_int ∧ E ≥ 4 * Real.pi * c_cal * L_ext + (K24 - lam) * H_int := by
  constructor
  · rw [hE, hN]; linarith
  · rw [hE, hN]
    rw [hN] at hcal
    linarith

theorem ldg_biaxial_gradient_bridge (l1 l2 l3 g2 g3 : ℝ)
    (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) :
    2 * (l1 - l2) ^ 2 * g2 ^ 2 + 2 * (l1 - l3) ^ 2 * g3 ^ 2 ≥
      2 * (l1 - l2) ^ 2 * (g2 ^ 2 + g3 ^ 2) := by
  have hgap : (l1 - l2) ^ 2 ≤ (l1 - l3) ^ 2 := by
    have h1 : 0 ≤ l1 - l2 := by linarith
    have h2 : l1 - l2 ≤ l1 - l3 := by linarith
    nlinarith
  nlinarith [sq_nonneg g3]

theorem ldg_finite_xi_energy_split
    (F_total F_eq F_ext F_core F_L23 L₁ η S_plus G_ext β V_core : ℝ)
    (hsplit : F_total - F_eq = F_ext + F_core + F_L23)
    (hext : F_ext ≥ L₁ * η ^ 2 * S_plus ^ 2 * G_ext)
    (hcore : F_core ≥ β * V_core)
    (hL23 : 0 ≤ F_L23) :
    F_total - F_eq ≥ L₁ * η ^ 2 * S_plus ^ 2 * G_ext + β * V_core := by
  linarith

end Nematic
