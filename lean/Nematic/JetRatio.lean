-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Dipole

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

theorem jet_ratio_min (s t k q c : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
 (hq : q ∈ Icc 0 (2*min s t)) (hc : 0 ≤ c)
 (h : IsLeast ((fun u => weightW (min s t) k u + (min s t-q)*u) '' Icc (-1:ℝ) 1) c) :
 (∀ j : Jet, c*j.mass ≤ j.energy s t k q) ∧
 IsLeast {r : ℝ | ∃ j : Jet, 0 < j.mass ∧ r = j.energy s t k q / j.mass} c := by
  set m := min s t
  have hm : 0 < m := lt_min hs ht
  have hms : m ≤ s := min_le_left s t
  have hmt : m ≤ t := min_le_right s t
  have hbound : ∀ j : Jet, c * j.mass ≤ j.energy s t k q := by
    intro j
    have hE_mono : j.energy m m k q ≤ j.energy s t k q := by
      have hdiff : j.energy s t k q - j.energy m m k q =
          (s - m) / 2 * (j.a + j.d) ^ 2 + (t - m) / 2 * (j.c - j.b) ^ 2 := by
        unfold Jet.energy
        ring
      have h1 : 0 ≤ (s - m) / 2 * (j.a + j.d) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have h2 : 0 ≤ (t - m) / 2 * (j.c - j.b) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    suffices hle : c * j.mass ≤ j.energy m m k q from hle.trans hE_mono
    have hMsq : j.mass ^ 2 = j.dx ^ 2 + j.dy ^ 2 + j.det ^ 2 :=
      Real.sq_sqrt (by positivity)
    by_cases hM : 0 < j.mass
    · set u := j.det / j.mass
      have huM : u * j.mass = j.det := div_mul_cancel₀ j.det hM.ne'
      have hu2 : u ^ 2 ≤ 1 := by
        dsimp only [u]
        rw [div_pow, div_le_one (by positivity)]
        linarith [hMsq, sq_nonneg j.dx, sq_nonneg j.dy]
      have hu_mem : u ∈ Icc (-1 : ℝ) 1 := by
        constructor
        · have hsq1 : 0 ≤ (u + 1) ^ 2 := sq_nonneg _
          have hexp : (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 := by ring
          linarith
        · have hsq1 : 0 ≤ (u - 1) ^ 2 := sq_nonneg _
          have hexp : (u - 1) ^ 2 = u ^ 2 - 2 * u + 1 := by ring
          linarith
      have hc_le : c ≤ weightW m k u + (m - q) * u := h.2 ⟨u, hu_mem, rfl⟩
      have h1 : c * j.mass ≤ weightW m k u * j.mass + (m - q) * j.det := by
        have hmul := mul_le_mul_of_nonneg_right hc_le hM.le
        rw [add_mul, mul_assoc, huM] at hmul
        exact hmul
      let H := j.a ^ 2 + j.b ^ 2 + j.c ^ 2 + j.d ^ 2
      let B2 := j.x ^ 2 + j.y ^ 2
      have hE_id : j.energy m m k q = (m * H + k * B2) / 2 + (m - q) * j.det := by
        unfold Jet.energy Jet.det
        dsimp only [H, B2]
        ring
      have hWM_sq : (weightW m k u * j.mass) ^ 2 =
          m * k * (j.dx ^ 2 + j.dy ^ 2) + m ^ 2 * j.det ^ 2 := by
        have hWarg : 0 ≤ m * (k + (m - k) * u ^ 2) :=
          (weightW_arg_pos m k u hm hk hu2).le
        have hWsq : weightW m k u ^ 2 = m * (k + (m - k) * u ^ 2) :=
          Real.sq_sqrt hWarg
        have huM2 : u ^ 2 * j.mass ^ 2 = j.det ^ 2 := by
          rw [← mul_pow, huM]
        calc (weightW m k u * j.mass) ^ 2
            = weightW m k u ^ 2 * j.mass ^ 2 := mul_pow _ _ _
          _ = m * (k + (m - k) * u ^ 2) * j.mass ^ 2 := by rw [hWsq]
          _ = m * k * j.mass ^ 2 + m * (m - k) * (u ^ 2 * j.mass ^ 2) := by ring
          _ = m * k * (j.dx ^ 2 + j.dy ^ 2 + j.det ^ 2) + m * (m - k) * j.det ^ 2 := by
              rw [huM2, hMsq]
          _ = m * k * (j.dx ^ 2 + j.dy ^ 2) + m ^ 2 * j.det ^ 2 := by ring
      have hsos : m * k * (j.dx ^ 2 + j.dy ^ 2) + m ^ 2 * j.det ^ 2 ≤
          ((m * H + k * B2) / 2) ^ 2 := by
        have hid : ((m * H + k * B2) / 2) ^ 2 -
            (m * k * (j.dx ^ 2 + j.dy ^ 2) + m ^ 2 * j.det ^ 2) =
            ((m * (j.a ^ 2 + j.b ^ 2 - j.c ^ 2 - j.d ^ 2) +
              k * (j.x ^ 2 - j.y ^ 2)) / 2) ^ 2 +
            (m * (j.a * j.c + j.b * j.d) + k * j.x * j.y) ^ 2 := by
          unfold Jet.det Jet.dx Jet.dy
          dsimp only [H, B2]
          ring
        have hnn : 0 ≤ ((m * (j.a ^ 2 + j.b ^ 2 - j.c ^ 2 - j.d ^ 2) +
              k * (j.x ^ 2 - j.y ^ 2)) / 2) ^ 2 +
            (m * (j.a * j.c + j.b * j.d) + k * j.x * j.y) ^ 2 := by
          positivity
        linarith
      have hWM_le : weightW m k u * j.mass ≤ (m * H + k * B2) / 2 := by
        have hW_nonneg : 0 ≤ weightW m k u := Real.sqrt_nonneg _
        have hA : 0 ≤ weightW m k u * j.mass := mul_nonneg hW_nonneg hM.le
        have hH_nonneg : 0 ≤ H := by dsimp only [H]; positivity
        have hB2_nonneg : 0 ≤ B2 := by dsimp only [B2]; positivity
        have hB : 0 ≤ (m * H + k * B2) / 2 := by positivity
        have hsq_le : (weightW m k u * j.mass) ^ 2 ≤ ((m * H + k * B2) / 2) ^ 2 := by
          rw [hWM_sq]
          exact hsos
        rw [← Real.sqrt_sq hA, ← Real.sqrt_sq hB]
        exact Real.sqrt_le_sqrt hsq_le
      linarith [h1, hWM_le, hE_id]
    · have hM_nonneg : 0 ≤ j.mass := Real.sqrt_nonneg _
      have hM0 : j.mass = 0 := by linarith
      have hdet_sq : j.det ^ 2 = 0 := by
        have hdx : 0 ≤ j.dx ^ 2 := sq_nonneg j.dx
        have hdy : 0 ≤ j.dy ^ 2 := sq_nonneg j.dy
        have hdet : 0 ≤ j.det ^ 2 := sq_nonneg j.det
        have hM2 : j.mass ^ 2 = 0 := by rw [hM0]; norm_num
        linarith [hMsq]
      have hdet0 : j.det = 0 := sq_eq_zero_iff.mp hdet_sq
      rw [hM0, mul_zero]
      unfold Jet.energy
      rw [hdet0, mul_zero, sub_zero]
      positivity
  refine ⟨hbound, ?_, ?_⟩
  · rcases h.1 with ⟨u, hu_mem, huc⟩
    dsimp only at huc
    have hu2 : u ^ 2 ≤ 1 := by
      have hprod : 0 ≤ (1 - u) * (1 + u) :=
        mul_nonneg (by linarith [hu_mem.2]) (by linarith [hu_mem.1])
      have hexp : (1 - u) * (1 + u) = 1 - u ^ 2 := by ring
      linarith
    have h1u2 : 0 ≤ 1 - u ^ 2 := by linarith
    set W := weightW m k u
    have hWarg : 0 < m * (k + (m - k) * u ^ 2) := weightW_arg_pos m k u hm hk hu2
    have hWpos : 0 < W := Real.sqrt_pos.mpr hWarg
    have hWsq : W ^ 2 = m * (k + (m - k) * u ^ 2) := Real.sq_sqrt hWarg.le
    set P := W / m
    have hPpos : 0 < P := div_pos hWpos hm
    have hPm : P * m = W := div_mul_cancel₀ W hm.ne'
    set r := Real.sqrt (1 - u ^ 2)
    have hrsq : r ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u2
    have hE_eq : m / 2 * (P + u) ^ 2 + k / 2 * r ^ 2 - q * (P * u) = c * P := by
      apply mul_left_cancel₀ hm.ne'
      calc m * (m / 2 * (P + u) ^ 2 + k / 2 * r ^ 2 - q * (P * u))
          = (P * m) ^ 2 / 2 + m * (k / 2 * r ^ 2 + m / 2 * u ^ 2) + (m - q) * u * (P * m) := by
            ring
        _ = W ^ 2 / 2 + m * (k / 2 * (1 - u ^ 2) + m / 2 * u ^ 2) + (m - q) * u * W := by
            rw [hPm, hrsq]
        _ = (m * (k + (m - k) * u ^ 2)) / 2 + m * (k / 2 * (1 - u ^ 2) + m / 2 * u ^ 2) +
              (m - q) * u * W := by
            rw [hWsq]
        _ = m * (k + (m - k) * u ^ 2) + (m - q) * u * W := by ring
        _ = W ^ 2 + (m - q) * u * W := by rw [← hWsq]
        _ = (W + (m - q) * u) * W := by ring
        _ = c * (P * m) := by rw [huc, ← hPm]
        _ = m * (c * P) := by ring
    by_cases hst : s ≤ t
    · have hms_eq : m = s := min_eq_left hst
      let j : Jet := ⟨P, 0, 0, u, 0, r⟩
      have hmass : j.mass = P := by
        change Real.sqrt ((u * 0 - 0 * r) ^ 2 + (P * r - 0 * 0) ^ 2 + (P * u - 0 * 0) ^ 2) = P
        have harg : (u * 0 - 0 * r) ^ 2 + (P * r - 0 * 0) ^ 2 + (P * u - 0 * 0) ^ 2 = P ^ 2 := by
          calc (u * 0 - 0 * r) ^ 2 + (P * r - 0 * 0) ^ 2 + (P * u - 0 * 0) ^ 2
              = P ^ 2 * (r ^ 2 + u ^ 2) := by ring
            _ = P ^ 2 * (1 - u ^ 2 + u ^ 2) := by rw [hrsq]
            _ = P ^ 2 := by ring
        rw [harg, Real.sqrt_sq hPpos.le]
      have henergy : j.energy s t k q = c * P := by
        change s / 2 * (P + u) ^ 2 + t / 2 * (0 - 0) ^ 2 + k / 2 * (0 ^ 2 + r ^ 2) -
            q * (P * u - 0 * 0) = c * P
        rw [← hms_eq]
        calc m / 2 * (P + u) ^ 2 + t / 2 * (0 - 0) ^ 2 + k / 2 * (0 ^ 2 + r ^ 2) -
              q * (P * u - 0 * 0)
            = m / 2 * (P + u) ^ 2 + k / 2 * r ^ 2 - q * (P * u) := by ring
          _ = c * P := hE_eq
      refine ⟨j, by rw [hmass]; exact hPpos, ?_⟩
      rw [hmass, henergy, eq_div_iff hPpos.ne']
    · have hmt_eq : m = t := min_eq_right (by linarith)
      let j : Jet := ⟨0, -u, P, 0, -r, 0⟩
      have hmass : j.mass = P := by
        change Real.sqrt ((0 * (-r) - (-u) * 0) ^ 2 + (0 * 0 - P * (-r)) ^ 2 +
            (0 * 0 - (-u) * P) ^ 2) = P
        have harg : (0 * (-r) - (-u) * 0) ^ 2 + (0 * 0 - P * (-r)) ^ 2 +
            (0 * 0 - (-u) * P) ^ 2 = P ^ 2 := by
          calc (0 * (-r) - (-u) * 0) ^ 2 + (0 * 0 - P * (-r)) ^ 2 + (0 * 0 - (-u) * P) ^ 2
              = P ^ 2 * (r ^ 2 + u ^ 2) := by ring
            _ = P ^ 2 * (1 - u ^ 2 + u ^ 2) := by rw [hrsq]
            _ = P ^ 2 := by ring
        rw [harg, Real.sqrt_sq hPpos.le]
      have henergy : j.energy s t k q = c * P := by
        change s / 2 * (0 + 0) ^ 2 + t / 2 * (P - (-u)) ^ 2 + k / 2 * ((-r) ^ 2 + 0 ^ 2) -
            q * (0 * 0 - (-u) * P) = c * P
        rw [← hmt_eq]
        calc s / 2 * (0 + 0) ^ 2 + m / 2 * (P - (-u)) ^ 2 + k / 2 * ((-r) ^ 2 + 0 ^ 2) -
              q * (0 * 0 - (-u) * P)
            = m / 2 * (P + u) ^ 2 + k / 2 * r ^ 2 - q * (P * u) := by ring
          _ = c * P := hE_eq
      refine ⟨j, by rw [hmass]; exact hPpos, ?_⟩
      rw [hmass, henergy, eq_div_iff hPpos.ne']
  · rintro r ⟨j, hM, rfl⟩
    exact (le_div_iff₀ hM).mpr (hbound j)

end Nematic
