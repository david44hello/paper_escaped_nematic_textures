-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Dipole

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

theorem scalar_ratio_min (m b q : ℝ) (hm : 0 < m) (hb : 0 < b) (hq : q ∈ Icc 0 (2*m)) :
    IsLeast ((fun u => weightW m b u + (m-q)*u) '' Icc (-1:ℝ) 1) (ratio m b q) := by
  by_cases h : b < m ∧ |m - q| < m - b
  · rw [ratio, if_pos h]
    rcases h with ⟨hbm, ht⟩
    let s : ℝ := m - q
    let d : ℝ := m * (m - b) - s ^ 2
    let c : ℝ := Real.sqrt (m * b * (1 - s ^ 2 / (m * (m - b))))
    have hd_def : d = m * (m - b) - s ^ 2 := rfl
    have hc_def : c = Real.sqrt (m * b * (1 - s ^ 2 / (m * (m - b)))) := rfl
    change IsLeast ((fun u => weightW m b u + s * u) '' Icc (-1:ℝ) 1) c
    have hmb_pos : 0 < m - b := by linarith
    have hs_sq : s ^ 2 < (m - b) ^ 2 := by
      have h1 : -(m - b) < s := (abs_lt.mp ht).1
      have h2 : s < m - b := (abs_lt.mp ht).2
      have hprod : 0 < (m - b - s) * (m - b + s) := mul_pos (by linarith) (by linarith)
      have heq : (m - b) ^ 2 - s ^ 2 = (m - b - s) * (m - b + s) := by ring
      linarith
    have hd_pos : 0 < d := by
      have hbm_prod : 0 < b * (m - b) := mul_pos hb hmb_pos
      have heq : d = b * (m - b) + ((m - b) ^ 2 - s ^ 2) := by
        rw [hd_def]
        ring
      linarith
    have harg : m * b * (1 - s ^ 2 / (m * (m - b))) = b * d / (m - b) := by
      have hmb_ne : m - b ≠ 0 := ne_of_gt hmb_pos
      have hmmb_ne : m * (m - b) ≠ 0 := mul_ne_zero (ne_of_gt hm) hmb_ne
      rw [eq_div_iff hmb_ne]
      have h1 : m * b * (1 - s ^ 2 / (m * (m - b))) * (m - b) =
          b * (m * (m - b) - s ^ 2 / (m * (m - b)) * (m * (m - b))) := by ring
      rw [h1, div_mul_cancel₀ _ hmmb_ne, hd_def]
    have harg_pos : 0 < b * d / (m - b) := div_pos (mul_pos hb hd_pos) hmb_pos
    have hc_pos : 0 < c := by
      rw [hc_def, harg]
      exact Real.sqrt_pos.mpr harg_pos
    have hc_sq : c ^ 2 = b * d / (m - b) := by
      rw [hc_def, harg]
      exact Real.sq_sqrt harg_pos.le
    have hmb_csq : (m - b) * c ^ 2 = b * d := by
      rw [hc_sq, mul_comm (m - b), div_mul_cancel₀ _ (ne_of_gt hmb_pos)]
    have hident : ∀ u : ℝ,
        d * (m * (b + (m - b) * u ^ 2) - (c - s * u) ^ 2) = (d * u + s * c) ^ 2 := by
      intro u
      have h1 : d * (m * (b + (m - b) * u ^ 2) - (c - s * u) ^ 2) - (d * u + s * c) ^ 2 =
          d * (m * (m - b) - s ^ 2 - d) * u ^ 2 +
          m * (b * d - (m - b) * c ^ 2) +
          (m * (m - b) - s ^ 2 - d) * c ^ 2 := by ring
      rw [← sub_eq_zero, h1, hmb_csq, hd_def]
      ring
    constructor
    · let u0 : ℝ := -(s * c) / d
      have hu0_mul : u0 * d = -(s * c) := div_mul_cancel₀ _ (ne_of_gt hd_pos)
      have hu0_sq : u0 ^ 2 ≤ 1 := by
        have hdiff : (m - b) * d ^ 2 * (1 - u0 ^ 2) =
            d * m * ((m - b) ^ 2 - s ^ 2) := by
          have h1 : (m - b) * d ^ 2 * (1 - u0 ^ 2) =
              (m - b) * d ^ 2 - (m - b) * (u0 * d) ^ 2 := by ring
          rw [h1, hu0_mul]
          have h2 : (m - b) * d ^ 2 - (m - b) * (-(s * c)) ^ 2 =
              (m - b) * d ^ 2 - s ^ 2 * ((m - b) * c ^ 2) := by ring
          rw [h2, hmb_csq]
          have h3 : (m - b) * d ^ 2 - s ^ 2 * (b * d) =
              d * ((m - b) * d - b * s ^ 2) := by ring
          rw [h3, hd_def]
          ring
        have hpos_lhs : 0 < (m - b) * d ^ 2 * (1 - u0 ^ 2) := by
          rw [hdiff]
          exact mul_pos (mul_pos hd_pos hm) (sub_pos.mpr hs_sq)
        have hpos_coef : 0 < (m - b) * d ^ 2 := mul_pos hmb_pos (pow_pos hd_pos 2)
        have h1sub : 0 < 1 - u0 ^ 2 := by
          by_contra hle
          push_neg at hle
          have hle' : (m - b) * d ^ 2 * (1 - u0 ^ 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hpos_coef.le hle
          linarith
        linarith
      have hu0_mem : u0 ∈ Icc (-1:ℝ) 1 := by
        constructor
        · by_contra hlt
          push_neg at hlt
          have hprod : 0 < (-1 - u0) * (1 - u0) := mul_pos (by linarith) (by linarith)
          have heq : u0 ^ 2 - 1 = (-1 - u0) * (1 - u0) := by ring
          linarith
        · by_contra hlt
          push_neg at hlt
          have hprod : 0 < (u0 - 1) * (u0 + 1) := mul_pos (by linarith) (by linarith)
          have heq : u0 ^ 2 - 1 = (u0 - 1) * (u0 + 1) := by ring
          linarith
      have hcu0_nonneg : 0 ≤ c - s * u0 := by
        have h1 : d * (c - s * u0) = d * c - s * (u0 * d) := by ring
        have h2 : d * (c - s * u0) = m * (m - b) * c := by
          rw [h1, hu0_mul]
          have h3 : d * c - s * -(s * c) = (d + s ^ 2) * c := by ring
          rw [h3, hd_def]
          ring
        have hpos : 0 < d * (c - s * u0) := by
          rw [h2]
          exact mul_pos (mul_pos hm hmb_pos) hc_pos
        by_contra hlt
        push_neg at hlt
        have hle' : d * (c - s * u0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd_pos.le hlt.le
        linarith
      have hu0_eq : weightW m b u0 + s * u0 = c := by
        have hzero : d * u0 + s * c = 0 := by
          rw [mul_comm d u0, hu0_mul]
          ring
        have hmul0 : d * (m * (b + (m - b) * u0 ^ 2) - (c - s * u0) ^ 2) = 0 := by
          rw [hident u0, hzero]
          ring
        have hsq_eq : m * (b + (m - b) * u0 ^ 2) = (c - s * u0) ^ 2 := by
          have hsub0 : m * (b + (m - b) * u0 ^ 2) - (c - s * u0) ^ 2 = 0 :=
            (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hd_pos)
          linarith
        have hW : weightW m b u0 = c - s * u0 := by
          unfold weightW
          rw [hsq_eq, Real.sqrt_sq hcu0_nonneg]
        linarith
      exact ⟨u0, hu0_mem, hu0_eq⟩
    · intro y hy
      rcases hy with ⟨u, _, rfl⟩
      by_cases hcu : 0 ≤ c - s * u
      · have hsq_le : (c - s * u) ^ 2 ≤ m * (b + (m - b) * u ^ 2) := by
          have hmul_nonneg : 0 ≤ d * (m * (b + (m - b) * u ^ 2) - (c - s * u) ^ 2) := by
            rw [hident u]
            exact sq_nonneg _
          have hsub_nonneg : 0 ≤ m * (b + (m - b) * u ^ 2) - (c - s * u) ^ 2 := by
            by_contra hlt
            push_neg at hlt
            have hneg : d * (m * (b + (m - b) * u ^ 2) - (c - s * u) ^ 2) < 0 :=
              mul_neg_of_pos_of_neg hd_pos hlt
            linarith
          linarith
        have hW : c - s * u ≤ weightW m b u := by
          unfold weightW
          calc c - s * u = Real.sqrt ((c - s * u) ^ 2) := (Real.sqrt_sq hcu).symm
            _ ≤ Real.sqrt (m * (b + (m - b) * u ^ 2)) := Real.sqrt_le_sqrt hsq_le
        linarith
      · push_neg at hcu
        have hW : 0 ≤ weightW m b u := by
          unfold weightW
          exact Real.sqrt_nonneg _
        linarith
  · rw [ratio, if_neg h]
    let t : ℝ := |m - q|
    have ht_def : t = |m - q| := rfl
    have ht_nonneg : 0 ≤ t := abs_nonneg (m - q)
    have ht_le : t ≤ m := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have hb_ge : m - t ≤ b := by
      rcases not_and_or.mp h with hmb | hmt
      · push_neg at hmb
        linarith
      · push_neg at hmt
        rw [← ht_def] at hmt
        linarith
    have hmin : min (2 * m - q) q = m - t := by
      rcases le_total q m with hqm | hmq
      · rw [min_eq_right (by linarith)]
        have ht_eq : t = m - q := abs_of_nonneg (by linarith)
        linarith
      · rw [min_eq_left (by linarith)]
        have ht_eq : t = -(m - q) := abs_of_nonpos (by linarith)
        linarith
    constructor
    · rcases le_total q m with hqm | hmq
      · refine ⟨-1, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [min_eq_right (by linarith)]
        have hW : weightW m b (-1) = m := by
          unfold weightW
          have heq : m * (b + (m - b) * (-1 : ℝ) ^ 2) = m ^ 2 := by ring
          rw [heq, Real.sqrt_sq hm.le]
        dsimp only
        rw [hW]
        ring
      · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [min_eq_left (by linarith)]
        have hW : weightW m b 1 = m := by
          unfold weightW
          have heq : m * (b + (m - b) * (1 : ℝ) ^ 2) = m ^ 2 := by ring
          rw [heq, Real.sqrt_sq hm.le]
        dsimp only
        rw [hW]
        ring
    · intro y hy
      rcases hy with ⟨u, hu, rfl⟩
      rw [hmin]
      have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu.1, hu.2⟩
      have hu_sq : |u| ^ 2 ≤ 1 := by
        have heq : 1 - |u| ^ 2 = (1 - |u|) * (1 + |u|) := by ring
        have hpos : 0 ≤ (1 - |u|) * (1 + |u|) :=
          mul_nonneg (by linarith) (by linarith [abs_nonneg u])
        linarith
      have hrhs_nonneg : 0 ≤ m - t * (1 - |u|) := by
        have heq : m - t * (1 - |u|) = (m - t) + t * |u| := by ring
        have hmul : 0 ≤ t * |u| := mul_nonneg ht_nonneg (abs_nonneg u)
        linarith
      have hsq_le : (m - t * (1 - |u|)) ^ 2 ≤ m * (b + (m - b) * u ^ 2) := by
        have heq : m * (b + (m - b) * |u| ^ 2) - (m - t * (1 - |u|)) ^ 2 =
            m * (b - (m - t)) * (1 - |u| ^ 2) + t * (m - t) * (1 - |u|) ^ 2 := by ring
        have hterm1 : 0 ≤ m * (b - (m - t)) * (1 - |u| ^ 2) :=
          mul_nonneg (mul_nonneg hm.le (by linarith)) (by linarith)
        have hterm2 : 0 ≤ t * (m - t) * (1 - |u|) ^ 2 :=
          mul_nonneg (mul_nonneg ht_nonneg (by linarith)) (sq_nonneg _)
        rw [← sq_abs u]
        linarith
      have hW_ge : m - t * (1 - |u|) ≤ weightW m b u := by
        unfold weightW
        calc m - t * (1 - |u|)
            = Real.sqrt ((m - t * (1 - |u|)) ^ 2) := (Real.sqrt_sq hrhs_nonneg).symm
          _ ≤ Real.sqrt (m * (b + (m - b) * u ^ 2)) := Real.sqrt_le_sqrt hsq_le
      have hmu : -((m - q) * u) ≤ t * |u| := by
        rw [ht_def]
        calc -((m - q) * u) ≤ |(m - q) * u| := neg_le_abs _
          _ = |m - q| * |u| := abs_mul _ _
      have hlin : m - t = (m - t * (1 - |u|)) - t * |u| := by ring
      linarith

theorem ratio_nonneg (m b q : ℝ) (hm : 0 < m) (hb : 0 < b) (hq : q ∈ Icc 0 (2*m)) :
    0 ≤ ratio m b q := by
  rw [ratio]
  by_cases h : b < m ∧ |m - q| < m - b
  · rw [if_pos h]
    exact Real.sqrt_nonneg _
  · rw [if_neg h]
    exact le_min (by linarith [hq.2]) hq.1

end Nematic
