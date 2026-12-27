-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.RatioLimit
public import Nematic.SoftBend

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

theorem weight_continuous (m b : ℝ) : Continuous (weightW m b) := by
  unfold weightW
  fun_prop

theorem cap_deriv (m b u : ℝ) : HasDerivAt (cap m b) (-weightW m b u) u := by
  have hc := weight_continuous m b
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable u 1)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem cap_continuous (m b : ℝ) : Continuous (cap m b) :=
  continuous_iff_continuousAt.mpr fun u => (cap_deriv m b u).continuousAt

theorem keff_positive (m b : ℝ) (hm : 0 < m) (hb : 0 < b) : 0 < keff m b := by
  have h := cap_cost_lower m b 0 hm hb ⟨le_rfl, zero_le_one⟩
  change 0 < cap m b 0
  linarith

theorem cap_nonnegative (m b u : ℝ) (hu : u ≤ 1) : 0 ≤ cap m b u :=
  intervalIntegral.integral_nonneg hu (fun _ _ => Real.sqrt_nonneg _)

theorem keff_equal (m : ℝ) (hm : 0 < m) : keff m m = m := by
  have hw : weightW m m = fun _ => m := by
    ext u
    simp [weightW, ← sq, Real.sqrt_sq hm.le]
  simp [keff, hw]

theorem gap_limit (m b q : ℝ) (hm : 0 < m) :
    Tendsto (gap m b q) (𝓝[<] 1) (𝓝 (2*m-q)) := by
  have h := (cap_average_limit m b hm).add_const (m-q)
  rw [show m+(m-q) = 2*m-q by ring] at h
  apply h.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with u hu0 hu1
  have h0 : 0 < u := hu0
  have h1 : u < 1 := hu1
  have hn : 1-u^2 ≠ 0 := by nlinarith
  unfold gap
  rw [add_div, mul_div_cancel_right₀ _ hn]

/-- The calibrated threshold for every positive bend and either elastic ordering.
The endpoint u=1 is excluded from the ratio. -/
theorem weak_threshold (m b q : ℝ) (hm : 0 < m) (hb : 0 < b) :
    IsGLB (gap m b q '' Ico (0:ℝ) 1) (2*m-q) ∧
    sInf (gap m b q '' Ico (0:ℝ) 1) = 2*m-q := by
  have hglb : IsGLB (gap m b q '' Ico (0:ℝ) 1) (2*m-q) := by
    constructor
    · rintro _ ⟨u, ⟨hu, h⟩, rfl⟩
      have hden : 0 < 1-u^2 := by nlinarith
      unfold gap
      exact (le_div_iff₀ hden).mpr (by linarith [cap_cost_lower m b u hm hb ⟨hu, h.le⟩])
    · intro v hv
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (gap_limit m b q hm)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one),
        self_mem_nhdsWithin] with u hu h
      exact hv ⟨u, ⟨le_of_lt hu, h⟩, rfl⟩
  exact ⟨hglb, (isGLB_csInf (Set.Nonempty.image _ (nonempty_Ico.mpr zero_lt_one))
    ⟨_, hglb.1⟩).unique hglb⟩

theorem wall_minimum (m b q a : ℝ) :
    ∃ u ∈ Icc (0:ℝ) 1, IsLeast (wallCost m b q a '' Icc 0 1) (wallCost m b q a u) := by
  have cont : Continuous (wallCost m b q a) := by
    have hc := cap_continuous m b
    unfold wallCost
    fun_prop
  obtain ⟨u, hu, hv⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    cont.continuousOn
  refine ⟨u, hu, ⟨u, hu, rfl⟩, ?_⟩
  rintro _ ⟨v, h, rfl⟩
  exact hv h

theorem wall_uniform (m b q a : ℝ) : wallCost m b q a 1 = π*a := by
  simp [wallCost, cap]

theorem wall_strict (m b q a u : ℝ) (hm : 0 < m) (hb : 0 < b) (ha : a < 2*m-q)
    (hu : u ∈ Ico (0:ℝ) 1) : π*a < wallCost m b q a u := by
  have ht := cap_cost_lower m b u hm hb ⟨hu.1, hu.2.le⟩
  have hs : 0 < 1-u^2 := by nlinarith [hu.1, hu.2]
  have h : 0 < 2*cap m b u + (m-q-a)*(1-u^2) := by
    linarith [mul_pos (sub_pos.mpr ha) hs]
  unfold wallCost
  linarith [mul_pos Real.pi_pos h]

/-- The perpendicular wall trace at the one-constant threshold. -/
theorem wall_example : wallCost 1 1 1 1 0 = 2*π ∧
    sInf (gap 1 1 1 '' Ico (0:ℝ) 1) = 1 := by
  constructor
  · have h : cap 1 1 0 = 1 := keff_equal 1 one_pos
    simp [wallCost, h]
  · rw [(weak_threshold 1 1 1 one_pos one_pos).2]
    norm_num

end Nematic
