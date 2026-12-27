-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Dipole

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

/-- Step 1.2. The two Schur conditions are necessary as well as sufficient.
Choose the cheaper mode and minimize its quadratic form in two variables. -/
theorem schur_criterion (s t k p r v : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ a d x b c y : ℝ,
      0 ≤ (s/2)*(a+d)^2 + (t/2)*(c-b)^2 + (k/2)*(x^2+y^2) -
        p*(a*d-b*c) + (1/2)*v*r*(d*x-b*y)) ↔
    0 ≤ p ∧ p ≤ 2 * min s t ∧ v^2*r^2 ≤ (4*k/min s t)*p*(2*min s t-p) := by
  constructor
  · intro h
    have hl : 0 ≤ p := by linarith only [h (-1) 1 0 0 0 0]
    have hu : p ≤ 2 * min s t := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      exact le_min (by linarith only [h 1 1 0 0 0 0]) (by linarith only [h 0 0 0 1 (-1) 0])
    refine ⟨hl, hu, ?_⟩
    rcases le_total s t with hst | hts
    · rw [min_eq_left hst]
      have ha := h (p/s-1) 1 (-(v*r)/(2*k)) 0 0 0
      field_simp at ha ⊢
      linarith only [ha]
    · rw [min_eq_right hts]
      have hb := h 0 0 0 1 (1-p/t) (v*r/(2*k))
      field_simp at hb ⊢
      linarith only [hb]
  · rintro ⟨hl, hu, h⟩ a d x b c y
    exact schur_block_nonneg_of_feasible s t k p r v a d x b c y hs ht hk hl hu h

end Nematic
