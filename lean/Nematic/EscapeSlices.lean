-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapeCylinder

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.Escape

variable {m b R L : ℝ} {twist : Bool} {u : ℝ → ℝ}

/-- Cartesian coordinate lines and their intersections with the open cylinder. -/
def line (j : Fin 3) (y : Plane) (t : ℝ) : Space := (splitAt j).symm (t, y)

theorem line_coord (j : Fin 3) (y : Plane) (t : ℝ) (i : Fin 3) :
    line j y t i = if i = j then t else y (if i = 0 ∨ (j = 0 ∧ i = 1) then 0 else 1) := by
  fin_cases j <;> fin_cases i <;> rfl

theorem line_deriv (j : Fin 3) (y : Plane) (t : ℝ) :
    HasDerivAt (line j y) (EuclideanSpace.single j 1) t := by
  have he : line j y = fun s : ℝ => s • (EuclideanSpace.single j (1:ℝ) : Space) + line j y 0 := by
    ext s i
    by_cases hij : i = j <;> simp [line_coord, hij]
  rw [he]
  simpa using ((hasDerivAt_id' t).smul_const
    (EuclideanSpace.single j (1:ℝ) : Space)).add_const (line j y 0)

theorem coord_deriv (j i : Fin 3) (y : Plane) (t : ℝ) :
    HasDerivAt (fun s => line j y s i) (if j = i then 1 else 0) t := by
  by_cases hij : i = j
  · subst i
    simpa [line_coord] using hasDerivAt_id' t
  · simp only [line_coord, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    exact hasDerivAt_const _ _

theorem ae_transverse : ∀ᵐ y : Plane, y 0 ≠ 0 := by
  have h : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 0 := by
    exact (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae
      (show ∀ᵐ t : ℝ, t ≠ 0 from by simp [ae_iff])
  exact ((volume_preserving_finTwoArrow ℝ).comp
    (PiLp.volume_preserving_ofLp (Fin 2))).quasiMeasurePreserving.ae h

def window (R L : ℝ) (j : Fin 3) (y : Plane) : Prop :=
  if j = 2 then ‖y‖ < R else y 1 ∈ Ioo 0 L ∧ (y 0)^2 < R^2

def lower (R : ℝ) (j : Fin 3) (y : Plane) : ℝ :=
  if j = 2 then 0 else -Real.sqrt (R^2 - (y 0)^2)
def upper (R L : ℝ) (j : Fin 3) (y : Plane) : ℝ :=
  if j = 2 then L else Real.sqrt (R^2 - (y 0)^2)

theorem line_rho (j : Fin 3) (y : Plane) (t : ℝ) :
    rho (line j y t)^2 = if j = 2 then ‖y‖^2 else t^2+(y 0)^2 := by
  rw [rho_sq, PiLp.norm_sq_eq_of_L2]
  fin_cases j <;> simp [line_coord, Fin.sum_univ_succ, Real.norm_eq_abs]
  ring

theorem line_pos (j : Fin 3) {y : Plane} (hy : y 0 ≠ 0) (t : ℝ) :
    0 < rho (line j y t) := by
  have hs := line_rho j y t
  rw [PiLp.norm_sq_eq_of_L2] at hs
  simp [Fin.sum_univ_succ, Real.norm_eq_abs] at hs
  split at hs <;> nlinarith [sq_pos_of_ne_zero hy, rho_nonneg (line j y t)]

theorem line_mem (hR : 0 < R) (L : ℝ) (j : Fin 3) (y : Plane) (t : ℝ) :
    line j y t ∈ cylinder R L ↔ window R L j y ∧ t ∈ Ioo (lower R j y) (upper R L j y) := by
  by_cases hj : j = 2
  · subst j
    have he : rho (line 2 y t) = ‖y‖ := by
      rw [← sq_eq_sq₀ (rho_nonneg _) (norm_nonneg _), line_rho, ite_eq_left rfl]
    simp [cylinder, window, lower, upper, he, line_coord, and_comm]
  have hz : line j y t 2 = y 1 := by
    fin_cases j <;> first | rfl | contradiction
  have he : rho (line j y t) < R ↔ t^2 < R^2 - (y 0)^2 := by
    rw [← sq_lt_sq₀ (rho_nonneg _) hR.le, line_rho, ite_eq_right hj, lt_sub_iff_add_lt]
  simp only [cylinder, mem_ofPred_eq, hz, he, window, lower, upper, ite_eq_right hj, mem_Ioo]
  constructor
  · rintro ⟨hy, ht⟩
    have hl : 0 < R^2 - (y 0)^2 := (sq_nonneg t).trans_lt ht
    exact ⟨⟨hy, sub_pos.mp hl⟩, abs_lt.mp ((Real.lt_sqrt (abs_nonneg t)).mpr
      (by rwa [sq_abs]))⟩
  · rintro ⟨⟨hy, _⟩, ht⟩
    have hh := (Real.lt_sqrt (abs_nonneg t)).mp (abs_lt.mpr ht)
    rw [sq_abs] at hh
    exact ⟨hy, hh⟩

theorem ends_lt (hL : 0 < L) {j : Fin 3} {y : Plane} (hy : window R L j y) :
    lower R j y < upper R L j y := by
  unfold window at hy
  unfold lower upper
  split_ifs at * with hj
  · exact hL
  · have hp := Real.sqrt_pos.mpr (sub_pos.mpr hy.2)
    exact (neg_neg_of_pos hp).trans hp

theorem line_closed {t : ℝ} {j : Fin 3} {y : Plane} (hy : window R L j y) (ht :
    t ∈ Icc (lower R j y) (upper R L j y)) (hR : 0 < R) :
    rho (line j y t) ≤ R := by
  rw [← sq_le_sq₀ (rho_nonneg _) hR.le, line_rho]
  unfold window at hy
  unfold lower upper at ht
  split_ifs at * with hj
  · exact (sq_le_sq₀ (norm_nonneg _) hR.le).mpr hy.le
  · have hh := (sq_le_sq₀ (abs_nonneg t) (Real.sqrt_nonneg _)).mpr (abs_le.mpr ht)
    rw [sq_abs, Real.sq_sqrt (sub_pos.mpr hy.2).le] at hh
    linarith

open scoped Classical

/-- Signed outgoing flux by orthogonal projection of the two faces visible
along a coordinate axis. The curves where the cylinder faces meet have zero area. -/
def sliceFlux (R L : ℝ) (j : Fin 3) (g : Space → ℝ) : ℝ :=
  ∫ y : Plane, if window R L j y then
    g (line j y (upper R L j y)) - g (line j y (lower R j y)) else 0

/-- A one-dimensional FTC on almost every open chord. No regularity of g
on the cylinder axis is needed. -/
theorem chord_ftc (hR : 0 < R) (hL : 0 < L) (j : Fin 3) (g f : Space → ℝ)
    (hi : IntegrableOn f (cylinder R L))
    (hd : ∀ y : Plane, y 0 ≠ 0 → window R L j y →
      ∀ t ∈ Icc (lower R j y) (upper R L j y),
        HasDerivAt (fun s => g (line j y s)) (f (line j y t)) t) :
    (∫ x in cylinder R L, f x) = sliceFlux R L j g := by
  have hm := (cylinder_open R L).measurableSet
  let F := (cylinder R L).indicator f
  let ψ := (splitAt j).symm
  have hp : MeasurePreserving ψ := (splitAt_volume j).symm
  have hi' : Integrable (F ∘ ψ) ((volume : Measure ℝ).prod (volume : Measure Plane)) :=
    (hp.integrable_comp_emb ψ.measurableEmbedding).mpr
      ((integrable_indicator_iff hm).mpr hi)
  rw [← integral_indicator hm, ← hp.integral_comp ψ.measurableEmbedding F,
    Measure.volume_eq_prod, integral_prod_symm (fun x => F (ψ x)) hi', sliceFlux]
  apply integral_congr_ae
  filter_upwards [ae_transverse, hi'.prod_left_ae] with y hy hyi
  change (∫ t, F (line j y t)) = _
  by_cases hw : window R L j y
  · let J := Ioo (lower R j y) (upper R L j y)
    let f' := fun t => f (line j y t)
    have he : (fun t => F (line j y t)) = J.indicator f' := by
      ext t
      simp [F, indicator, line_mem hR, hw, J, f']
    rw [he, integral_indicator measurableSet_Ioo, ite_eq_left hw]
    change Integrable (fun t => F (line j y t)) at hyi
    rw [he, integrable_indicator_iff measurableSet_Ioo] at hyi
    have hab := ends_lt hL hw
    have hii : IntervalIntegrable f' volume (lower R j y) (upper R L j y) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le, IntegrableOn,
        ← restrict_Ioo_eq_restrict_Ioc]
      exact hyi
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd y hy hw t (by rwa [uIcc_of_le hab.le] at ht)) hii
  · simp [F, line_mem hR, hw]

end Nematic.Escape
