-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesLayer

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

open Real (smoothTransition)
open Real.smoothTransition

/-- An explicit smooth ramp. The only analysis needed is FTC. -/
def ramp (x : ℝ) := ∫ t in (0:ℝ)..x, smoothTransition t

lemma ramp_deriv (x : ℝ) : HasDerivAt ramp (smoothTransition x) x :=
  intervalIntegral.integral_hasDerivAt_right (smoothTransition.continuous.intervalIntegrable _ _)
    smoothTransition.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    smoothTransition.continuousAt

lemma ramp_smooth : ContDiff ℝ ∞ ramp := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (ramp_deriv x).differentiableAt, ?_⟩
  rw [show deriv ramp = smoothTransition from funext fun x => (ramp_deriv x).deriv]
  exact smoothTransition.contDiff

lemma ramp_low {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := by
  unfold ramp
  rw [intervalIntegral.integral_symm]
  have h : EqOn smoothTransition (fun _ => (0:ℝ)) (uIcc x 0) := by
    rw [uIcc_of_le hx]
    exact fun _ ht => zero_of_nonpos ht.2
  rw [intervalIntegral.integral_congr h]
  simp

lemma ramp_range {x : ℝ} (hx : 0 ≤ x) : ramp x ∈ Icc 0 x := by
  constructor
  · exact intervalIntegral.integral_nonneg hx (fun _ _ => nonneg _)
  have h := intervalIntegral.integral_mono_on hx
    (smoothTransition.continuous.intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume) (c := (1:ℝ))) (fun t _ => le_one t)
  simpa [ramp] using h

def offset := 1 - ramp 1

lemma offset_range : offset ∈ Icc 0 1 := by
  have h := ramp_range zero_le_one
  unfold offset
  constructor <;> linarith [h.1,h.2]

lemma ramp_high {x : ℝ} (hx : 1 ≤ x) : ramp x = x - offset := by
  have h : EqOn smoothTransition (fun _ => (1:ℝ)) (uIcc 1 x) := by
    rw [uIcc_of_le hx]
    exact fun _ ht => one_of_one_le ht.1
  unfold offset ramp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (smoothTransition.continuous.intervalIntegrable 0 1)
    (smoothTransition.continuous.intervalIntegrable 1 x),
    intervalIntegral.integral_congr h, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma ramp_close {x : ℝ} (hx : 0 ≤ x) : x - 1 ≤ ramp x ∧ ramp x ≤ x := by
  refine ⟨?_, (ramp_range hx).2⟩
  rcases le_total x 1 with h|h
  · linarith [(ramp_range hx).1]
  · rw [ramp_high h]; linarith [offset_range.2]

lemma deriv_bounded {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ x, x ≤ 0 → f x = f 0) (h1 : ∀ x, 1 ≤ x → f x = f 1) :
    ∃ B : ℝ, ∀ x, |deriv f x| ≤ B ∧ |x*deriv f x| ≤ B := by
  have hc := hf.continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  by_cases hh : x ∈ Icc (0:ℝ) 1
  · have ho : |deriv f x| ≤ max B 0 := (hB x hh).trans (le_max_left ..)
    refine ⟨ho, ?_⟩
    rw [abs_mul, abs_of_nonneg hh.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans ho
  have hn : deriv f x = 0 := by
    rcases lt_or_ge x 0 with h|h
    · have he : f =ᶠ[𝓝 x] fun _ => f 0 := by
        filter_upwards [gt_mem_nhds h] with y hy using h0 y hy.le
      rw [he.deriv_eq, deriv_const]
    · have hh' : 1 < x := not_le.mp (fun he => hh ⟨h,he⟩)
      have he : f =ᶠ[𝓝 x] fun _ => f 1 := by
        filter_upwards [lt_mem_nhds hh'] with y hy using h1 y hy.le
      rw [he.deriv_eq, deriv_const]
  simp [hn]

def standardCut : Cutoff := by
  let f (x : ℝ) := 1 - smoothTransition (4*x-1)
  have hs : ContDiff ℝ ∞ f := contDiff_const.sub (smoothTransition.contDiff.comp (by fun_prop))
  have h0 (x : ℝ) (h : x ≤ 1/4) : f x = 1 := by
    unfold f; rw [zero_of_nonpos (by linarith : 4*x-1 ≤ 0), sub_zero]
  have h1 (x : ℝ) (h : 1/2 ≤ x) : f x = 0 := by
    unfold f; rw [one_of_one_le (by linarith : 1 ≤ 4*x-1), sub_self]
  have hb := deriv_bounded hs (fun x h => (h0 x (by linarith)).trans (h0 _ (by norm_num)).symm)
    (fun x h => (h1 x (by linarith)).trans (h1 _ (by norm_num)).symm)
  refine ⟨f,hs,h0,h1,?_,hb.choose,fun x => (hb.choose_spec x).2⟩
  intro x
  unfold f
  rw [abs_of_nonneg (sub_nonneg.mpr (le_one _))]
  exact sub_le_self _ (nonneg _)

def standardSwitch : Switch := by
  let f (x : ℝ) := smoothTransition (2*x-1/2)
  have hs : ContDiff ℝ ∞ f := smoothTransition.contDiff.comp (by fun_prop)
  have h0 (x : ℝ) (h : x ≤ 1/8) : f x = 0 := zero_of_nonpos (by linarith)
  have h1 (x : ℝ) (h : 7/8 ≤ x) : f x = 1 := one_of_one_le (by linarith)
  have hb := deriv_bounded hs (fun x h => (h0 x (by linarith)).trans (h0 _ (by norm_num)).symm)
    (fun x h => (h1 x (by linarith)).trans (h1 _ (by norm_num)).symm)
  exact ⟨f,hs,h0,h1,fun _ => ⟨nonneg _,le_one _⟩,hb.choose,fun x => (hb.choose_spec x).1⟩

def taperBase (x : ℝ) :=
  x + ramp (8*x-4)/8 - ramp (8*x-(6-offset/2))/4
def taperSpeed (x : ℝ) :=
  1 + smoothTransition (8*x-4) - 2*smoothTransition (8*x-(6-offset/2))

lemma taper_smooth : ContDiff ℝ ∞ taperBase :=
  (contDiff_id.add ((ramp_smooth.comp (by fun_prop)).div_const _)).sub
    ((ramp_smooth.comp (by fun_prop)).div_const _)

lemma taper_deriv (x : ℝ) : HasDerivAt taperBase (taperSpeed x) x := by
  have h (a : ℝ) : HasDerivAt (fun t => ramp (8*t-a)) (smoothTransition (8*x-a)*8) x := by
    apply (ramp_deriv _).comp x (h := fun t => 8*t-a)
    simpa using ((hasDerivAt_id' x).const_mul 8).sub_const a
  convert ((hasDerivAt_id' x).add ((h 4).div_const 8)).sub
    ((h (6-offset/2)).div_const 4) using 1
  · rfl
  · unfold taperSpeed; ring

lemma taper_bound (x : ℝ) : taperSpeed x ∈ Icc 0 2 := by
  have h := smoothTransition.monotone
    (show 8*x-(6-offset/2) ≤ 8*x-4 by linarith [offset_range.2])
  unfold taperSpeed
  constructor <;> linarith [le_one (8*x-4), nonneg (8*x-(6-offset/2))]

lemma taper_low {x : ℝ} (h : x ≤ 1/2) : taperBase x = x := by
  rw [taperBase, ramp_low (by linarith : 8*x-4 ≤ 0),
    ramp_low (by linarith [offset_range.2] : 8*x-(6-offset/2) ≤ 0)]
  ring

lemma taper_high {x : ℝ} (h : 1 ≤ x) : taperBase x = 1 ∧ taperSpeed x = 0 := by
  have h1 : 1 ≤ 8*x-4 := by linarith
  have h2 : 1 ≤ 8*x-(6-offset/2) := by linarith [offset_range.1]
  rw [taperBase, ramp_high h1, ramp_high h2, taperSpeed, one_of_one_le h1, one_of_one_le h2]
  constructor <;> ring

lemma taper_range {x : ℝ} (h : 0 < x) : taperBase x ∈ Ioc 0 1 := by
  have hm := monotone_of_hasDerivAt_nonneg taper_deriv (fun x => (taper_bound x).1)
  constructor
  · rcases le_total x (1/2) with hh|hh
    · rwa [taper_low hh]
    · exact lt_of_lt_of_le (by rw [taper_low le_rfl]; norm_num) (hm hh)
  · rcases le_total x 1 with hh|hh
    · exact (hm hh).trans (taper_high le_rfl).1.le
    · exact (taper_high hh).1.le

def standardTaper {L δ : ℝ} (hd : 0 < δ) (hl : 2*δ < L) : Taper L δ := by
  let f := fun z => taperBase (z/δ) + taperBase ((L-z)/δ) - 1
  have he (z : ℝ) : deriv f z = (taperSpeed (z/δ)-taperSpeed ((L-z)/δ))/δ := by
    have h1 := (taper_deriv _).comp z ((hasDerivAt_id' z).div_const δ)
    have h2 := (taper_deriv _).comp z (((hasDerivAt_id' z).const_sub L).div_const δ)
    convert ((h1.add h2).sub_const 1).deriv using 1
    · rfl
    · ring
  refine ⟨f,?_,?_,?_,?_,?_,?_⟩
  · exact ((taper_smooth.comp (contDiff_id.div_const _)).add
      (taper_smooth.comp ((contDiff_const.sub contDiff_id).div_const _))).sub contDiff_const
  · intro z hz
    unfold f
    rcases le_total z δ with h|h
    · rw [(taper_high (x := (L-z)/δ) (by rw [one_le_div hd]; linarith)).1,
        add_sub_cancel_right]
      exact taper_range (div_pos hz.1 hd)
    · rw [(taper_high ((one_le_div hd).mpr h)).1, add_comm, add_sub_cancel_right]
      exact taper_range (div_pos (sub_pos.mpr hz.2) hd)
  · intro z _
    rw [he, abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right (abs_sub_le_iff.mpr (by
      have h1 := taper_bound (z/δ)
      have h2 := taper_bound ((L-z)/δ)
      constructor <;> linarith [h1.1,h1.2,h2.1,h2.2])) hd.le
  · intro z hz
    unfold f
    rw [taper_low ((div_le_iff₀ hd).mpr (by linarith : z ≤ 1/2*δ)),
      (taper_high (x := (L-z)/δ) (by rw [one_le_div hd]; linarith)).1, add_sub_cancel_right]
  · intro z hz
    unfold f
    rw [taper_low ((div_le_iff₀ hd).mpr (by linarith : L-z ≤ 1/2*δ)),
      (taper_high (x := z/δ) (by rw [one_le_div hd]; linarith)).1, add_comm, add_sub_cancel_right]
  · intro z hz
    obtain ⟨hl1,hl2⟩ := taper_high ((one_le_div hd).mpr hz.1)
    obtain ⟨hr1,hr2⟩ := taper_high (x := (L-z)/δ) (by rw [one_le_div hd]; linarith [hz.2])
    rw [he, hl2, hr2]
    simp [f,hl1,hr1]
end Nematic.Tubes
