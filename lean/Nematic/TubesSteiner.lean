-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesCoarea

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

lemma height_ne_ae : ∀ᵐ x : Space, height x ≠ 0 := by
  let K := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap
  have hn : K ≠ ⊤ := by
    intro h
    have hh : (EuclideanSpace.single (2:Fin 3) (1:ℝ)) ∈ K := by rw [h]; trivial
    change (EuclideanSpace.single (2:Fin 3) (1:ℝ)) 2 = 0 at hh
    simp [EuclideanSpace.single] at hh
  exact ae_iff.mpr (measure_mono_null (fun _ h => not_not.mp h) (Measure.addHaar_submodule volume K hn))

lemma tip_sub (x : Space) (L : ℝ) : height (x-tip L) = height x-L := by
  simp [height,tip,EuclideanSpace.single]

lemma dist_left {L : ℝ} (hL : 0 < L) {x : Space} (h : height x ≤ 0) :
    distSeg L x = ‖x‖ := by
  rw [distSeg,max_eq_left (show height x-L ≤ -height x by linarith),
    max_eq_right (by linarith : 0 ≤ -height x), neg_sq, radius,
    Real.sq_sqrt (by positivity), EuclideanSpace.norm_eq]
  simp [height,Fin.sum_univ_succ,add_assoc]

lemma dist_right {L : ℝ} (hL : 0 < L) {x : Space} (h : L ≤ height x) :
    distSeg L x = ‖x-tip L‖ := by
  rw [distSeg,max_eq_right (show -height x ≤ height x-L by linarith),
    max_eq_right (by linarith : 0 ≤ height x-L), radius,
    Real.sq_sqrt (by positivity), EuclideanSpace.norm_eq]
  simp [height,Fin.sum_univ_succ,add_assoc,tip,EuclideanSpace.single,PiLp.single_apply]

/-- Split the capsule into a cylinder and two translated half-balls. -/
lemma split_caps {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ)
    (hb : Integrable (fun x : Space => g ‖x‖))
    (hc : Integrable (slab 0 L (fun _ => g))) :
    Integrable (fun x => g (distSeg L x)) ∧
    (∫ x, g (distSeg L x)) = (∫ x, slab 0 L (fun _ => g) x) + ∫ x : Space, g ‖x‖ := by
  let H := {x : Space | 0 ≤ height x}
  have hm : MeasurableSet H := isClosed_le continuous_const height_cont |>.measurableSet
  let f := fun x : Space => g ‖x‖
  let p := H.indicator f
  let m := Hᶜ.indicator f
  have ip : Integrable p := hb.indicator hm
  have im : Integrable m := hb.indicator hm.compl
  have he : (fun x => g (distSeg L x)) =ᵐ[volume]
      (fun x => slab 0 L (fun _ => g) x + (m x + p (x-tip L))) := by
    filter_upwards [height_ne_ae] with x hx
    have hm' : x ∈ Hᶜ ↔ ¬ 0 ≤ height x := Iff.rfl
    have hp' : x-tip L ∈ H ↔ L ≤ height x := by
      change 0 ≤ height (x-tip L) ↔ _
      rw [tip_sub, sub_nonneg]
    simp only [slab,m,p,indicator,hm',hp',mem_Ioo,f]
    rcases lt_or_ge (height x) 0 with h|h
    · simp [h.not_ge,h.not_gt,not_le.mpr (h.trans hL),dist_left hL h.le]
    · rcases lt_or_ge (height x) L with hz|hz
      · simp [h,lt_of_le_of_ne h (Ne.symm hx),hz,hz.not_ge,dist_eq (x := x) ⟨h,hz.le⟩]
      · simp [h,hz,hz.not_gt,dist_right hL hz]
  have it := ip.comp_sub_right (tip L)
  refine ⟨(hc.add (im.add it)).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hc (show Integrable (fun y => m y + p (y-tip L)) from im.add it), integral_add im it,
    integral_sub_right_eq_self, ← integral_add im ip]
  have hs (x : Space) : m x + p x = f x := by
    by_cases h : x ∈ H <;> simp [m,p,h]
  simp_rw [hs]
  rfl

lemma shell_indicator {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun r => f r * (Icc a b).indicator g r) (Ioi 0) ∧
    (∫ r in Ioi (0:ℝ), f r * (Icc a b).indicator g r) = ∫ r in a..b, f r * g r := by
  have he : (fun r => f r * (Icc a b).indicator g r) =
      (Icc a b).indicator (fun r => f r*g r) := by
    funext r
    by_cases h : r ∈ Icc a b <;> simp only [h, indicator_of_mem, indicator_of_notMem, mul_zero,
      not_false_eq_true]
  rw [he]
  constructor
  · exact ((integrable_indicator_iff measurableSet_Icc).mpr
      ((hf.continuousOn.mul hg).integrableOn_Icc)).integrableOn
  · rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (show Icc a b ⊆ Ioi 0 from fun _ h => ha.trans_le h.1),
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

theorem steiner_formula {L : ℝ} (hl : 0 < L) : SteinerFormula L := by
  intro a b g ha hab hg
  let G := (Icc a b).indicator g
  have hm : Measurable G := by
    have he : G = (Icc a b).indicator (fun r => g (min b (max a r))) := by
      funext r
      by_cases h : r ∈ Icc a b
      · rw [show G r = g r from indicator_of_mem h _, indicator_of_mem h,
          max_eq_right h.1, min_eq_right h.2]
      · exact (indicator_of_notMem h _).trans (indicator_of_notMem h _).symm
    rw [he]
    exact (hg.comp_continuous (by fun_prop : Continuous (fun r => min b (max a r)))
      (fun _ => ⟨le_min hab (le_max_left ..), min_le_left ..⟩)).measurable.indicator measurableSet_Icc
  obtain ⟨i1,h1⟩ := shell_indicator ha hab hg (show Continuous (fun r : ℝ => 2*π*r) by fun_prop)
  obtain ⟨i2,h2⟩ := shell_indicator ha hab hg (show Continuous (fun r : ℝ => r^2) by fun_prop)
  obtain ⟨ic,hc⟩ := polar_formula 0 L (fun _ => 1) (fun _ => G) (fun r => 2*π*r*G r)
    hl.le contDiffOn_const (fun _ _ => zero_lt_one) (hm.comp measurable_snd)
    (fun _ _ _ _ => by simp) i1
  have ib : Integrable (fun x : Space => G ‖x‖) := by
    rw [integrable_fun_norm_addHaar]
    simpa [Space, smul_eq_mul] using i2
  obtain ⟨hi,he⟩ := split_caps hl G ib ic
  refine ⟨hi,he.trans ?_⟩
  have hb : (volume : Measure Space).real (Metric.ball 0 1) = π*4/3 := by
    simp [Space,Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]
  rw [hc, sub_zero, integral_fun_norm_addHaar, hb]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  unfold G
  rw [h1,h2]
  have hi1 := ((show Continuous (fun r : ℝ => 2*π*r) by fun_prop).continuousOn.mul
    hg).intervalIntegrable_of_Icc (μ := volume) hab
  have hi2 := ((show Continuous (fun r : ℝ => r^2) by fun_prop).continuousOn.mul
    hg).intervalIntegrable_of_Icc (μ := volume) hab
  change IntervalIntegrable (fun r => 2*π*r*g r) volume a b at hi1
  change IntervalIntegrable (fun r => r^2*g r) volume a b at hi2
  calc
    _ = ∫ r in a..b, L*(2*π*r*g r) + 4*π*(r^2*g r) := by
      rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
        intervalIntegral.integral_const_mul L, intervalIntegral.integral_const_mul (4*π)]
      ring
    _ = _ := by apply intervalIntegral.integral_congr; intro r _; dsimp; ring

end Nematic.Tubes
