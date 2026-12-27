-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapeArc

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology

namespace Nematic.Cylinder
open RelativeDegree

/-! The scalar disk divergence formula by coordinate chords.
The angular projection lemmas identify the difference between the two
endpoints with the normal component times the project's arclength. -/

namespace DiskChord

open Escape (spanR)

private def point (s t : ℝ) : Plane := !₂[s,t]

private def chord (i : Fin 2) (t s : ℝ) : Plane :=
  if i = 0 then point s t else point t s

private theorem point_cont {X : Type} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => point (f x) (g x)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun x => ![f x, g x]) ?_
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf
  · exact hg

private theorem chord_cont (i : Fin 2) (t : ℝ) : Continuous (chord i t) := by
  fin_cases i
  · exact point_cont continuous_id continuous_const
  · exact point_cont continuous_const continuous_id

private theorem chord_sq (i : Fin 2) (t s : ℝ) : ‖chord i t s‖ ^ 2 = s ^ 2 + t ^ 2 := by
  fin_cases i <;> simp [chord, point, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, add_comm]

private theorem on_chord {R : ℝ} (hr : 0 < R) (i : Fin 2) (t s : ℝ) :
    chord i t s ∈ disk R ↔ s ∈ Ioo (-spanR R t) (spanR R t) := by
  rw [disk, mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hr.le, chord_sq,
    mem_Ioo, ← abs_lt, spanR, Real.lt_sqrt (abs_nonneg _), sq_abs, lt_sub_iff_add_lt]

private theorem in_closure {R t : ℝ} (hr : 0 < R) (ht : t ∈ Ioo (-R) R) (i : Fin 2) :
    MapsTo (chord i t) (Icc (-spanR R t) (spanR R t)) (Metric.closedBall 0 R) := by
  intro s hs
  have hp := (sq_lt_sq₀ (abs_nonneg t) hr.le).mpr (abs_lt.mpr ht)
  rw [sq_abs] at hp
  have hh := (sq_le_sq₀ (abs_nonneg s) (Real.sqrt_nonneg _)).mpr (abs_le.mpr hs)
  rw [sq_abs, Real.sq_sqrt (sub_nonneg.mpr hp.le)] at hh
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) hr.le, chord_sq]
  exact le_sub_iff_add_le.mp hh

private theorem chord_deriv {R : ℝ} {u x y : Plane → ℝ} (hu : Regular R u x y)
    (i : Fin 2) (t s : ℝ) (hs : chord i t s ∈ disk R) :
    HasDerivAt (fun r => u (chord i t r)) (![x (chord i t s), y (chord i t s)] i) s := by
  let v : Plane := EuclideanSpace.single i 1
  have he (r : ℝ) : line (chord i t s) v (r - s) = chord i t r := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [line, v, chord, point]
  have hd := hu.2.2.2 (chord i t s) hs v
  have hs' := HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact hd :
    HasDerivAt (fun r => u (line (chord i t s) v r))
      (v 0 * x (chord i t s) + v 1 * y (chord i t s)) (s - s))
  simp_rw [he] at hs'
  fin_cases i <;> simpa [v] using hs'

private theorem fubini (i : Fin 2) {f : Plane → ℝ} (hf : Integrable f) :
    (∫ q, f q) = ∫ t, ∫ s, f (chord i t s) := by
  let e := Escape.unpack.symm
  have hp : MeasurePreserving e := Escape.unpack_volume.symm
  have hi : Integrable (f ∘ e) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (hp.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [← hp.integral_comp e.measurableEmbedding f, Measure.volume_eq_prod]
  fin_cases i
  · exact integral_prod_symm _ hi
  · exact integral_prod _ hi

private theorem chord_integral {R : ℝ} (hr : 0 < R) {u x y : Plane → ℝ} (hu : Regular R u x y)
    (i : Fin 2) :
    (∫ q, ![x q, y q] i ∂area R) =
      ∫ t in Ioo (-R) R, u (chord i t (spanR R t)) - u (chord i t (-spanR R t)) := by
  let f := fun q => ![x q, y q] i
  have hc : ContinuousOn f (Metric.closedBall 0 R) := by
    fin_cases i
    · exact hu.2.1
    · exact hu.2.2.1
  have hi : IntegrableOn f (disk R) :=
    (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  rw [area, ← integral_indicator (show MeasurableSet (disk R) from measurableSet_ball),
    fubini i (f := (disk R).indicator f) ((integrable_indicator_iff measurableSet_ball).mpr hi),
    ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  let a := spanR R t
  have he : (fun s => (disk R).indicator f (chord i t s)) =
      (Ioo (-a) a).indicator (fun s => f (chord i t s)) := by
    funext s
    simp only [indicator, on_chord hr, a]
  change (∫ s, (disk R).indicator f (chord i t s)) = _
  rw [he, integral_indicator measurableSet_Ioo]
  by_cases ht : t ∈ Ioo (-R) R
  · have ha : -a ≤ a := neg_le_self (Real.sqrt_nonneg _)
    have hm := in_closure hr ht i
    rw [indicator_of_mem ht, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ha]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha
      (hu.1.comp (chord_cont i t).continuousOn hm)
      (fun s hs => chord_deriv hu i t s ((on_chord hr i t s).mpr hs))
      ((hc.comp (chord_cont i t).continuousOn hm).intervalIntegrable_of_Icc ha)
  · have hle : R ≤ |t| := le_of_not_gt fun h => ht (abs_lt.mp h)
    have hs := (sq_le_sq₀ hr.le (abs_nonneg t)).mpr hle
    rw [sq_abs] at hs
    have ha : a = 0 := Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hs)
    rw [indicator_of_notMem ht, ha]
    simp

private theorem projection {R : ℝ} (hr : 0 < R) {g : Plane → ℝ} (hg : Continuous g)
    (i : Fin 2) :
    R * (∫ p, g (rim R p) * p.val i ∂arc) =
      ∫ t in Ioo (-R) R, g (chord i t (spanR R t)) - g (chord i t (-spanR R t)) := by
  let F := fun p : Plane => g (R • p) * p i
  have hF : Continuous F := by unfold F; fun_prop
  let f := fun s t => g (point s t)
  have hf : Continuous (Function.uncurry f) := hg.comp (point_cont continuous_fst continuous_snd)
  change R * (∫ p : RelativeDegree.Circle, F p.val ∂arc) = _
  rw [Escape.arc_integral hF, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity), ← intervalIntegral.integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have he (θ : ℝ) : R • Escape.unitCircle θ = point (R * Real.cos θ) (R * Real.sin θ) := by
    ext j
    fin_cases j <;> rfl
  fin_cases i
  · refine Eq.trans ?_ (Escape.circle_cos hr f hf)
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [F, he, f]
    change R * (_ * Real.cos θ) = _
    ring
  · refine Eq.trans ?_ (Escape.circle_sin hr f hf)
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [F, he, f]
    change R * (_ * Real.sin θ) = _
    ring

end DiskChord

/-- Scalar divergence formula for one coordinate of a C¹ function on a
closed disk, using the unscaled cone measure on the unit circle. -/
theorem diskGauss {R : ℝ} (hr : 0 < R) {u x y : Plane → ℝ} (hu : Regular R u x y)
    (i : Fin 2) : (∫ q, ![x q, y q] i ∂area R) = R * ∫ p, u (rim R p) * p.val i ∂arc := by
  let K := Metric.closedBall (0 : Plane) R
  let v : C(K, ℝ) := ⟨K.domRestrict u, continuousOn_iff_continuous_domRestrict.mp hu.1⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq Metric.isClosed_closedBall v
  have he (q : Plane) (hq : q ∈ K) : g q = u q :=
    DFunLike.congr_fun hg (⟨q, hq⟩ : K)
  have hwall (p : RelativeDegree.Circle) : u (rim R p) = g (rim R p) :=
    (he _ (mem_closedBall_zero_iff.mpr (rim_norm hr p).le)).symm
  simp_rw [hwall]
  rw [DiskChord.projection hr g.continuous, DiskChord.chord_integral hr hu]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hm := DiskChord.in_closure hr ht i
  have ha : -Escape.spanR R t ≤ Escape.spanR R t := neg_le_self (Real.sqrt_nonneg _)
  dsimp only
  rw [he _ (hm (right_mem_Icc.mpr ha)), he _ (hm (left_mem_Icc.mpr ha))]

end Nematic.Cylinder
