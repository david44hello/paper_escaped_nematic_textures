-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Colloid
public import Nematic.ScalarTest
public import Nematic.GlobalSmooth

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Matrix ContDiff Real
namespace Nematic.SurfaceTrace
open Colloid Global

/-! Scalar analysis on an open set. We first remove the exceptional points
locally, so the only approximation input is the usual scalar density theorem
for Sobolev functions with zero boundary values. -/

variable {U : Set Space} {f g : Space → ℝ} {G : Fin 3 → Space → ℝ}

theorem cutoff {K : Set Space} (hK : IsCompact K) :
    ∃ χ : Space → ℝ, Test χ ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Space)).mp hK.isBounded
  obtain ⟨χ, hχ, -, hs, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    Metric.isOpen_ball Metric.isClosed_closedBall
    (Metric.closedBall_subset_ball (show R < R + 1 by linarith) (x := (0 : Space)))
  refine ⟨χ, ⟨hχ, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (R + 1)) (hs ▸ Metric.ball_subset_closedBall)⟩, ?_⟩
  intro x hx
  filter_upwards [Metric.isOpen_ball.mem_nhds (hR hx)] with y hy
  exact (hone y).mp (Metric.ball_subset_closedBall hy)

private theorem mul_lp (hU : IsOpen U) (hf : MemLp f 2 (volume.restrict U))
    (hg : Test g) (hz : ∀ x ∉ U, g x = 0) :
    MemLp (fun x => f x * g x) 2 := by
  have h : MemLp g ⊤ := hg.smooth.continuous.memLp_of_hasCompactSupport hg.compact
  have h' : MemLp (U.indicator f) 2 :=
    (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hf
  apply (h'.mul h).ae_eq
  filter_upwards with x
  by_cases hx : x ∈ U <;> simp [hx, hz]

/-- Multiply by the interior test before applying whole-space removability.
A second cutoff tests the resulting compactly supported derivative against one. -/
theorem interior_of_smooth_off (hU : IsOpen U) {A : Set Space} (hA : A.Countable)
    (hf : MemLp f 2 (volume.restrict U)) (hg : ∀ i, MemLp (G i) 2 (volume.restrict U))
    (hd : ∀ x ∈ U \ A, DifferentiableAt ℝ f x)
    (he : ∀ x ∈ U \ A, ∀ i, G i x = diff i f x) :
    Interior U f G := by
  refine ⟨hf, hg, ?_⟩
  intro φ hφ hs i
  let w := fun x => f x * diff i φ x + G i x * φ x
  have hz (x : Space) (hx : x ∉ tsupport φ) : φ x = 0 ∧ diff i φ x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hx, by simp [diff, fderiv_of_notMem_tsupport ℝ hx]⟩
  have hw : MemLp w 2 :=
    (mul_lp hU hf (hφ.partial i) (fun x hx => (hz x (mt (@hs x) hx)).2)).add
      (mul_lp hU (hg i) hφ (fun x hx => (hz x (mt (@hs x) hx)).1))
  have hu : MemLp (fun x => f x * φ x) 2 :=
    mul_lp hU hf hφ (fun x hx => (hz x (mt (@hs x) hx)).1)
  have hder (x : Space) (hx : x ∉ A) :
      DifferentiableAt ℝ (fun y => f y * φ y) x ∧
      w x = diff i (fun y => f y * φ y) x := by
    by_cases ht : x ∈ tsupport φ
    · have hh := hd x ⟨hs ht, hx⟩
      have hh' := hφ.smooth.differentiable (by simp) x
      refine ⟨hh.mul hh', ?_⟩
      simp [w, he x ⟨hs ht, hx⟩, diff, show (fun y => f y * φ y) = f * φ from rfl, fderiv_mul hh hh', mul_comm]
    · have hc : (fun y => f y * φ y) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds ht] with y hy
        simp [(hz y hy).1]
      refine ⟨(differentiableAt_const _).congr_of_eventuallyEq hc, ?_⟩
      simp [w, (hz x ht).1, fderiv_of_notMem_tsupport ℝ ht, diff, hc.fderiv_eq]
  have hwk : WeakPartial (fun y => f y * φ y) w i :=
    WeakPartial.of_smooth_off hA hu hw (fun x hx => (hder x hx).1)
      ((hA.ae_notMem volume).mono fun x hx => (hder x hx).2)
  obtain ⟨χ, hχ, hone⟩ := cutoff hφ.compact
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  · refine Eq.trans (integral_congr_ae ?_) (hwk χ hχ.smooth hχ.compact)
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · have h1 : χ =ᶠ[𝓝 x] (fun _ => 1) := hone x hx
      simp [h1.fderiv_eq, h1.eq_of_nhds, w]
    · simp [w, (hz x hx).1, (hz x hx).2]
  · filter_upwards with x hx
    obtain ⟨h1, h2⟩ := hz x (mt (@hs x) hx)
    simp [h1, h2]

variable {u v : ℕ → Space → ℝ}

theorem Strong.fixed (hf : MemLp f 2 (volume.restrict U)) : Strong U (fun _ => f) f :=
  ⟨fun _ => hf, hf, tendsto_const_nhds⟩

theorem Strong.add_back (hu : Strong U u (f - g)) (hg : MemLp g 2 (volume.restrict U)) :
    Strong U (fun n => u n + g) f := by
  have hf : MemLp f 2 (volume.restrict U) := by simpa using hu.lim.add hg
  refine ⟨fun n => (hu.seq n).add hg, hf, ?_⟩
  have he : hu.lim.toLp (f - g) + hg.toLp g = hf.toLp f := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => sub_add_cancel _ _)
  rw [← he]
  exact (hu.conv.add (tendsto_const_nhds (x := hg.toLp g))).congr'
    (Eventually.of_forall fun n => ((hu.seq n).toLp_add hg).symm)

private theorem inner_eq {μ : Measure Space} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

theorem Strong.pair (hu : Strong U u f) (hv : Strong U v g) :
    Tendsto (fun n => ∫ x in U, u n x * v n x) atTop (𝓝 (∫ x in U, f x * g x)) := by
  have h := hu.conv.inner (𝕜 := ℝ) hv.conv
  simp_rw [inner_eq] at h
  exact h

/-- Ordinary scalar Gauss formula on smooth compactly supported tests. -/
def Green (D : Body) : Prop :=
  ∀ (φ : Space → ℝ), Test φ → ∀ i,
    (∫ x, diff i φ x ∂D.μ) = ∫ x, φ x * D.ν x i ∂D.σ

theorem product_diff (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Space) :
    diff i (f * g) x = f x * diff i g x + diff i f x * g x := by
  simp [diff, fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    mul_comm]

theorem smooth_green {D : Body} (hD : Green D) (hf : ContDiff ℝ ∞ f) (hg : Test g) (i : Fin 3) :
    (∫ x, f x * diff i g x + diff i f x * g x ∂D.μ) =
      ∫ x, f x * g x * D.ν x i ∂D.σ := by
  have h := hD (f * g) ⟨hf.mul hg.smooth, hg.compact.mul_left⟩ i
  simp_rw [product_diff hf hg.smooth] at h
  exact h

end Nematic.SurfaceTrace
