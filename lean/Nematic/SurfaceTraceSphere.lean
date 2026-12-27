-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SurfaceTraceDegree

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Matrix ContDiff Real
namespace Nematic.SurfaceTrace
open Colloid Global

open Metric

/-! A round inclusion needs only scalar Green and the existing spherical
degree formula. Integrating the coordinates recovers the surface area. -/

theorem Test.whole {φ : Space → ℝ} (hφ : Test φ) (i : Fin 3) :
    (∫ x, diff i φ x) = 0 := by
  obtain ⟨χ, hχ, hone⟩ := cutoff hφ.compact
  have hw : WeakPartial φ (diff i φ) i :=
    WeakPartial.of_smooth_off (countable_empty : (∅ : Set Space).Countable)
      (hφ.smooth.continuous.memLp_of_hasCompactSupport hφ.compact)
      ((hφ.partial i).smooth.continuous.memLp_of_hasCompactSupport (hφ.partial i).compact)
      (fun x _ => hφ.smooth.differentiable (by simp) x) (.of_forall fun _ => rfl)
  refine Eq.trans (integral_congr_ae ?_) (hw χ hχ.smooth hχ.compact)
  filter_upwards with x
  by_cases hx : x ∈ tsupport φ
  · have he : χ =ᶠ[𝓝 x] (fun _ => 1) := hone x hx
    simp [he.fderiv_eq, he.eq_of_nhds, diff]
  · simp [image_eq_zero_of_notMem_tsupport hx, diff, fderiv_of_notMem_tsupport ℝ hx]

variable {P : Surface} {c : Space} {R : ℝ} {deg : Degree}

/-- The scalar divergence theorem also holds on the bounded side,
with the reversed normal, even when given only on the exterior. -/
theorem inside_green (hp : Particle P) {φ : Space → ℝ} (ht : Test φ) (i : Fin 3) :
    (∫ x in closure P.body.region, diff i φ x) =
      ∫ x, φ x * P.body.ν x i ∂P.body.σ := by
  have h := ht.whole i
  rw [← integral_add_compl isClosed_closure.measurableSet
    ((ht.partial i).smooth.continuous.integrable_of_hasCompactSupport
      (ht.partial i).compact) (s := closure P.body.region)] at h
  have he := hp.green φ ht i
  simp only [Body.μ, Surface.ext, Pi.neg_apply, mul_neg, integral_neg] at he
  rw [he, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

/-- The divergence of x minus a constant is three. -/
theorem radial_integral (hp : Particle P) (c : Space) :
    (∫ x, ∑ i, (x i - c i) * P.body.ν x i ∂P.body.σ) =
      3 * volume.real (closure P.body.region) := by
  obtain ⟨χ, hχ, hone⟩ := cutoff P.bounded.isCompact_closure
  let φ (i : Fin 3) : Space → ℝ := (fun x => x i - c i) * χ
  have hφ (i : Fin 3) : Test (φ i) :=
    ⟨((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const).mul hχ.smooth,
      hχ.compact.mul_left⟩
  have he (i : Fin 3) :
      (∫ x, φ i x * P.body.ν x i ∂P.body.σ) = volume.real (closure P.body.region) := by
    rw [← inside_green hp (hφ i) i]
    calc
      _ = ∫ _ in closure P.body.region, (1 : ℝ) := by
        apply setIntegral_congr_fun isClosed_closure.measurableSet
        intro x hx
        have hh : φ i =ᶠ[𝓝 x] fun y => y i - c i := by
          filter_upwards [hone x hx] with y hy
          simp [φ, hy]
        have hl : HasFDerivAt (fun y : Space => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
        rw [diff, hh.fderiv_eq, (hl.sub_const (c i)).fderiv]
        simp [axisVector]
      _ = _ := by simp [Measure.real]
  have hi (i : Fin 3) : Integrable (fun x => φ i x * P.body.ν x i) P.body.σ := by
    simpa [Surface.ext] using (hp.integrable_normal_test (hφ i) i).neg
  calc
    _ = ∫ x, ∑ i, φ i x * P.body.ν x i ∂P.body.σ := by
      apply integral_congr_ae
      filter_upwards [P.supported] with x hx
      simp [φ, (hone x hx.1).self_of_nhds]
    _ = _ := by rw [integral_finsetSum _ (fun i _ => hi i)]; simp [he]

theorem sphere_area (hp : Particle P) (hball : P.body.region = ball c R) (hR : 0 < R) :
    P.body.σ.real univ = 4 * π * R^2 := by
  have hv := radial_integral hp c
  have hs : (∫ x, ∑ i, (x i - c i) * P.body.ν x i ∂P.body.σ) =
      R * P.body.σ.real univ := by
    calc
      _ = ∫ _ : Space, R ∂P.body.σ := by
        apply integral_congr_ae
        filter_upwards [P.supported] with x hx
        have he (i : Fin 3) : x i - c i = R * P.body.ν x i := by
          rw [ball_normal hball hR hx, radial, mul_div_cancel₀ _ hR.ne']
        simp_rw [he, mul_assoc, ← Finset.mul_sum]
        have hn : P.body.ν x ⬝ᵥ P.body.ν x = 1 := by
          rw [P.axis x hx]
          exact col_norm _ 2
        exact (congrArg (R * ·) hn).trans (mul_one _)
      _ = _ := by simp [mul_comm]
  rw [hs, hball, closure_ball c hR.ne', measureReal_def, measureReal_def, EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
    ENNReal.toReal_ofReal (by positivity)] at hv
  apply mul_left_cancel₀ hR.ne'
  rw [measureReal_def, hv]
  ring

theorem sphere_gaussBonnet (hp : Particle P) (hd : DegreeFormula deg)
    (hball : P.body.region = ball c R) (hR : 0 < R) : GaussBonnet deg P 0 := by
  let _ := hp.finite
  have he : (∫ x, P.gauss x ∂P.body.σ) = 4 * π := by
    calc
      _ = ∫ _ : Space, (1 / R * (1 / R)) ∂P.body.σ := by
        apply integral_congr_ae
        filter_upwards [P.supported] with x hx
        obtain ⟨h1, h2⟩ := ball_curvatures hball hR hx
        rw [Surface.gauss, h1, h2]
      _ = _ := by
        rw [integral_const, smul_eq_mul, sphere_area hp hball hR]
        field_simp
  exact ⟨by rw [ball_degree hd hball hR, he]; simp, by rw [he]; push_cast; ring⟩

/-- On a round body the defining function and connectedness required
in Particle can be constructed explicitly. -/
theorem Particle.of_ball (hball : P.body.region = ball c R) (hR : 0 < R)
    (ha : P.body.σ = surfaceArea P.body.region)
    (hg : ExteriorGauss P.body.region P.body.ν) : Particle P := by
  refine ⟨?_, ?_, ha, hg⟩
  · rw [hball, frontier_ball c hR.ne']
    apply isConnected_sphere _ _ hR.le
    rw [← Module.finrank_eq_rank]
    norm_num [Space]
  · let ρ := fun x : Space => (‖x - c‖^2 - R^2) / (2 * R)
    have hs : ContDiff ℝ ∞ (fun x : Space => x - c) := contDiff_id.sub contDiff_const
    refine ⟨ρ, ((hs.norm_sq ℝ).sub contDiff_const).div_const _, ?_, ?_⟩
    · rw [hball]
      ext x
      simp only [mem_ball, dist_eq_norm, mem_ofPred_eq, ρ, div_lt_iff₀ (by positivity : 0 < 2 * R),
        zero_mul, sub_neg]
      exact (sq_lt_sq₀ (norm_nonneg _) hR.le).symm
    · intro x hx i
      have hd := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).norm_sq.sub_const (R^2)).mul_const (2 * R)⁻¹
      rw [ball_normal hball hR hx, diff]
      unfold ρ
      simp_rw [div_eq_mul_inv]
      simp only [id_eq] at hd
      rw [hd.fderiv]
      simp [radial, axisVector, innerSL_apply_apply, PiLp.inner_apply]
      field_simp

/-- A connected closed particle boundary has strictly positive area.
This also rules out a zero surface measure in genus one. -/
theorem Particle.area_pos (hp : Particle P) : 0 < P.body.σ.real univ := by
  have hne : P.body.region.Nonempty :=
    closure_nonempty_iff.mp (hp.connected.nonempty.mono frontier_subset_closure)
  have hv : volume.real (closure P.body.region) ≠ 0 :=
    (measureReal_eq_zero_iff P.bounded.isCompact_closure.measure_lt_top.ne).not.mpr
      ((P.open_region.measure_pos volume hne).trans_le (measure_mono subset_closure)).ne'
  let _ := hp.finite
  have hσ : NeZero P.body.σ := by
    constructor
    intro he
    have h := radial_integral hp 0
    rw [he, integral_zero_measure] at h
    exact (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hv) h.symm
  exact measureReal_univ_pos

end Nematic.SurfaceTrace
