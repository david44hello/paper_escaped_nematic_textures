-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.ColloidWitness

@[expose] public section

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Real Topology ContDiff
namespace Nematic
namespace Colloid

variable {deg : Degree} {P : Surface} {d : Director} {A : Finset Space}
  {g : ℕ} {c : Space} {R D r : ℝ}

/-- For a ball, the support inequality applied to c + Rν gives the
outward radial normal. No choice of coordinates at c is needed. -/
theorem ball_normal (hs : P.body.region = ball c R) (hR : 0 < R) :
    EqOn P.body.ν (radial c R) (frontier P.body.region) := by
  intro x hx
  let n : Space := WithLp.toLp 2 (P.body.ν x)
  have hn : ‖n‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2]
    simpa [n, P.axis x hx, Fin.sum_univ_succ, Real.norm_eq_abs, add_assoc] using (P.basis x).unit
  have hxR := hx
  rw [hs, frontier_ball c hR.ne', mem_sphere, dist_eq_norm] at hxR
  have hnR : ‖R • n‖ = R := by simp [norm_smul, hn, abs_of_pos hR]
  have hy : c + R • n ∈ closure P.body.region := by
    rw [hs, closure_ball c hR.ne', mem_closedBall, dist_eq_norm, add_sub_cancel_left, hnR]
  have hsup : inner ℝ n (c + R • n - x) ≤ 0 :=
    P.support (by rw [hs]; exact convex_ball _ _) x hx _ hy
  rw [show c + R • n - x = R • n - (x - c) by abel, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hn] at hsup
  have he : R • n = x - c := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq_real, hnR, hxR, real_inner_smul_left]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hR.le hsup]
  funext i
  apply (eq_div_iff hR.ne').mpr
  have hi := congrArg (fun z : Space => z i) he
  change P.body.ν x i * R = x i - c i
  rw [mul_comm]
  exact hi

/-- Derivative of an affine homothety along each unit principal direction. -/
theorem tang_radial (P : Surface) {x : Space} (hx : x ∈ frontier P.body.region)
    (c : Space) (R : ℝ) (i : Fin 3) (hi : i ≠ 2) :
    P.tang (radial c R) x i i = 1 / R := by
  have hv (l : Fin 3) : deriv (fun t => radial c R (P.curve x i t) l) 0 =
      (P.basis x).O l i / R :=
    (((P.velocity x hx i hi l).sub_const (c l)).div_const R).deriv
  have he := congrArg (fun M : Mat => M i i) (P.basis x).ortho
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at he
  simp only [Surface.tang, Matrix.of_apply, hv, ← mul_div_assoc, ← Finset.sum_div, he]

theorem ball_curvatures (hs : P.body.region = ball c R) (hR : 0 < R)
    {x : Space} (hx : x ∈ frontier P.body.region) :
    P.κ₁ x = 1 / R ∧ P.κ₂ x = 1 / R := by
  rw [← (P.shape hx).1, ← (P.shape hx).2, P.locality _ _ (ball_normal hs hR) x hx]
  exact ⟨tang_radial P hx c R 0 (by decide), tang_radial P hx c R 1 (by decide)⟩

theorem ball_degree (hdeg : DegreeFormula deg) (hs : P.body.region = ball c R) (hR : 0 < R) :
    deg.val P.body.region P.body.ν = 1 := by
  rw [deg.congr (ball_normal hs hR), hs, radial_degree hdeg c hR]

theorem ball_genus (hdeg : DegreeFormula deg) (hg : GaussBonnet deg P g)
    (hs : P.body.region = ball c R) (hR : 0 < R) :
    g = 0 := by
  have h := normal_degree hg
  rw [ball_degree hdeg hs hR] at h
  omega

/-- Since H = R K pointwise, the degree formula also evaluates the
integral of H. No independent area formula for the sphere is necessary. -/
theorem ball_meanIntegral (hdeg : DegreeFormula deg) (hg : GaussBonnet deg P g)
    (hs : P.body.region = ball c R)
    (hR : 0 < R) : P.meanIntegral = 4 * π * R := by
  calc
    P.meanIntegral = R * ∫ x, P.gauss x ∂P.body.σ := by
      rw [Surface.meanIntegral, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [P.supported] with x hx
      obtain ⟨h1, h2⟩ := ball_curvatures hs hR hx
      rw [Surface.mean, Surface.gauss, h1, h2]
      field_simp
      ring
    _ = _ := by rw [← hg.areaFormula, ball_degree hdeg hs hR]; push_cast; ring

theorem regular_layer (hn : Texture P d A) (hs : P.body.region = ball c R)
    (hR : 0 < R) (he : ClearAnnulus A c R D) (hr : r ∈ Ioo R D) :
    closure (ball c r) \ P.body.region ⊆ P.body.regionᶜ \ (A : Set Space) := by
  intro x hx
  refine ⟨hx.2, fun ha => ?_⟩
  have hout : x ∉ closure P.body.region := hn.defects x ha
  rw [hs, closure_ball c hR.ne', mem_closedBall, not_le] at hout
  exact he x ha ⟨hout, lt_of_le_of_lt (mem_closedBall.mp (closure_ball_subset_closedBall hx.1)) hr.2⟩

theorem intermediate_degree (hdeg : DegreeFormula deg) (hn : Texture P d A)
    (hs : P.body.region = ball c R) (hR : 0 < R) (he : ClearAnnulus A c R D)
    (hr : r ∈ Ioo R D) : deg.val (ball c r) d.n = 1 := by
  have hsub : closure P.body.region ⊆ ball c r := by
    rw [hs]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball hr.1)
  rw [deg.annulus P.open_region isOpen_ball isBounded_ball hsub (unit d)
    (hn.continuous.mono (regular_layer hn hs hR he hr)),
    deg.congr hn.anchored, ball_degree hdeg hs hR]

end Colloid
end Nematic
