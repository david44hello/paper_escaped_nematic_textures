-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SharpnessDomain
public import Nematic.ColloidWitness

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff NNReal ENNReal

namespace Nematic.Hedgehog

open Sharpness Colloid

variable {D : Body} {f g : Scalar}

/-- Subtract a linear lift and its gradient to obtain zero boundary data. -/
private def shift (f : Scalar) (L : Space →L[ℝ] ℝ) : Scalar :=
  ⟨fun x => f.val x - L x, fun x i => f.g x i - L (EuclideanSpace.single i 1), fun _ => 0⟩

private theorem shift_H1 (hD : Genuine D) (hf : f.H1 D) (L : Space →L[ℝ] ℝ)
    (ht : ∀ᵐ x ∂D.σ, f.tr x = L x) : (shift f L).H1 D := by
  let : IsFiniteMeasure D.μ := isFiniteMeasure_restrict.mpr hD.bounded.measure_lt_top.ne
  let : Mixed.Domain := ⟨D.region, hD.isOpen.measurableSet, hD.bounded⟩
  have hL : MemLp L 2 D.μ := Mixed.square_on_ball L.continuous
  refine ⟨hf.1.sub hL, MemLp.zero', fun i => (hf.2.2.1 i).sub (memLp_const _), ?_⟩
  intro φ hφ hk i
  let e : Space := EuclideanSpace.single i 1
  let p := fun x => fderiv ℝ φ x e
  have hp : MemLp p 2 D.μ := Mixed.square_on_ball (Box.diff_smooth hφ i).continuous
  have hφ' : MemLp φ 2 D.μ := Mixed.square_on_ball hφ.continuous
  have hi : Integrable (fun x => f.val x * p x + f.g x i * φ x) D.μ :=
    (hf.1.integrable_mul hp).add ((hf.2.2.1 i).integrable_mul hφ')
  have hj : Integrable (fun x => L x * p x + L e * φ x) D.μ :=
    (hL.integrable_mul hp).add ((hφ'.integrable (by norm_num)).const_mul _)
  have he : (∫ x, L x * p x + L e * φ x ∂D.μ) = ∫ x, f.tr x * φ x * D.ν x i ∂D.σ := by
    refine Eq.trans (integral_congr_ae ?_) ((hD.outward (L * φ)
      (L.contDiff.mul (hφ.of_le (by simp))) i).trans (integral_congr_ae ?_))
    · filter_upwards with x
      rw [(L.hasFDerivAt.mul (hφ.differentiable (by simp) x).hasFDerivAt).fderiv]
      change L x * p x + L e * φ x = L x * p x + φ x * L e
      rw [mul_comm (L e)]
    · filter_upwards [ht] with x hx
      rw [hx, Pi.mul_apply]
  have hz := sub_eq_zero.mpr ((hf.2.2.2 φ hφ hk i).trans he.symm)
  rw [← integral_sub hi hj] at hz
  simp only [shift, zero_mul, integral_zero]
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards with x
  dsimp only [p, e]
  ring

/-- A cutoff equal to one near the bounded body tests each weak derivative. -/
private theorem integral_grad_zero (hD : Genuine D) (hf : f.H1 D)
    (ht : ∀ᵐ x ∂D.σ, f.tr x = 0) (i : Fin 3) : (∫ x, f.g x i ∂D.μ) = 0 := by
  obtain ⟨r, hr, hs⟩ := hD.bounded.isCompact_closure.isBounded.subset_ball_lt 0 0
  let χ : ContDiffBump (0 : Space) := ⟨r, r + 1, hr, lt_add_one r⟩
  refine Eq.trans (integral_congr_ae ?_) ((hf.2.2.2 χ χ.contDiff χ.hasCompactSupport i).trans
    (integral_eq_zero_of_ae ?_))
  · filter_upwards [ae_restrict_mem hD.isOpen.measurableSet] with x hx
    have h : ⇑χ =ᶠ[𝓝 x] (fun _ => 1) := χ.eventuallyEq_one_of_mem_ball (hs (subset_closure hx))
    simp [h.fderiv_eq, h.eq_of_nhds]
  · filter_upwards [ht] with x hx
    simp [hx]

/-- For distinct indices, the principal minor after restoring the diagonal lift. -/
private def liftedMinor (f g : Scalar) (i j : Fin 3) (a : ℝ) (x : Space) : ℝ :=
  (f.g x i * g.g x j - f.g x j * g.g x i) + a * (f.g x i + g.g x j) + a^2

private theorem liftedMinor_integral (hD : Genuine D) (hf : f.H1 D) (hg : g.H1 D)
    (ht : ∀ᵐ x ∂D.σ, f.tr x = 0) (hu : ∀ᵐ x ∂D.σ, g.tr x = 0)
    (i j : Fin 3) (a : ℝ) :
    Integrable (liftedMinor f g i j a) D.μ ∧
    (∫ x, liftedMinor f g i j a x ∂D.μ) = D.μ.real univ * a^2 := by
  let : IsFiniteMeasure D.μ := isFiniteMeasure_restrict.mpr hD.bounded.measure_lt_top.ne
  have hp (k l : Fin 3) : Integrable (fun x => f.g x k * g.g x l) D.μ :=
    (hf.2.2.1 k).integrable_mul (hg.2.2.1 l)
  have hi := (hf.2.2.1 i).integrable (by norm_num)
  have hj := (hg.2.2.1 j).integrable (by norm_num)
  have hm := (hp i j).sub' (hp j i)
  have hl : Integrable (fun x => a * (f.g x i + g.g x j)) D.μ :=
    (hi.add hj).const_mul a
  refine ⟨(hm.add hl).add (integrable_const _), ?_⟩
  unfold liftedMinor
  rw [integral_add, integral_add hm hl,
    integral_sub (hp i j) (hp j i), hD.minors f g hf hg ⟨0, ht⟩ ⟨0, hu⟩ i j,
    integral_const_mul, integral_add hi hj, integral_grad_zero hD hf ht,
    integral_grad_zero hD hg hu, integral_const, smul_eq_mul]
  · ring
  · exact hm.add hl
  · exact integrable_const _

private def residual (d : Director) (a : ℝ) (i : Fin 3) : Scalar :=
  shift (d.component i) (a • EuclideanSpace.proj i)

private theorem det_expansion (d : Director) (a : ℝ) (x : Space) :
    (d.jet x).det =
      liftedMinor (residual d a 0) (residual d a 1) 0 1 a x +
      liftedMinor (residual d a 0) (residual d a 2) 0 2 a x +
      liftedMinor (residual d a 1) (residual d a 2) 1 2 a x := by
  have h : nullTerm (d.G x) = -2 * (d.jet x).det := (d.frame x).lab_null _
  simp [nullTerm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_succ] at h
  simp [liftedMinor, residual, shift, Director.component, PiLp.single_apply]
  linarith only [h]

/-- Radial boundary data fix the integral of the tangent determinant on a ball. -/
theorem total_det {D : Body} {R : ℝ} {d : Director} (hD : Genuine D) (hr : 0 < R)
    (hB : D.region = Metric.ball (0 : Space) R) (hd : d.H1 D)
    (ht : ∀ᵐ x ∂D.σ, d.tr x = hedgehog x) :
    (∫ x, (d.jet x).det ∂D.μ) = 3 * (D.μ.real Set.univ) / R^2 := by
  have hs : ∀ᵐ x ∂D.σ, ‖x‖ = R := by
    rw [hD.area]
    filter_upwards [area_ae_frontier D.region] with x hx
    rwa [hB, frontier_ball _ hr.ne', Metric.mem_sphere, dist_zero_right] at hx
  have hw (i : Fin 3) : (residual d R⁻¹ i).H1 D := by
    apply shift_H1 hD (hd.1 i)
    filter_upwards [ht, hs] with x hx hnorm
    change d.tr x i = R⁻¹ * x i
    rw [hx, hedgehog, scaledPosition, hnorm]
  have hz (i : Fin 3) : ∀ᵐ x ∂D.σ, (residual d R⁻¹ i).tr x = 0 :=
    Eventually.of_forall fun _ => rfl
  have hm (i j : Fin 3) := liftedMinor_integral hD (hw i) (hw j) (hz i) (hz j) i j R⁻¹
  simp_rw [det_expansion d R⁻¹]
  rw [integral_add,
    integral_add (hm 0 1).1 (hm 0 2).1, (hm 0 1).2, (hm 0 2).2, (hm 1 2).2]
  · ring
  · exact (hm 0 1).1.add (hm 0 2).1
  · exact (hm 1 2).1

end Nematic.Hedgehog
