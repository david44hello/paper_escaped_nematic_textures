-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.LocalFlux

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped ContDiff
namespace LocalFlux
open Global

variable {J : Space → Space} {φ : Space → ℝ} {u : Space → Coord}

theorem div_zero (h : ContDiff ℝ ∞ J) (hc : HasCompactSupport J) :
    Integrable (divergence J) ∧ (∫ x, divergence J x) = 0 := by
  have hd (i : Fin 3) :
      Integrable (fun x => fderiv ℝ (fun y => J y i) x (axisVector i)) ∧
      (∫ x, fderiv ℝ (fun y => J y i) x (axisVector i)) = 0 := by
    let f := fun y => J y i
    have hf : ContDiff ℝ ∞ f := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp h
    have hs : HasCompactSupport f :=
      hc.comp_left (g := fun x : Space => x i) (by simp)
    have hi : Integrable (fun x => fderiv ℝ f x (axisVector i)) :=
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hs.fderiv_apply ℝ _)
    have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ => (1:ℝ)) (g := f) (v := axisVector i)
      (by simp) (hi.const_mul _) ((hf.continuous.integrable_of_hasCompactSupport hs).const_mul _)
      (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable (by simp) x)
    exact ⟨hi, by simpa [f] using he⟩
  refine ⟨integrable_finsetSum _ (fun i _ => (hd i).1), ?_⟩
  unfold divergence
  rw [integral_finsetSum _ (fun i _ => (hd i).1)]
  exact Finset.sum_eq_zero fun i _ => (hd i).2

theorem sum_axes (v : Space) : ∑ i, v i • axisVector i = v := by
  ext i
  fin_cases i <;> simp [axisVector, Fin.sum_univ_three]

theorem div_mul (x : Space) (hf : ContDiffAt ℝ ∞ φ x) (hj : ContDiffAt ℝ ∞ J x) :
    divergence (fun y => φ y • J y) x =
      fderiv ℝ φ x (J x) + φ x * divergence J x := by
  have he (i : Fin 3) : fderiv ℝ (fun y => (φ y • J y) i) x (axisVector i) =
      J x i * fderiv ℝ φ x (axisVector i) +
      φ x * fderiv ℝ (fun y => J y i) x (axisVector i) := by
    have hg : DifferentiableAt ℝ (fun y => J y i) x :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).differentiableAt.comp x (hj.differentiableAt (by simp))
    change fderiv ℝ (φ * (fun y => J y i)) x (axisVector i) = _
    rw [fderiv_mul (hf.differentiableAt (by simp)) hg]
    simp [add_comm]
  have hm := congrArg (fderiv ℝ φ x) (sum_axes (J x))
  simp only [map_sum, map_smul, smul_eq_mul] at hm
  unfold divergence
  simp_rw [he]
  rw [Finset.sum_add_distrib, hm, Finset.mul_sum]

theorem div_test (hφ : ContDiff ℝ ∞ φ)
    (hj : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ J x ∧ divergence J x = 0) :
    ContDiff ℝ ∞ (fun x => φ x • J x) ∧
    ∀ x, divergence (fun y => φ y • J y) x = fderiv ℝ φ x (J x) := by
  have hx (x : Space) (h : x ∉ tsupport φ) :
      (fun y => φ y • J y) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [show φ y = 0 from hy]
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x ∈ tsupport φ
    · exact hφ.contDiffAt.smul (hj x h).1
    · exact contDiffAt_const.congr_of_eventuallyEq (hx x h)
  · intro x
    by_cases h : x ∈ tsupport φ
    · rw [div_mul x hφ.contDiffAt (hj x h).1, (hj x h).2, mul_zero, add_zero]
    rw [fderiv_of_notMem_tsupport ℝ h]
    apply Finset.sum_eq_zero
    intro i _
    have he : (fun y => (φ y • J y) i) =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
      (hx x h).mono fun y hy => congrArg (fun v : Space => v i) hy
    rw [he.fderiv_eq]
    simp

theorem test_zero (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hj : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ J x ∧ divergence J x = 0) :
    pairing J φ = 0 := by
  obtain ⟨hs, he⟩ := div_test hφ hj
  unfold pairing
  simp_rw [← he]
  exact (div_zero hs hc.smul_right).2

end LocalFlux

end Nematic
