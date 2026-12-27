-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff ENNReal

namespace Nematic.Box

/-- The extension of f - c by zero has the extension of g by zero as weak gradient. -/
def Dirichlet (Ω : Set Space) (f : Space → ℝ) (g : Space → Coord) (c : ℝ) : Prop :=
  MemLp f 2 (volume.restrict Ω) ∧
  (∀ i, MemLp (fun x => g x i) 2 (volume.restrict Ω)) ∧
  ∀ (φ : Space → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i,
    (∫ x in Ω, (f x - c) * fderiv ℝ φ x (EuclideanSpace.single i 1) + g x i * φ x) = 0

abbrev basis (i : Fin 3) := EuclideanSpace.single i (1 : ℝ)
def diff (φ : Space → ℝ) (i : Fin 3) (x : Space) := fderiv ℝ φ x (basis i)

variable {φ : Space → ℝ}

theorem diff_smooth (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) : ContDiff ℝ ∞ (diff φ i) :=
  (hφ.fderiv_right (by simp)).clm_apply contDiff_const

theorem diff_support (hk : HasCompactSupport φ) (i : Fin 3) : HasCompactSupport (diff φ i) :=
  (hk.fderiv ℝ).comp_left (g := fun T : Space →L[ℝ] ℝ => T (basis i)) rfl

theorem diff_comm (hφ : ContDiff ℝ ∞ φ) (i j : Fin 3) :
    diff (diff φ i) j = diff (diff φ j) i := by
  funext x
  have h : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have he (k l : Fin 3) :
      diff (diff φ k) l x = fderiv ℝ (fderiv ℝ φ) x (basis l) (basis k) := by
    have hd := (h.differentiable (by simp) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) (basis k) x)
    unfold diff
    rw [hd.fderiv]
    simp
  rw [he, he]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

end Nematic.Box
