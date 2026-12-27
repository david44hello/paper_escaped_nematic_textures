-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.GlobalWeak

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped ContDiff
namespace SurfaceTrace
open Global

def diff (j : Fin 3) (f : Space → ℝ) (x : Space) :=
  fderiv ℝ f x (axisVector j)

structure Test (f : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

variable {U : Set Space} {f g : Space → ℝ} {G : Fin 3 → Space → ℝ}

theorem Test.lp (hf : Test f) (U : Set Space) :
    MemLp f 2 (volume.restrict U) :=
  (hf.smooth.continuous.memLp_of_hasCompactSupport hf.compact).restrict U

theorem Test.partial (hf : Test f) (i : Fin 3) : Test (diff i f) :=
  ⟨(hf.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hf.compact.fderiv_apply ℝ _⟩

theorem Test.add (hf : Test f) (hg : Test g) : Test (fun x => f x + g x) :=
  ⟨hf.smooth.add hg.smooth, hf.compact.add hg.compact⟩

theorem Test.symm (hf : Test f) (i j : Fin 3) (x : Space) :
    diff i (diff j f) x = diff j (diff i f) x := by
  have hd := (hf.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he (a b : Fin 3) :
      diff a (diff b f) x = fderiv ℝ (fderiv ℝ f) x (axisVector a) (axisVector b) := by
    unfold diff
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [he, he]
  exact (hf.smooth.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

end SurfaceTrace

end Nematic
