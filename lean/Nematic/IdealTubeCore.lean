-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Tubes

@[expose] public section

noncomputable section
open Filter Set
open scoped Real Topology ContDiff

namespace Nematic.IdealTube

open Tubes

/-! The polar expression for the jet is valid off the axis. To obtain the
pointwise cancellations even on the axis we pass to the classical derivatives
of the smooth field and approach along a horizontal ray. -/

private lemma frame_splay (e : Frame) (j : Jet) : (e.lab j).trace = j.a + j.d := by
  rw [Frame.lab, Matrix.trace_mul_comm, ← Matrix.mul_assoc, e.ortho, one_mul]
  simp [Jet.matrix, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]

private lemma frame_twist (e : Frame) (j : Jet) : axialCurl e.axis (e.lab j) = j.c - j.b := by
  have ho := e.orient
  rw [Matrix.det_fin_three] at ho
  simp [axialCurl, Frame.axis, Frame.lab, Jet.matrix, Matrix.mul_apply, Fin.sum_univ_succ]
  linear_combination (j.c - j.b) * ho

variable {n : Space → Coord} {x : Space} {j : Jet} {δ L : ℝ}

theorem classical_invariants (hs : ContDiffAt ℝ ∞ n x) (hv : Valid n j x) :
    splay n x = j.a + j.d ∧ twist n x = j.c - j.b := by
  obtain ⟨e, he, hj⟩ := hv
  have hg : gradient n x = e.lab j := by
    ext i l
    have hc : DifferentiableAt ℝ (fun y => n y i) (line x l 0) := by
      rw [line_zero]
      exact (contDiffAt_pi.mp hs i).differentiableAt (by simp)
    have hd := hc.hasFDerivAt.comp_hasDerivAt 0 (line_deriv x l)
    rw [line_zero] at hd
    exact hd.unique (hj l i)
  rw [splay, twist, hg, ← he, frame_splay, frame_twist]
  exact ⟨rfl, rfl⟩

theorem continuous_invariants (hs : ContDiffAt ℝ ∞ n x) :
    ContinuousAt (splay n) x ∧ ContinuousAt (twist n) x := by
  have hc (i : Fin 3) := contDiffAt_pi.mp hs i
  have hg (i l : Fin 3) : ContinuousAt (fun y => gradient n y i l) x :=
    ((hc i).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hn (i : Fin 3) : ContinuousAt (fun y => n y i) x := (hc i).continuousAt
  constructor
  · unfold splay
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    exact (hg 0 0).add ((hg 1 1).add (hg 2 2))
  · exact (((hn 0).mul ((hg 2 1).sub (hg 1 2))).add
      ((hn 1).mul ((hg 0 2).sub (hg 2 0)))).add ((hn 2).mul ((hg 1 0).sub (hg 0 1)))

/-- Extend a continuous identity across the axis at fixed height. The radial
approach stays in the closed core even at either end of the middle interval. -/
theorem core_extend {f : Space → ℝ} (hd : 0 < δ) (hz : height x ∈ Icc δ (L - δ))
    (hx : radius x ≤ δ^2 / 2) (hf : ContinuousAt f x)
    (h : ∀ y, height y ∈ Icc δ (L - δ) → radius y ≤ δ^2 / 2 → 0 < radius y → f y = 0) :
    f x = 0 := by
  rcases (radius_nn x).eq_or_lt with hr | hr
  · have hs : x 0 ^ 2 + x 1 ^ 2 = 0 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2)]
      change radius x ^ 2 = _
      rw [← hr]
      norm_num
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    have ht : Tendsto (line x 0) (𝓝[>] 0) (𝓝 x) := by
      simpa using (line_deriv x 0).continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto
    have he : (f ∘ line x 0) =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show 0 < δ^2 / 2 by positivity))] with a ha ha'
      have ha0 : 0 < a := ha
      have hρ : radius (line x 0 a) = a := by
        simp [line, radius, EuclideanSpace.single, h0, h1, Real.sqrt_sq ha0.le]
      apply h (line x 0 a)
      · simpa [height, line, EuclideanSpace.single, PiLp.single_apply] using hz
      · exact hρ.le.trans ha'.le
      · exact ha0.trans_eq hρ.symm
    exact tendsto_nhds_unique (hf.tendsto.comp ht) (tendsto_const_nhds.congr' he.symm)
  · exact h x hz hx hr

end Nematic.IdealTube
