-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.GlobalWeak

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic.Global

open Flux

/-! Removing isolated singularities. For each partial derivative, modify both
the scalar function and the partial on the null union of parallel coordinate
planes through the exceptional points. Each line of differentiation then
either avoids every singularity or sees the zero function. -/

private theorem good_planes (A : Set Space) (hA : A.Countable) (j : Fin 3) :
    ∃ U : Set Space, (∀ᵐ x, x ∈ U) ∧ U ⊆ Aᶜ ∧
      ∀ x (t : ℝ), x + t • axisVector j ∈ U ↔ x ∈ U := by
  obtain ⟨i, hi⟩ := exists_ne j
  refine ⟨{x | ∀ a ∈ A, x i ≠ a i}, ?_, fun x hx h => hx x h rfl, ?_⟩
  · refine (ae_ball_iff hA).mpr fun a _ => ?_
    exact (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae
      (Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) i (a i))
  · intro x t
    simp [axisVector, hi]

theorem WeakPartial.of_smooth_off {A : Set Space} {f g : Space → ℝ} {j : Fin 3}
    (hA : A.Countable) (hf : MemLp f 2) (hg : MemLp g 2)
    (hd : ∀ x ∉ A, DifferentiableAt ℝ f x)
    (he : ∀ᵐ x, g x = fderiv ℝ f x (axisVector j)) :
    WeakPartial f g j := by
  classical
  obtain ⟨U, hu, ha, ht⟩ := good_planes A hA j
  let u := U.indicator f
  let w := U.indicator (fun x => fderiv ℝ f x (axisVector j))
  have huv : u =ᵐ[volume] f := hu.mono fun _ hx => indicator_of_mem hx _
  have hw : w =ᵐ[volume] g := by
    filter_upwards [hu, he] with x hx hx'
    exact (indicator_of_mem hx _).trans hx'.symm
  have hline (x : Space) : HasLineDerivAt ℝ u (w x) x (axisVector j) := by
    by_cases hx : x ∈ U
    · have heq : (fun t : ℝ => u (x + t • axisVector j)) =
          fun t => f (x + t • axisVector j) :=
        funext fun t => indicator_of_mem ((ht x t).mpr hx) _
      rw [HasLineDerivAt, heq, show w x = _ from indicator_of_mem hx _]
      exact (hd x (ha hx)).hasFDerivAt.hasLineDerivAt _
    · have heq : (fun t : ℝ => u (x + t • axisVector j)) = fun _ => 0 :=
        funext fun t => indicator_of_notMem (mt (ht x t).mp hx) _
      rw [HasLineDerivAt, heq, show w x = 0 from indicator_of_notMem hx _]
      exact hasDerivAt_const _ _
  intro φ hφ hs
  let δ := fun x => fderiv ℝ φ x (axisVector j)
  have ht' : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hs
  have hδ : MemLp δ 2 :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ (axisVector j))
  have hu2 := hf.ae_eq huv.symm
  have hw2 := hg.ae_eq hw.symm
  have hparts : (∫ x, u x * δ x) = -∫ x, w x * φ x :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (v := axisVector j) (f := u) (f' := w)
      (g := φ) (g' := δ) (hw2.integrable_mul ht') (hu2.integrable_mul hδ)
      (hu2.integrable_mul ht') (fun x _ => hline x)
      (fun x _ => ((hφ.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt _)
  calc
    _ = ∫ x, u x * δ x + w x * φ x := by
      apply integral_congr_ae
      filter_upwards [huv, hw] with x hx hx'
      rw [hx, hx']
    _ = (∫ x, u x * δ x) + (∫ x, w x * φ x) :=
      integral_add (hu2.integrable_mul hδ) (hw2.integrable_mul ht')
    _ = 0 := by rw [hparts, neg_add_cancel]

variable {d : Director} {v : Coord} {A K : Set Space}

theorem Genuine.memLp (hd : Genuine d) (hg : Integrable (fun x => (d.jet x).grad))
    (i j : Fin 3) : MemLp (fun x => d.G x i j) 2 := by
  have hm : AEStronglyMeasurable (fun x => d.G x i j) volume :=
    (measurable_fderiv_apply_const ℝ (fun x => d.n x i) (axisVector j)).aestronglyMeasurable.congr
      (hd.mono fun _ hx => (hx i j).symm)
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine hg.mono' (hm.pow 2) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← (d.frame x).lab_grad]
  change (d.G x i j) ^ 2 ≤ ∑ a, ∑ b, (d.G x a b) ^ 2
  exact (Finset.single_le_sum (f := fun b => (d.G x i b) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, (d.G x a b) ^ 2)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i))

/-- Isolated singularities of a smooth finite-Dirichlet-energy director
do not change its weak derivatives. -/
theorem sobolev_of_smooth (hA : A.Finite) (hs : ContDiffOn ℝ ∞ d.n Aᶜ)
    (hd : Genuine d) (hg : Integrable (fun x => (d.jet x).grad))
    (hK : IsCompact K) (hv : ∀ x ∉ K, d.n x = v) : Sobolev d v := by
  have hsub (i : Fin 3) : ContDiffOn ℝ ∞ (fun x => d.n x i - v i) Aᶜ :=
    ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp_contDiffOn hs).sub contDiffOn_const
  have hval (i : Fin 3) : MemLp (fun x => d.n x i - v i) 2 := by
    have hm := (hsub i).continuousOn.measurable_of_countable_compl
      (by simpa using hA.countable)
    have hc : HasCompactSupport (fun x => d.n x i - v i) := by
      apply HasCompactSupport.of_support_subset_isCompact hK
      intro x hx
      exact Classical.byContradiction fun he => hx (sub_eq_zero.mpr (congrFun (hv x he) i))
    refine hc.memLp_of_bound hm.aestronglyMeasurable (1 + ‖v i‖) ?_
    filter_upwards with x
    apply (norm_sub_le _ _).trans
    rw [Real.norm_eq_abs]
    exact add_le_add_left (Pullback.component_le (d.frame x).unit i) _
  refine ⟨hval, hd.memLp hg, fun i j => ?_⟩
  apply WeakPartial.of_smooth_off hA.countable (hval i) (hd.memLp hg i j)
  · intro x hx
    exact ((hsub i).differentiableOn (by simp)).differentiableAt
      (hA.isClosed.isOpen_compl.mem_nhds hx)
  · filter_upwards [hd] with x hx
    rw [fderiv_sub_const]
    exact hx i j

/-- Use the derivative of the vector-valued map in place of the three
component derivatives. -/
theorem Genuine.of_vector (hA : A.Finite) (hs : ContDiffOn ℝ ∞ d.n Aᶜ)
    (he : ∀ᵐ x, ∀ i j : Fin 3, d.G x i j = fderiv ℝ d.n x (EuclideanSpace.single j 1) i) :
    Genuine d := by
  filter_upwards [hA.countable.ae_notMem volume, he] with x hx hh i j
  have hd := (hs.differentiableOn (by simp)).differentiableAt
    (hA.isClosed.isOpen_compl.mem_nhds hx)
  rw [(hasFDerivAt_pi'.mp hd.hasFDerivAt i).fderiv]
  exact hh i j

end Nematic.Global
