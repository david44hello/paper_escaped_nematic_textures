-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.LocalFlux
public import Nematic.Divergence

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff Matrix

namespace Nematic.LocalFlux

open Colloid Flux
open Global (axisVector)

variable {u : Space → Coord} {x : Space}

/-! The columns of the derivative and the scalar triple product. -/

private def col (u : Space → Coord) (i : Fin 3) (x : Space) : Coord :=
  (derivativeMatrix u x)ᵀ i

private theorem smooth_col (hu : ContDiffAt ℝ ∞ u x) (i : Fin 3) :
    ContDiffAt ℝ ∞ (col u i) x := by
  apply contDiffAt_pi.mpr
  intro a
  exact ((contDiffAt_pi.mp hu a).fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := axisVector i))

private theorem col_eq (hu : DifferentiableAt ℝ u x) (i : Fin 3) :
    fderiv ℝ u x (axisVector i) = col u i x := by
  funext a
  exact (RigidMove.component_derivative hu.hasFDerivAt a (axisVector i)).symm

private theorem mixed (hu : ContDiffAt ℝ ∞ u x) (i j : Fin 3) :
    col (col u i) j x = col (col u j) i x := by
  funext a
  have ha := contDiffAt_pi.mp hu a
  have hd := (ha.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fun y => fderiv ℝ (fun z => u z a) y (axisVector i)) x (axisVector j) =
    fderiv ℝ (fun y => fderiv ℝ (fun z => u z a) y (axisVector j)) x (axisVector i)
  rw [fderiv_clm_apply hd (differentiableAt_const (axisVector i)),
    fderiv_clm_apply hd (differentiableAt_const (axisVector j))]
  simpa using (ha.isSymmSndFDerivAt (by simp)).eq (axisVector j) (axisVector i)

private def dotL : Coord →L[ℝ] Coord →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (dotProductBilin ℝ ℝ : Coord →ₗ[ℝ] Coord →ₗ[ℝ] ℝ)).toContinuousLinearMap

private def crossL : Coord →L[ℝ] Coord →L[ℝ] Coord :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (crossProduct (R := ℝ))).toContinuousLinearMap

private def fluxPart (u : Space → Coord) (j k : Fin 3) (x : Space) : ℝ :=
  u x ⬝ᵥ (col u j x ⨯₃ col u k x)

private theorem smooth_part (hu : ContDiffAt ℝ ∞ u x) (j k : Fin 3) :
    ContDiffAt ℝ ∞ (fluxPart u j k) x :=
  (dotL.contDiff.contDiffAt.comp x hu).clm_apply
    ((crossL.contDiff.contDiffAt.comp x (smooth_col hu j)).clm_apply (smooth_col hu k))

private theorem smooth_bcl (hu : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (bcl u) x := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact smooth_part hu 1 2
  · exact smooth_part hu 2 0
  · exact smooth_part hu 0 1

private theorem diff_part (hu : ContDiffAt ℝ ∞ u x) (i j k : Fin 3) :
    fderiv ℝ (fluxPart u j k) x (axisVector i) =
      u x ⬝ᵥ (col u j x ⨯₃ col (col u k) i x) +
      u x ⬝ᵥ (col (col u j) i x ⨯₃ col u k x) +
      col u i x ⬝ᵥ (col u j x ⨯₃ col u k x) := by
  have h := hu.differentiableAt (by simp)
  have hj := (smooth_col hu j).differentiableAt (by simp)
  have hk := (smooth_col hu k).differentiableAt (by simp)
  have hd := dotL.hasFDerivAt_of_bilinear h.hasFDerivAt
    (crossL.hasFDerivAt_of_bilinear hj.hasFDerivAt hk.hasFDerivAt)
  change fderiv ℝ (fun y => dotL (u y) (crossL (col u j y) (col u k y))) x _ = _
  rw [hd.fderiv]
  change u x ⬝ᵥ ((col u j x ⨯₃ fderiv ℝ (col u k) x (axisVector i)) +
      (fderiv ℝ (col u j) x (axisVector i) ⨯₃ col u k x)) +
    fderiv ℝ u x (axisVector i) ⬝ᵥ (col u j x ⨯₃ col u k x) = _
  rw [dotProduct_add, col_eq h, col_eq hj, col_eq hk]

/-- Each mixed derivative enters twice with opposite orientation. The three
remaining triple products are cyclic permutations of the same determinant. -/
private theorem div_bcl (hu : ContDiffAt ℝ ∞ u x) :
    divergence (bcl u) x = 3 * (derivativeMatrix u x).det := by
  rw [divergence, Fin.sum_univ_three]
  change fderiv ℝ (fluxPart u 1 2) x (axisVector 0) +
    fderiv ℝ (fluxPart u 2 0) x (axisVector 1) +
    fderiv ℝ (fluxPart u 0 1) x (axisVector 2) = _
  rw [diff_part hu, diff_part hu, diff_part hu,
    mixed hu 0 1, mixed hu 1 2, mixed hu 2 0,
    ← cross_anticomm (col u 1 x) (col (col u 0) 2 x),
    ← cross_anticomm (col u 2 x) (col (col u 1) 0 x),
    ← cross_anticomm (col u 0 x) (col (col u 2) 1 x),
    dotProduct_neg, dotProduct_neg, dotProduct_neg,
    triple_product_permutation (col u 2 x) (col u 0 x) (col u 1 x),
    ← triple_product_permutation (col u 0 x) (col u 1 x) (col u 2 x)]
  have ht : Matrix.of ![col u 0 x, col u 1 x, col u 2 x] = (derivativeMatrix u x)ᵀ := by
    ext i j
    fin_cases i <;> rfl
  have hdet : col u 0 x ⬝ᵥ (col u 1 x ⨯₃ col u 2 x) = (derivativeMatrix u x).det :=
    (triple_product_eq_det _ _ _).trans
      ((congrArg Matrix.det ht).trans (Matrix.det_transpose _))
  rw [hdet]
  ring

private theorem tangent_data (hu : ContDiffAt ℝ ∞ u x) (hunit : ∀ y, Tubes.UnitVec (u y)) :
    ∃ d : Director, d.n x = u x ∧ d.G x = derivativeMatrix u x := by
  apply Divergence.tangent_jet (hu.of_le (by simp))
  exact Eventually.of_forall fun y => by
    simpa [Tubes.UnitVec, dotProduct, Fin.sum_univ_succ, sq, add_assoc] using hunit y

private theorem div_zero (hu : ContDiffAt ℝ ∞ u x) (hunit : ∀ y, Tubes.UnitVec (u y)) :
    divergence (bcl u) x = 0 := by
  obtain ⟨d, _, hG⟩ := tangent_data hu hunit
  rw [div_bcl hu, ← hG, Director.G, Frame.lab, Matrix.det_mul, Matrix.det_mul]
  simp [Jet.matrix, Matrix.det_fin_three]

/-! A simultaneous change of coordinates in space and in the target. -/

open RigidMove

private theorem top_eq (v : Coord) (M : Mat) :
    topVector v M = M.adjugate *ᵥ v := by
  funext i
  fin_cases i <;>
    simp [topVector, cross_apply, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring

private theorem rotated_top (Q : Frame) (v : Coord) (M : Mat) :
    Q.O *ᵥ topVector (Q.Oᵀ *ᵥ v) (Q.Oᵀ * M * Q.O) = topVector v M := by
  have ho := mul_eq_one_comm.mp Q.ortho
  rw [top_eq, top_eq, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    ← Matrix.adjugate_transpose, Pullback.adj_frame, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ho, one_mul,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, ho, mul_one]

private theorem chart_matrix (Q : Frame) (o : Space)
    (hu : DifferentiableAt ℝ u (Pair.chart Q o x)) :
    derivativeMatrix (Pair.inChart Q o u) x =
      Q.Oᵀ * derivativeMatrix u (Pair.chart Q o x) * Q.O := by
  let L := (rotation Q).toContinuousLinearEquiv.toContinuousLinearMap
  have hchart : HasFDerivAt (Pair.chart Q o) L x := L.hasFDerivAt.add_const o
  have hD := hasFDerivAt_matrix (A := derivativeMatrix u (Pair.chart Q o x))
    hu (fun _ _ => rfl)
  have hc : HasFDerivAt (Pair.inChart Q o u)
      (differential (Q.Oᵀ * derivativeMatrix u (Pair.chart Q o x) * Q.O)) x := by
    change HasFDerivAt (act Q.Oᵀ ∘ u ∘ Pair.chart Q o) _ x
    convert (act Q.Oᵀ).hasFDerivAt.comp x (hD.comp x hchart) using 1
    ext v i
    change ((Q.Oᵀ * derivativeMatrix u (Pair.chart Q o x) * Q.O) *ᵥ v.ofLp) i =
      (Q.Oᵀ *ᵥ (derivativeMatrix u (Pair.chart Q o x) *ᵥ (Q.O *ᵥ v.ofLp))) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  ext i j
  rw [derivativeMatrix, Matrix.of_apply, component_derivative hc, differential_single]

private theorem chart_bcl (Q : Frame) (o : Space)
    (hu : ContDiffAt ℝ ∞ u (Pair.chart Q o x)) :
    ContDiffAt ℝ ∞ (Pair.inChart Q o u) x ∧
    rotation Q (bcl (Pair.inChart Q o u) x) = bcl u (Pair.chart Q o x) := by
  have hs : ContDiffAt ℝ ∞ (Pair.chart Q o) x :=
    (rotation Q).toContinuousLinearEquiv.contDiff.contDiffAt.add contDiffAt_const
  refine ⟨(act Q.Oᵀ).contDiff.contDiffAt.comp x (hu.comp x hs), ?_⟩
  apply WithLp.ofLp_injective
  rw [RigidMove.rotation_apply, bcl, bcl, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    chart_matrix Q o (hu.differentiableAt (by simp))]
  exact rotated_top Q (u (Pair.chart Q o x)) (derivativeMatrix u (Pair.chart Q o x))

/-! Global integrability for maps smooth off a finite set. -/

/-- The isotropic bound on the adapted minors, in laboratory coordinates. -/
private theorem norm_bcl_le (hu : ContDiffAt ℝ ∞ u x) (hunit : ∀ y, Tubes.UnitVec (u y)) :
    ‖bcl u x‖ ≤ (1 / 2 : ℝ) * frob (derivativeMatrix u x) := by
  obtain ⟨d, hn, hG⟩ := tangent_data hu hunit
  have he : bcl u x = current d x := by
    rw [bcl, ← hn, ← hG, Director.n, Director.G, frame_current]
    rfl
  rw [he, norm_current, ← hG, Director.G, Frame.lab_grad]
  have h := (ratio_exact 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one
    (by norm_num [Set.mem_Icc])).1 (d.jet x)
  rwa [show ratio (min 1 1) 1 1 = 1 by norm_num [ratio], one_mul, Jet.equal_energy] at h

private theorem integrable_bcl {A : Set Space} (hA : A.Finite)
    (hunit : ∀ y, Tubes.UnitVec (u y)) (hu : ContDiffOn ℝ ∞ u Aᶜ)
    (hi : Integrable (fun x => frob (derivativeMatrix u x))) : Integrable (bcl u) := by
  have hopen := hA.isClosed.isOpen_compl
  have hs : ∀ x ∈ Aᶜ, ContDiffAt ℝ ∞ u x := fun _ hx =>
    hu.contDiffAt (hopen.mem_nhds hx)
  have hc : ContinuousOn (bcl u) Aᶜ := fun x hx =>
    (smooth_bcl (hs x hx)).continuousAt.continuousWithinAt
  have hae : ∀ᵐ x ∂volume, x ∈ Aᶜ := hA.countable.ae_notMem volume
  have hm := hc.aestronglyMeasurable (μ := volume) hopen.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem hae] at hm
  exact (hi.const_mul (1 / 2 : ℝ)).mono' hm
    (hae.mono fun x hx => norm_bcl_le (hs x hx) hunit)

/-- The Brezis–Coron–Lieb current is smooth and divergence-free on the regular
set, transforms covariantly under proper rigid charts, and is integrable for
finite-energy maps with finitely many singularities. -/
theorem calculus : Calculus :=
  ⟨fun _ _ hu hunit => ⟨smooth_bcl hu, div_zero hu hunit⟩,
   fun _ Q o _ hu => chart_bcl Q o hu,
   fun _ _ hA hunit hu hi => integrable_bcl hA hunit hu hi⟩

end Nematic.LocalFlux
