-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SurfaceTraceDomain

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Matrix ContDiff Real
namespace Nematic.SurfaceTrace
open Colloid Global

/-! Tangential differentiation and the two curvature contractions.
Neither measurability of a principal frame nor any differentiability of
the texture at the rim is required. -/

def col (e : Frame) (i : Fin 3) : Coord := e.Oᵀ i

theorem col_norm (e : Frame) (i : Fin 3) : col e i ⬝ᵥ col e i = 1 := by
  have h := congrArg (fun M : Mat => M i i) e.ortho
  simpa [col, dotProduct, Matrix.mul_apply] using h

theorem col_cross (e : Frame) : col e 0 ⨯₃ col e 1 = e.axis := by
  have h (i : Fin 3) : col e i = e.O *ᵥ Pi.single i 1 := by
    funext k
    simp [col, Matrix.mulVec]
  have he : (Pi.single 0 1 : Coord) ⨯₃ Pi.single 1 1 = Pi.single 2 1 := by
    funext i
    fin_cases i <;> norm_num [cross_apply, Pi.single_apply]
  rw [h, h, rotated_cross, he, ← h]
  rfl

theorem in_basis (L : Space →L[ℝ] ℝ) (w : Coord) :
    L (WithLp.toLp 2 w) = ∑ k, L (axisVector k) * w k := by
  have he : (WithLp.toLp 2 w : Space) = ∑ k, w k • axisVector k := by
    ext i
    simp [axisVector, Pi.single_apply]
  rw [he, map_sum]
  simp [mul_comm]

variable {P : Surface} {d : Director} {c : Coord} {F : Space → Coord} {x : Space}

theorem curve_deriv (hx : x ∈ frontier P.body.region) {i : Fin 3} (hi : i ≠ 2) :
    HasDerivAt (P.curve x i) (WithLp.toLp 2 (col (P.basis x) i)) 0 := by
  let E : Space ≃L[ℝ] Coord := PiLp.continuousLinearEquiv 2 ℝ _
  have h : HasDerivAt (fun t => E (P.curve x i t)) (col (P.basis x) i) 0 :=
    hasDerivAt_pi.mpr (P.velocity x hx i hi)
  exact E.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h

/-- The derivative of every smooth completion of the shifted normal
has the prescribed principal vectors as eigenvectors. -/
theorem principal_deriv (hF : Lift P c F) (hx : x ∈ frontier P.body.region)
    {i : Fin 3} (hi : i ≠ 2) :
    derivativeMatrix F x *ᵥ col (P.basis x) i =
      (if i = 0 then P.κ₁ x else P.κ₂ x) • col (P.basis x) i := by
  funext l
  have hd := ((hF.test l).smooth.differentiable (by simp)
    (P.curve x i 0)).hasFDerivAt.comp_hasDerivAt 0 (curve_deriv hx hi)
  have he : (fun t => F (P.curve x i t) l + c l) =ᶠ[𝓝 0] fun t => P.body.ν (P.curve x i t) l :=
    (P.along x hx i).mono fun t ht => hF.eq _ ht l
  have hh := (hd.add_const (c l)).unique ((P.principal x hx i hi l).congr_of_eventuallyEq he)
  rw [P.start x hx i, in_basis] at hh
  exact hh

theorem diagonal (e : Frame) (M : Mat) (i : Fin 3) :
    (e.Oᵀ * M * e.O) i i = col e i ⬝ᵥ (M *ᵥ col e i) := by
  rw [Matrix.mul_assoc]
  rfl

theorem rotated_trace (e : Frame) (M : Mat) : (e.Oᵀ * M * e.O).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.mp e.ortho, one_mul]

/-- The normal component of the saddle vector only sees the first two
diagonal entries in an oriented particle frame. -/
theorem flux_frame (e : Frame) (M : Mat) :
    saddle e.axis M ⬝ᵥ (-e.axis) =
      (e.Oᵀ * M * e.O) 0 0 + (e.Oᵀ * M * e.O) 1 1 := by
  have hn : e.axis ⬝ᵥ e.axis = 1 := col_norm e 2
  have ht := rotated_trace e M
  rw [Matrix.trace, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at ht
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Matrix.diag_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at ht
  rw [diagonal e M 2] at ht
  change _ + (_ + e.axis ⬝ᵥ (M *ᵥ e.axis)) = M.trace at ht
  rw [saddle, dotProduct_neg, sub_dotProduct, smul_dotProduct, hn, smul_eq_mul, mul_one,
    dotProduct_comm (M *ᵥ e.axis)]
  linarith

theorem mean_contraction (hF : Lift P c F) (hx : x ∈ frontier P.body.region) :
    saddle (P.body.ν x) (derivativeMatrix F x) ⬝ᵥ P.ext.ν x = 2 * P.mean x := by
  have hd (i : Fin 3) (hi : i ≠ 2) :
      ((P.basis x).Oᵀ * derivativeMatrix F x * (P.basis x).O) i i =
        if i = 0 then P.κ₁ x else P.κ₂ x := by
    rw [diagonal, principal_deriv hF hx hi, dotProduct_smul, col_norm, smul_eq_mul, mul_one]
  change saddle (P.body.ν x) _ ⬝ᵥ (-P.body.ν x) = _
  rw [P.axis x hx, flux_frame, hd 0 (by decide), hd 1 (by decide)]
  simp [Surface.mean]
  ring

theorem jac_frame (e : Frame) (v : Coord) (M : Mat) :
    jac v M e.axis = v ⬝ᵥ ((M *ᵥ col e 0) ⨯₃ (M *ᵥ col e 1)) := by
  have h := Pullback.cross_transpose Mᵀ (col e 0) (col e 1)
  rw [Matrix.transpose_transpose, col_cross] at h
  rw [jac, h]

theorem gauss_contraction (hF : Lift P c F) (hx : x ∈ frontier P.body.region) :
    jac (P.body.ν x) (derivativeMatrix F x) (P.body.ν x) = P.gauss x := by
  have hn : (P.basis x).axis ⬝ᵥ (P.basis x).axis = 1 := col_norm _ 2
  rw [P.axis x hx, jac_frame, principal_deriv hF hx (by decide : (0 : Fin 3) ≠ 2),
    principal_deriv hF hx (by decide : (1 : Fin 3) ≠ 2)]
  simp [map_smul, col_cross, dotProduct_smul, hn, Surface.gauss, mul_comm]

end Nematic.SurfaceTrace
