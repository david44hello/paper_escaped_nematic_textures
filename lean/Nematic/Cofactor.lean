-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.WallLaw

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped Matrix InnerProductSpace
open Flux

theorem Frame.adjugate (f : Frame) : f.O.adjugate = f.Oᵀ := by
  have h := Matrix.adjugate_mul f.O
  rw [f.orient, one_smul] at h
  exact left_inv_eq_right_inv h (mul_eq_one_comm.mp f.ortho)

theorem Jet.adjugate (j : Jet) (i a : Fin 3) :
    j.matrix.adjugate i a = (if a = 2 then minors j i else 0) := by
  fin_cases i <;> fin_cases a <;>
    simp [Matrix.adjugate_fin_three, matrix, minors, dx, dy, det] <;> ring

/-- Every cofactor is the product of a component of the director with
the corresponding topological current component. -/
theorem current_cofactor (d : Director) (x : Space) (i a : Fin 3) :
    (d.G x).adjugate i a = current d x i * d.n x a := by
  simp only [Director.G, Frame.lab, Matrix.adjugate_mul_distrib, ← Matrix.adjugate_transpose,
    Frame.adjugate, Matrix.transpose_transpose, ← Matrix.mul_assoc]
  simp [Matrix.mul_apply, Jet.adjugate, Fin.sum_univ_succ, current, Matrix.mulVec,
    dotProduct, Director.n, Frame.axis]
  <;> ring

theorem trace_det (d : Director) (x : Space) :
    (d.G x).adjugate.trace = (d.jet x).det := by
  unfold Director.G Frame.lab
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, ← Matrix.adjugate_transpose,
    Frame.adjugate, Matrix.transpose_transpose, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Frame.ortho, one_mul]
  simp [Matrix.trace, Fin.sum_univ_succ, Jet.adjugate, minors]

namespace Cylinder

theorem vertical_u (d : Director) (x : Space) : d.u zAxis x = d.n x 2 := by
  simp [Director.u, Frame.u, Frame.proj, zAxis, Director.n, Frame.axis,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem vertical_ax (d : Director) (x : Space) : d.ax zAxis x = current d x 2 := by
  simp [Director.ax, zAxis, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_succ]

def mixed (A : Mat) (i : Fin 3) := A i i * A 2 2 - A i 2 * A 2 i

theorem transverse_eq (d : Director) (x : Space) :
    d.trans zAxis x = mixed (d.G x) 0 + mixed (d.G x) 1 := by
  rw [Director.trans, ← trace_det, vertical_u, vertical_ax, mul_comm (d.n x 2),
    ← current_cofactor]
  simp [Matrix.trace, Matrix.adjugate_fin_three, Fin.sum_univ_succ, mixed]
  <;> ring

theorem height_range (d : Director) (x : Space) : d.u zAxis x ∈ Icc (-1:ℝ) 1 := by
  rw [vertical_u]
  have h : d.n x 0 ^ 2 + d.n x 1 ^ 2 + d.n x 2 ^ 2 = 1 := (d.frame x).unit
  constructor <;> nlinarith [sq_nonneg (d.n x 0), sq_nonneg (d.n x 1)]

end Cylinder

end Nematic
