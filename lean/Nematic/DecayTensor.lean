-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Geometry
public import Nematic.Leslie

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Real Topology
namespace Nematic
namespace Decay

namespace Parameters
variable (p : Parameters)

theorem Positive.viscosity {p : Parameters} (h : p.Positive) : 0 < p.η :=
  lt_min (lt_min h.shear h.backflow) h.extensional

theorem Positive.critical {p : Parameters} (h : p.Positive) : 0 < p.critical :=
  mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) h.elastic) h.cone) h.dirichlet)
    (Real.sqrt_pos.mpr (div_pos h.viscosity h.rotational))

theorem Positive.rate {p : Parameters} (h : p.Positive) {ε : ℝ} (he : 0 < ε) :
    0 < p.rate ε := by
  have := h.viscosity
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := h
  unfold Parameters.rate
  positivity
end Parameters

def sinSq (e : Frame) := 1 - (e.axis 2)^2

def tilt (e : Frame) := lengthSq (e.axis - axial 1)

theorem sinSq_nonneg (e : Frame) : 0 ≤ sinSq e := by
  unfold sinSq
  linarith only [e.unit, sq_nonneg (e.axis 0), sq_nonneg (e.axis 1)]

theorem sinSq_le_tilt (e : Frame) : sinSq e ≤ tilt e := by
  simp [sinSq, tilt, lengthSq, axial, Fin.sum_univ_succ]
  linarith only [e.unit, sq_nonneg (1 - e.axis 2)]

theorem row_unit (e : Frame) :
    e.O 2 0 ^ 2 + e.O 2 1 ^ 2 + e.O 2 2 ^ 2 = 1 := by
  have hh : e.O * e.O.transpose = 1 := mul_eq_one_comm.mp e.ortho
  have h := congrArg (fun M : Mat => M 2 2) hh
  simpa [Matrix.mul_apply, Fin.sum_univ_succ, sq, add_assoc] using h

namespace Rate
variable (r : Rate) (e : Frame) (p : Parameters)

def h₁ := p.γ*r.N₁ + p.γ₂*r.x
def h₂ := p.γ*r.N₂ + p.γ₂*r.y
def field (i : Fin 3) := r.h₁ p * e.O i 0 + r.h₂ p * e.O i 1
def hSq := (r.h₁ p)^2 + (r.h₂ p)^2

theorem sq_nonnegative : 0 ≤ r.sq := by unfold sq; positivity
theorem hSq_nonnegative : 0 ≤ r.hSq p := by unfold hSq; positivity

theorem floor (hp : p.Positive) (htr : r.a + r.b + r.d = 0) :
    (1 / p.γ) * r.hSq p + 2 * p.η * r.sq ≤ r.phi p := by
  exact (el_dissipation_isotropic_floor p.γ p.shear p.extensional p.backflow
    (r.hSq p) r.a r.b r.d r.s r.x r.y htr).trans_eq
    (el_schur_complement_dissipation p.α₁ p.α₄ p.α₅ p.α₆ p.γ p.γ₂
      r.a r.b r.d r.s r.x r.y r.N₁ r.N₂ hp.rotational.ne' htr).symm

theorem field_bound : (r.field e p 2)^2 ≤ r.hSq p * sinSq e := by
  have h : sinSq e = (e.O 2 0)^2 + (e.O 2 1)^2 := by
    unfold sinSq Frame.axis
    linarith only [row_unit e]
  rw [h]
  unfold field hSq
  linarith only [sq_nonneg (r.h₁ p * e.O 2 1 - r.h₂ p * e.O 2 0)]

theorem field_normal : ∑ i, r.field e p i * e.axis i = 0 := by
  have h0 := congrArg (fun A : Mat => A 0 2) e.ortho
  have h1 := congrArg (fun A : Mat => A 1 2) e.ortho
  simp [Matrix.mul_apply] at h0 h1
  simp only [field, Frame.axis, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, h0, h1, mul_zero, add_zero]

theorem field_norm : lengthSq (r.field e p) = r.hSq p := by
  have h0 := congrArg (fun A : Mat => A 0 0) e.ortho
  have h1 := congrArg (fun A : Mat => A 1 1) e.ortho
  have h01 := congrArg (fun A : Mat => A 0 1) e.ortho
  simp [Matrix.mul_apply, Fin.sum_univ_succ] at h0 h1 h01
  simp [lengthSq, field, hSq, Fin.sum_univ_succ]
  linear_combination (r.h₁ p)^2 * h0 + (r.h₂ p)^2 * h1 + 2 * r.h₁ p * r.h₂ p * h01

/-- Contraction of the laboratory tensor with the director projector. -/
def contract (v : Coord) (A : Mat) := ∑ i, ∑ j, v i * v j * A i j

theorem longitudinal : contract e.axis (r.lab e) = r.d := by
  have h : e.O.transpose * (r.lab e * e.O) = r.matrix := by
    unfold lab
    rw [Matrix.mul_assoc (e.O * r.matrix), e.ortho, Matrix.mul_one,
      ← Matrix.mul_assoc, e.ortho, Matrix.one_mul]
  calc
    _ = (e.O.transpose * (r.lab e * e.O)) 2 2 := by
      simp only [contract, Frame.axis, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = r.d := by rw [h]; rfl

theorem frob_eq : frob (r.lab e) = r.sq := by
  have h : r.lab e * (r.lab e).transpose =
      e.O * (r.matrix * r.matrix.transpose) * e.O.transpose := by
    simp only [lab, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc e.O.transpose e.O, e.ortho, one_mul]
  rw [tr_gram, h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, e.ortho, one_mul, ← tr_gram]
  simp [frob, matrix, sq, Fin.sum_univ_succ]
  ring

/-- The difference between the active and vertical projectors in the local frame. -/
def projectorDiff (e : Frame) (ij : Fin 3 × Fin 3) : ℝ :=
  (if ij.1 = 2 ∧ ij.2 = 2 then 1 else 0) - e.O 2 ij.1 * e.O 2 ij.2

theorem tensor_norm :
    ∑ ij, (projectorDiff e ij)^2 = 2 * sinSq e := by
  calc
    _ = (e.O 2 0 ^ 2 + e.O 2 1 ^ 2 + e.O 2 2 ^ 2)^2 - 2 * (e.O 2 2)^2 + 1 := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_succ, projectorDiff]
      ring
    _ = _ := by rw [row_unit]; unfold sinSq Frame.axis; ring

theorem active_tensor :
    (r.d - r.lab e 2 2)^2 ≤ (2 * sinSq e) * r.sq := by
  let D : Fin 3 × Fin 3 → ℝ := fun ij => r.matrix ij.1 ij.2
  have hd : ∑ ij, (D ij)^2 = r.sq := by
    simp [D, Fintype.sum_prod_type, Fin.sum_univ_succ, matrix, sq]
    ring
  have hdiff : ∑ ij, projectorDiff e ij * D ij = r.d - r.lab e 2 2 := by
    simp [D, Fintype.sum_prod_type, Fin.sum_univ_succ, projectorDiff,
      lab, Matrix.mul_apply, matrix]
    ring
  rw [← hdiff, ← tensor_norm, ← hd]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end Rate
end Decay
end Nematic
