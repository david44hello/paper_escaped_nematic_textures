-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.NoSlip

@[expose] public section

noncomputable section
open scoped Matrix
namespace Nematic.PassiveStress

open Stationary

/-! Theorem 4(a). Derivative directions index the columns of the laboratory
velocity gradient. The director is the third column of `e.O` (index 2). -/

private def work (A B : Mat) : ℝ := ∑ i, ∑ j, A i j * B i j

private theorem work_add (A B X : Mat) : work (A + B) X = work A X + work B X := by
  simp only [work, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private theorem work_smul (a : ℝ) (A X : Mat) : work (a • A) X = a * work A X := by
  simp only [work, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem work_dyad (v w : Coord) (X : Mat) :
    work (Matrix.vecMulVec v w) X = v ⬝ᵥ (X *ᵥ w) := by
  simp only [work, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem work_stress (c : Leslie) (s : Strain) (e : Frame) (G X : Mat) :
    work (stress c s e G) X =
      let n := e.axis
      let d := symPart G *ᵥ n
      c.α₁ * (n ⬝ᵥ d) * (n ⬝ᵥ (X *ᵥ n)) +
        c.α₂ * (N s e ⬝ᵥ (X *ᵥ n)) + c.α₃ * (N s e ⬝ᵥ (Xᵀ *ᵥ n)) +
        c.α₄ * work (symPart G) X +
        c.α₅ * (d ⬝ᵥ (X *ᵥ n)) + c.α₆ * (d ⬝ᵥ (Xᵀ *ᵥ n)) := by
  simp only [stress, work_add, work_smul, work_dyad, Matrix.dotProduct_transpose_mulVec]

private theorem axis_eq (e : Frame) : e.axis = e.O *ᵥ ![0, 0, 1] := by
  funext i
  simp [Frame.axis, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem frame_dot (e : Frame) (v w : Coord) :
    (e.O *ᵥ v) ⬝ᵥ (e.O *ᵥ w) = v ⬝ᵥ w := by
  rw [← Matrix.dotProduct_transpose_mulVec e.O, Matrix.mulVec_mulVec, e.ortho,
    Matrix.one_mulVec, dotProduct_comm]

variable {c : Leslie} {s : Strain} {e : Frame} {G : Mat}

/-- The laboratory vector Dn is the rotated last column of the local strain. -/
theorem strain_axis (hstrain : e.Oᵀ * symPart G * e.O = s.matrix) :
    symPart G *ᵥ e.axis = e.O *ᵥ ![s.d1, s.d2, s.D33] := by
  have hcol : ![s.d1, s.d2, s.D33] = fun i => s.matrix i 2 := by
    funext i
    fin_cases i <;> rfl
  rw [hcol]
  funext i
  change (symPart G * e.O) i 2 = (e.O * s.matrix) i 2
  rw [← hstrain, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_eq_one_comm.mp e.ortho, one_mul]

/-- Laboratory form of the projected constitutive law for the molecular field. -/
theorem field_eq (c : Leslie) (hstrain : e.Oᵀ * symPart G * e.O = s.matrix) :
    H c s e = c.γ₁ • N s e + c.γ₂ • (symPart G *ᵥ e.axis - s.D33 • e.axis) := by
  rw [strain_axis hstrain]
  funext i
  simp [H, N, Strain.h₁, Strain.h₂, Frame.axis, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private theorem sym_transpose (G : Mat) : (symPart G)ᵀ = symPart G := by
  ext i j
  simp only [Matrix.transpose_apply, symPart, add_comm (G j i)]

private theorem skew_transpose (G : Mat) : (skew G)ᵀ = -skew G := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skew]
  ring

private theorem skew_normal (G : Mat) (n : Coord) : n ⬝ᵥ (skew G *ᵥ n) = 0 := by
  have h := Matrix.dotProduct_transpose_mulVec (skew G) n n
  rw [skew_transpose, Matrix.neg_mulVec, dotProduct_neg] at h
  linarith only [h]

private theorem work_sym_skew (G : Mat) : work (symPart G) (skew G) = 0 := by
  have h : work (symPart G)ᵀ (skew G)ᵀ = work (symPart G) (skew G) :=
    Finset.sum_comm
  rw [sym_transpose, skew_transpose] at h
  simp only [work, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib] at h ⊢
  linarith only [h]

/-- Parodi's relation cancels the work of the skew part of the velocity
gradient against the rotation term in the director's material derivative. -/
theorem skew_cancellation (hparodi : c.α₆ - c.α₅ = c.γ₂)
    (hstrain : e.Oᵀ * symPart G * e.O = s.matrix) :
    (∑ i, ∑ j, stress c s e G i j * skew G i j) + H c s e ⬝ᵥ (skew G *ᵥ e.axis) = 0 := by
  change work (stress c s e G) (skew G) + _ = 0
  simp only [work_stress, skew_transpose, Matrix.neg_mulVec, dotProduct_neg, work_sym_skew,
    field_eq c hstrain, add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul,
    skew_normal, Leslie.γ₁, ← hparodi]
  ring

/-- The symmetric contraction and the co-rotational work give the original
dissipation density, before the Schur complement in Theorem 4(a). -/
theorem symmetric_work (c : Leslie) (hstrain : e.Oᵀ * symPart G * e.O = s.matrix) :
    (∑ i, ∑ j, stress c s e G i j * symPart G i j) + H c s e ⬝ᵥ N s e = s.phi c := by
  have hD : work (symPart G) (symPart G) = s.Dsq := by
    rw [← s.frob_matrix, ← hstrain, strain_in_frame]
    simp only [work, frob, sq]
  change work (stress c s e G) (symPart G) + _ = _
  simp only [work_stress, sym_transpose, hD]
  rw [strain_axis hstrain, axis_eq e]
  simp only [N, H, frame_dot]
  simp [dotProduct, Fin.sum_univ_three, Strain.phi, Strain.shear, Strain.h₁, Strain.h₂, Leslie.γ₂]
  ring

private theorem work_split (A G : Mat) : work A G = work A (symPart G) + work A (skew G) := by
  have split : G = symPart G + skew G := by
    ext i j
    simp only [Matrix.add_apply, symPart, skew]
    ring
  calc
    work A G = work A (symPart G + skew G) := congrArg (work A) split
    _ = _ := by simp only [work, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Pointwise passive energy cancellation for the full laboratory velocity
gradient. Only Parodi's relation from admissibility is used here. -/
theorem energy_cancellation (hc : c.Admissible) (hstrain : e.Oᵀ * symPart G * e.O = s.matrix) :
    (∑ i, ∑ j, stress c s e G i j * G i j) + H c s e ⬝ᵥ material s e G = s.phi c := by
  change work (stress c s e G) G + _ = _
  rw [work_split, material, dotProduct_add, add_add_add_comm]
  unfold work
  rw [symmetric_work c hstrain, skew_cancellation hc.parodi hstrain, add_zero]

end Nematic.PassiveStress
