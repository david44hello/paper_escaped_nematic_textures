-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Field

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped ContDiff

theorem Frame.unit (e : Frame) :
    e.axis 0 ^ 2 + e.axis 1 ^ 2 + e.axis 2 ^ 2 = 1 := by
  have h := congrArg (fun M : Mat => M 2 2) e.ortho
  simpa [axis, Matrix.mul_apply, Fin.sum_univ_succ, sq, add_assoc] using h

theorem tr_gram (M : Mat) : frob M = (M * M.transpose).trace := by
  simp [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]

theorem Frame.lab_grad (e : Frame) (j : Jet) : frob (e.lab j) = j.grad := by
  have ht (M : Mat) : (e.O * M * e.O.transpose).trace = M.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, e.ortho, one_mul]
  have h : e.lab j * (e.lab j).transpose = e.O * (j.matrix * j.matrix.transpose) * e.O.transpose := by
    simp only [lab, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc e.O.transpose e.O, e.ortho, one_mul]
  rw [tr_gram, h, ht, ← tr_gram]
  simp [frob, Jet.matrix, Jet.grad, Fin.sum_univ_succ]
  <;> ring

theorem Frame.lab_null (e : Frame) (j : Jet) : nullTerm (e.lab j) = -2*j.det := by
  have ht (M : Mat) : (e.O * M * e.O.transpose).trace = M.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, e.ortho, one_mul]
  have h : e.lab j * e.lab j = e.O * (j.matrix * j.matrix) * e.O.transpose := by
    simp only [lab, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc e.O.transpose e.O, e.ortho, one_mul]
  unfold nullTerm
  rw [h, ht, show (e.lab j).trace = j.matrix.trace from ht _]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ, Jet.det, Jet.matrix]
  <;> ring

theorem kpw_pos (s t k q : ℝ) (hk : 0 < k) (hq : 0 < q) (hqt : q < 2*min s t) :
    0 < kpw s t k q := by
  have h1 := min_le_left s t
  have h2 := min_le_right s t
  exact lt_min (by linarith) (lt_min (by linarith) (lt_min hq hk))

theorem Jet.grad_nonneg (j : Jet) : 0 ≤ j.grad := by unfold grad; positivity

theorem Jet.coercive (j : Jet) (s t k q : ℝ) :
    kpw s t k q / 2 * j.grad ≤ j.energy s t k q := by
  have h := of_pointwise_coercivity s t k q (j.a+j.d) (j.c-j.b)
    (((j.a-j.d)^2+(j.b+j.c)^2)/2) (j.x^2+j.y^2) (by positivity) (by positivity)
  dsimp only at h
  unfold grad energy det kpw
  linarith only [h]

theorem Jet.equal_energy (j : Jet) (k : ℝ) : j.energy k k k k = k/2*j.grad := by
  unfold energy det grad
  ring

def Scalar.wall (f : Scalar) (D : Body) := ∫ x, (f.tr x)^2 ∂D.σ

def Director.grad (d : Director) (D : Body) := ∫ x, (d.jet x).grad ∂D.μ

namespace FiniteJet

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {j : X → Jet}

theorem grad (h : FiniteJet μ j) : Integrable (fun x => (j x).grad) μ :=
  ((((h.a.integrable_sq.add h.b.integrable_sq).add h.c.integrable_sq).add
    h.d.integrable_sq).add h.x.integrable_sq).add h.y.integrable_sq

theorem det (h : FiniteJet μ j) : Integrable (fun x => (j x).det) μ :=
  (memLp_one_iff_integrable.mp (h.a.mul h.d)).sub (memLp_one_iff_integrable.mp (h.b.mul h.c))

theorem energy (h : FiniteJet μ j) (s t k q : ℝ) :
    Integrable (fun x => (j x).energy s t k q) μ :=
  ((((h.a.add h.d).integrable_sq.const_mul (s/2)).add
    ((h.c.sub h.b).integrable_sq.const_mul (t/2))).add
    ((h.x.integrable_sq.add h.y.integrable_sq).const_mul (k/2))).sub (h.det.const_mul q)

end FiniteJet

/-- Explicit positive pointwise example in both anchoring regimes. -/
theorem bend_example : (Jet.mk 0 0 0 0 1 0).energy 3 2 4 1 = 2 ∧
    kpw 3 2 4 1 = 1 := by
  norm_num [Jet.energy, Jet.det, kpw, min_def]

end Nematic
