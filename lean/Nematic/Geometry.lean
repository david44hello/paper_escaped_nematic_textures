-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Definitions

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped ContDiff

def frob (M : Mat) := ∑ i, ∑ l, (M i l)^2
def nullTerm (M : Mat) := (M * M).trace - M.trace^2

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

def kpw (s t k q : ℝ) := min (2*s-q) (min (2*t-q) (min q k))
theorem kpw_pos (s t k q : ℝ) (hk : 0 < k) (hq : 0 < q) (hqt : q < 2*min s t) :
    0 < kpw s t k q := by
  have h1 := min_le_left s t
  have h2 := min_le_right s t
  exact lt_min (by linarith) (lt_min (by linarith) (lt_min hq hk))

theorem Jet.grad_nonneg (j : Jet) : 0 ≤ j.grad := by unfold grad; positivity

theorem of_pointwise_coercivity
    (K₁ K₂ K₃ K24 S T Δ_sq B_sq : ℝ)
    (hΔ : 0 ≤ Δ_sq) (hB : 0 ≤ B_sq) :
    let k_pw := min (2 * K₁ - K24) (min (2 * K₂ - K24) (min K24 K₃))
    ((2 * K₁ - K24) / 4) * S ^ 2 + ((2 * K₂ - K24) / 4) * T ^ 2 +
      (K24 / 2) * Δ_sq + (K₃ / 2) * B_sq ≥
      (k_pw / 2) * (S ^ 2 / 2 + T ^ 2 / 2 + Δ_sq + B_sq) := by
  intro k_pw
  have h1 : k_pw ≤ 2 * K₁ - K24 := min_le_left _ _
  have h2 : k_pw ≤ 2 * K₂ - K24 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h3 : k_pw ≤ K24 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have h4 : k_pw ≤ K₃ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have t1 : (k_pw / 4) * S ^ 2 ≤ ((2 * K₁ - K24) / 4) * S ^ 2 := by nlinarith [sq_nonneg S]
  have t2 : (k_pw / 4) * T ^ 2 ≤ ((2 * K₂ - K24) / 4) * T ^ 2 := by nlinarith [sq_nonneg T]
  have t3 : (k_pw / 2) * Δ_sq ≤ (K24 / 2) * Δ_sq := by nlinarith
  have t4 : (k_pw / 2) * B_sq ≤ (K₃ / 2) * B_sq := by nlinarith
  linarith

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

def Director.grad (d : Director) (D : Body) := ∫ x, (d.jet x).grad ∂D.μ

/-- Square integrability in the moving orthonormal frame. -/
structure FiniteJet {X : Type*} [MeasurableSpace X] (μ : Measure X) (j : X → Jet) : Prop where
  a : MemLp (fun x => (j x).a) 2 μ
  b : MemLp (fun x => (j x).b) 2 μ
  c : MemLp (fun x => (j x).c) 2 μ
  d : MemLp (fun x => (j x).d) 2 μ
  x : MemLp (fun x => (j x).x) 2 μ
  y : MemLp (fun x => (j x).y) 2 μ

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

end Nematic
