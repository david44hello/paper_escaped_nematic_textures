-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SpectralGap

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic
namespace Spectral

theorem idempotent (n : Coord) (hn : ∑ a, n a * n a = 1) :
    projector n * projector n = projector n := by
  ext i j
  simp only [projector, Matrix.mul_apply, Matrix.of_apply]
  calc
    _ = n i * (∑ a, n a * n a) * n j := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = _ := by rw [hn, mul_one]

theorem uniaxial_spectrum (J : CoreJet) (S : ℝ) (n : Coord) (hn : ∑ a, n a * n a = 1)
    (he : J.Q = uniaxial S n) (i : Fin 3) :
    J.eig i = 2*S/3 ∨ J.eig i = -S/3 := by
  let A := S • projector n
  let d : Coord := fun j => J.eig j + S/3
  have ha : J.Q + (S/3) • (1 : Mat) = A := by
    rw [he, uniaxial, smul_sub, smul_smul, show S * (1 / 3) = S / 3 by ring, sub_add_cancel]
  have hh : A * A = S • A := by
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, idempotent n hn]
  have hd : A * J.O = J.O * Matrix.diagonal d := by
    rw [← ha, add_mul, J.spectral.2.2, Matrix.smul_mul, one_mul]
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, d]
    ring
  have hm : Matrix.diagonal d * Matrix.diagonal d = S • Matrix.diagonal d := by
    have ht := congrArg (fun M : Mat => J.O.transpose * (M * J.O)) hh
    rw [Matrix.mul_assoc A A J.O, hd, ← Matrix.mul_assoc A J.O, hd, Matrix.smul_mul,
      hd, Matrix.mul_smul, ← Matrix.mul_assoc J.O.transpose J.O, J.ortho, one_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, J.ortho, one_mul] at ht
    exact ht
  have h := congrArg (fun M : Mat => M i i) hm
  simp only [Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Matrix.smul_apply,
    smul_eq_mul, d] at h
  have hp : (J.eig i - 2*S/3) * (J.eig i - -S/3) = 0 := by linarith only [h]
  exact (mul_eq_zero.mp hp).imp sub_eq_zero.mp sub_eq_zero.mp

theorem equilibrium (J : CoreJet) {S : ℝ} (hS : 0 < S)
    (n : Coord) (hn : ∑ a, n a * n a = 1) (he : J.Q = uniaxial S n) :
    J.eig 0 = 2*S/3 ∧ J.eig 1 = -S/3 := by
  have ht := J.traceless
  rw [Fin.sum_univ_three] at ht
  have hh := uniaxial_spectrum J S n hn he
  constructor
  · exact (hh 0).resolve_right (by
      intro h
      linarith only [hS, J.order₁₂, J.order₂₃, ht, h])
  · refine (hh 1).resolve_left ?_
    intro h
    rcases hh 2 with h₂ | h₂ <;> linarith only [hS, J.order₁₂, ht, h, h₂]

theorem Potential.bulkLaw {fB : Mat → ℝ} {feq S : ℝ} (h : Potential fB feq S) :
    Core.BulkLaw fB feq orderedGap S where
  positive := h.positive
  continuous := h.continuous
  coercive := h.coercive
  nonnegative := h.nonnegative
  equilibrium := by
    intro z hz
    obtain ⟨n, hn, he⟩ := h.minima z hz
    exact ⟨chart z, (chart_Q z).symm, equilibrium _ h.positive n hn ((chart_Q z).trans he)⟩
  gap := gap_eq
  continuousGap := continuous_gap

end Spectral
end Nematic
