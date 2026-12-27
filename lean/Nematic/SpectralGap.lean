-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SpectralLipschitz

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic
namespace Spectral

/-! The bulk law needs a continuous gap on the whole five-dimensional
chart, not just where the leading eigenspace is simple. Derive it from
the Rayleigh estimate and the trace constraint. -/

theorem upper_eigenvalue (J K : CoreJet) :
    J.eig 0 - K.eig 0 ≤ 3 * dist (entries J.Q) (entries K.Q) := by
  have he := loss K J (sub_nonneg.mpr K.order₁₂)
  rw [zero_mul, K.projection.2.2, Matrix.trace_smul, K.projection.2.1,
      smul_eq_mul, mul_one] at he
  have hn : frob J.P = 1 := by
    rw [tr_gram, symmetric_P J, J.projection.1, J.projection.2.1]
  let z := ((J.Q - K.Q) * J.P).trace
  have hu := trace_bound (J.Q - K.Q) J.P z
  rw [symmetric_P, hn] at hu
  have hz : z^2 ≤ frob (J.Q - K.Q) := by
    change 2 * z * z ≤ _ at hu
    linarith only [hu]
  have hl : J.eig 0 - K.eig 0 ≤ z := by
    dsimp only [z]
    rw [sub_mul, Matrix.trace_sub, J.projection.2.2, Matrix.trace_smul,
      J.projection.2.1, smul_eq_mul, mul_one]
    linarith only [he]
  exact hl.trans (le_of_sq_le_sq (hz.trans (distance_bound J.Q K.Q)) (by positivity))

/-- The bottom eigenvalue is the negative of the leading eigenvalue
of the opposite tensor. Gradient slots are unused here. -/
def opposite (J : CoreJet) : CoreJet where
  O := Matrix.of fun i j => J.O i j.rev
  ortho := by
    ext i j
    have he := congrArg (fun M : Mat => M i.rev j.rev) J.ortho
    simpa [Matrix.mul_apply, Matrix.one_apply] using he
  eig := fun i => -J.eig i.rev
  order₁₂ := neg_le_neg J.order₂₃
  order₂₃ := neg_le_neg J.order₁₂
  traceless := by
    have he : (∑ a : Fin 3, J.eig a.rev) = ∑ a, J.eig a :=
      Equiv.sum_comp Fin.revPerm J.eig
    rw [Finset.sum_neg_distrib, he, J.traceless, neg_zero]
  q := 0
  symm := by intros; rfl
  p := 0
  v := 0

theorem opposite_Q (J : CoreJet) : (opposite J).Q = -J.Q := by
  ext i j
  unfold CoreJet.Q CoreJet.lab
  rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, opposite, Matrix.of_apply,
    mul_neg, neg_mul, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Equiv.sum_comp Fin.revPerm (fun a => J.O i a * J.eig a * J.O j a))

theorem gap_distance (J K : CoreJet) :
    dist J.gap K.gap ≤ 9 * dist (entries J.Q) (entries K.Q) := by
  have h₁ := upper_eigenvalue J K
  have h₂ := upper_eigenvalue K J
  have h₃ := upper_eigenvalue (opposite J) (opposite K)
  have h₄ := upper_eigenvalue (opposite K) (opposite J)
  have hn (A : Mat) : entries (-A) = -entries A := rfl
  simp only [opposite_Q, hn, dist_neg_neg] at h₃ h₄
  change -J.eig 2 - -K.eig 2 ≤ _ at h₃
  change -K.eig 2 - -J.eig 2 ≤ _ at h₄
  rw [dist_comm] at h₂ h₄
  have hj := J.traceless
  have hk := K.traceless
  rw [Fin.sum_univ_three] at hj hk
  rw [Real.dist_eq, CoreJet.gap, CoreJet.gap, abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄, hj, hk]

theorem chart_resolution (z : Core.Tensor) : ∃ J : CoreJet, J.Q = Core.matrix z := by
  obtain ⟨hs, ht⟩ := Core.tensor_range z
  obtain ⟨O, d, ho, hd, he⟩ := resolution _ hs
  have htr : ∑ a, d a = 0 := by
    rw [← he, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ho, one_mul] at ht
    simpa only [Matrix.trace, Matrix.diag_diagonal] using ht
  exact ⟨⟨O, ho, d, hd (by decide), hd (by decide), htr, 0, by intros; rfl, 0, 0⟩, he⟩

theorem chart_Q (z : Core.Tensor) : (chart z).Q = Core.matrix z := by
  let : Nonempty CoreJet := ⟨⟨1, by simp, 0, le_rfl, le_rfl, by simp, 0, by intros; rfl, 0, 0⟩⟩
  exact Classical.epsilon_spec (chart_resolution z)

theorem gap_eq (J : CoreJet) : orderedGap (Core.coordinates J.Q) = J.gap := by
  have he := gap_distance (chart (Core.coordinates J.Q)) J
  rw [chart_Q, Core.matrix_coordinates, dist_self, mul_zero] at he
  exact dist_le_zero.mp he

theorem continuous_matrix : Continuous (fun z => entries (Core.matrix z)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [entries, Core.matrix] <;> fun_prop

theorem continuous_gap : Continuous orderedGap := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp
    (continuous_matrix.continuousAt (x := z)) (ε / 9)
    (by positivity)
  refine ⟨δ, hδ, fun {w} hw => ?_⟩
  have h := gap_distance (chart w) (chart z)
  rw [chart_Q, chart_Q] at h
  exact h.trans_lt (by linarith only [hd hw])

end Spectral
end Nematic
