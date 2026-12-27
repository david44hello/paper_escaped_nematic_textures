-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SpectralWitness

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff NNReal
namespace Nematic
namespace Spectral

/-! Uniform localization on an entire positive-gap set, including
unbounded tensors. Compare two rank-one projections using the loss
in the Rayleigh quotient at each other's leading eigenvector. -/

theorem trace_projector (A : Mat) (J : CoreJet) :
    (A * J.P).trace = (J.O.transpose * A * J.O) 0 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, CoreJet.P, Matrix.mul_apply,
    Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem overlap (J K : CoreJet) :
    (J.P * K.P).trace = ((J.O.transpose * K.O) 0 0)^2 := by
  rw [trace_projector]
  simp only [CoreJet.P, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    pow_two, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem rayleigh (J K : CoreJet) :
    (J.Q * K.P).trace = ∑ a, J.eig a * ((J.O.transpose * K.O) a 0)^2 := by
  rw [trace_projector]
  have he : K.O.transpose * J.Q * K.O = (J.O.transpose * K.O).transpose *
      Matrix.diagonal J.eig * (J.O.transpose * K.O) := by
    simp only [CoreJet.Q, CoreJet.lab, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  rw [he, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

theorem loss (J K : CoreJet) {δ : ℝ} (hδ : δ ≤ J.gap) :
    δ * (1 - (J.P * K.P).trace) ≤ (J.Q * J.P).trace - (J.Q * K.P).trace := by
  let C := J.O.transpose * K.O
  have hc : C.transpose * C = 1 := by
    have hJ := mul_eq_one_comm.mp J.ortho
    simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J.O J.O.transpose, hJ, one_mul, K.ortho]
  have hn : (C 0 0)^2 + (C 1 0)^2 + (C 2 0)^2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using congrArg (fun M : Mat => M 0 0) hc
  have h₂ : δ ≤ J.eig 0 - J.eig 2 := hδ.trans (sub_le_sub_left J.order₂₃ _)
  rw [J.projection.2.2, Matrix.trace_smul, J.projection.2.1, smul_eq_mul, mul_one,
      overlap, rayleigh, Fin.sum_univ_three]
  change δ * (1 - (C 0 0)^2) ≤ J.eig 0 -
    (J.eig 0 * (C 0 0)^2 + J.eig 1 * (C 1 0)^2 + J.eig 2 * (C 2 0)^2)
  unfold CoreJet.gap at hδ
  linarith only [congrArg (δ * ·) hn, congrArg (J.eig 0 * ·) hn,
    mul_le_mul_of_nonneg_right hδ (sq_nonneg (C 1 0)),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (C 2 0))]

theorem symmetric_P (J : CoreJet) : J.P.transpose = J.P := by
  ext i j
  exact mul_comm _ _

theorem lower (J K : CoreJet) {δ : ℝ} (hj : δ ≤ J.gap) (hk : δ ≤ K.gap) :
    δ * frob (J.P - K.P) ≤ ((J.Q - K.Q) * (J.P - K.P).transpose).trace := by
  rw [tr_gram, Matrix.transpose_sub, symmetric_P J, symmetric_P K]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, J.projection.1, K.projection.1,
    J.projection.2.1, K.projection.2.1]
  linarith only [loss J K hj, loss K J hk]

theorem trace_bound (A B : Mat) (δ : ℝ) :
    2 * δ * (A * B.transpose).trace ≤ frob A + δ^2 * frob B := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    frob, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  linarith only [sq_nonneg (A i j - δ * B i j)]

theorem frob_bound (J K : CoreJet) {δ : ℝ} (h : 0 ≤ δ) (hj : δ ≤ J.gap) (hk : δ ≤ K.gap) :
    δ^2 * frob (J.P - K.P) ≤ frob (J.Q - K.Q) := by
  linarith only [trace_bound (J.Q - K.Q) (J.P - K.P) δ,
    mul_le_mul_of_nonneg_left (lower J K hj hk) h]

theorem entry_bound (A : Mat) (i j : Fin 3) : (A i j)^2 ≤ frob A :=
  (Finset.single_le_sum (f := fun b => (A i b)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun a => ∑ b, (A a b)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem distance_bound (A B : Mat) :
    frob (A - B) ≤ (3 * dist (entries A) (entries B))^2 := by
  have he (i j : Fin 3) : ((A - B) i j)^2 ≤ dist (entries A) (entries B)^2 := by
    have hd := (dist_le_pi_dist (entries A i) (entries B i) j).trans
      (dist_le_pi_dist (entries A) (entries B) i)
    rw [Real.dist_eq] at hd
    simpa [entries] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  calc
    frob (A - B) ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, dist (entries A) (entries B)^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
    _ = _ := by simp; ring

theorem entry_lipschitz (J K : CoreJet) {δ : ℝ} (h : 0 < δ) (hj : δ ≤ J.gap)
    (hk : δ ≤ K.gap) (i j : Fin 3) :
    dist (J.P i j) (K.P i j) ≤ 3 / δ * dist (entries J.Q) (entries K.Q) := by
  have he := ((mul_le_mul_of_nonneg_left (entry_bound (J.P - K.P) i j)
    (sq_nonneg δ)).trans (frob_bound J K h.le hj hk)).trans (distance_bound J.Q K.Q)
  rw [div_mul_eq_mul_div, le_div_iff₀ h, Real.dist_eq]
  apply le_of_sq_le_sq _ (by positivity)
  simpa only [mul_pow, sq_abs, Matrix.sub_apply, mul_comm _ (δ ^ 2)] using he

def separated (δ : ℝ) : Set Entries :=
  {A | ∃ J : CoreJet, entries J.Q = A ∧ δ ≤ J.gap}

theorem Kato.value {U : Set Entries} {F : Entries → Entries} (hk : Kato U F)
    (J : CoreJet) (hg : 0 < J.gap) : F (entries J.Q) = entries J.P := by
  obtain ⟨p, v, h⟩ := hk.complete J
  exact (h hg).projection

theorem Kato.extension {U : Set Entries} {F : Entries → Entries} (hk : Kato U F)
    (δ : ℝ) (h : 0 < δ) (i j : Fin 3) :
    ∃ g : Entries → ℝ, LipschitzWith ⟨3 / δ, by positivity⟩ g ∧
      EqOn (fun A => F A i j) g (separated δ) := by
  apply LipschitzOnWith.extend_real
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨J, rfl, hj⟩ _ ⟨K, rfl, hk'⟩
  rw [hk.value J (h.trans_le hj), hk.value K (h.trans_le hk')]
  exact entry_lipschitz J K h hj hk' i j

end Spectral
end Nematic
