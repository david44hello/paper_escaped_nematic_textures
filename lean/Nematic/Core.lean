-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Boundary
public import Nematic.Geometry

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

/-! ## Theorem 2(c), Landau–de Gennes defect cores

The spatial derivative index always refers to laboratory coordinates. Only
the two matrix indices of each derivative are initially in the eigenbasis.
This distinction matters in the contractions multiplying L₂ and L₃.
-/

namespace CoreJet

theorem spectral (J : CoreJet) :
    J.Q.transpose = J.Q ∧ J.Q.trace = 0 ∧ J.Q * J.O = J.O * Matrix.diagonal J.eig := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Q, lab, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · rw [Q, lab, Matrix.trace_mul_comm, ← Matrix.mul_assoc, J.ortho, one_mul]
    simpa only [Matrix.trace, Matrix.diag_diagonal] using J.traceless
  · rw [Q, lab, Matrix.mul_assoc, J.ortho, mul_one]

theorem projection (J : CoreJet) :
    J.P * J.P = J.P ∧ J.P.trace = 1 ∧ J.Q * J.P = J.eig 0 • J.P := by
  have ho : ∑ i, J.O i 0 * J.O i 0 = 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun A : Mat => A 0 0) J.ortho
  refine ⟨?_, ho, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, P, Matrix.of_apply]
    calc
      _ = J.O i 0 * (∑ a, J.O a 0 * J.O a 0) * J.O j 0 := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = _ := by rw [ho, mul_one]
  · ext i j
    have he := congrArg (fun A : Mat => A i 0) J.spectral.2.2
    simp only [Matrix.mul_diagonal] at he
    rw [Matrix.mul_apply] at he
    simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      ← mul_assoc, ← Finset.sum_mul]
    rw [he, mul_comm (J.O i 0)]

theorem frob_lab (J : CoreJet) (A : Mat) : frob (J.lab A) = frob A := by
  have h : J.lab A * (J.lab A).transpose = J.lab (A * A.transpose) := by
    simp only [lab, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J.O.transpose J.O, J.ortho, one_mul]
  rw [tr_gram, h, tr_gram, lab, Matrix.trace_mul_comm, ← Matrix.mul_assoc, J.ortho, one_mul]

theorem gradQ_nonneg (J : CoreJet) : 0 ≤ J.gradQ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gradP_nonneg (J : CoreJet) : 0 ≤ J.gradP :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem divSq_nonneg (J : CoreJet) : 0 ≤ J.divSq :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem projection_norm (J : CoreJet) (h : J.Differential) (k : Fin 3) :
    frob (J.dP k) = 2 * ∑ a, (J.v k a)^2 := by
  rw [dP, frob_lab]
  simp [frob, Fin.sum_univ_succ, h.projection, h.normal]
  ring

/-- Keep the two symmetric pairs involving the leading eigendirection. -/
theorem four_entries (J : CoreJet) (k : Fin 3) :
    2 * (J.q k 1 0)^2 + 2 * (J.q k 2 0)^2 ≤ frob (J.dQ k) := by
  rw [dQ, frob_lab]
  simp only [frob, Fin.sum_univ_three, J.symm k 0 1, J.symm k 0 2]
  linarith only [sq_nonneg (J.q k 0 0), sq_nonneg (J.q k 1 1), sq_nonneg (J.q k 1 2),
    sq_nonneg (J.q k 2 1), sq_nonneg (J.q k 2 2)]

theorem directional (J : CoreJet) (h : J.Differential) (k : Fin 3) :
    J.gap^2 * frob (J.dP k) ≤ frob (J.dQ k) := by
  apply le_trans _ (J.four_entries k)
  rw [J.projection_norm h, h.eigen k 1 (by decide), h.eigen k 2 (by decide)]
  simp only [Fin.sum_univ_three, h.normal, gap, mul_pow]
  linarith only [ldg_biaxial_gradient_bridge (J.eig 0) (J.eig 1) (J.eig 2)
    (J.v k 1) (J.v k 2) J.order₁₂ J.order₂₃]

/-- The local norm identity and the pointwise estimate in Theorem 2(c).
The two smaller eigenvalues can coincide. -/
theorem pointwise (J : CoreJet) (h : J.Differential) :
    J.gradP = 2 * J.gradE ∧ J.gap^2 * J.gradP ≤ J.gradQ := by
  constructor
  · simp only [gradP, gradE, J.projection_norm h, Finset.mul_sum]
  · rw [gradP, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => J.directional h k

end CoreJet

namespace Core

variable {X : Type*} [MeasurableSpace X]

/-- The analytic data for the comparison. The local differential identities
are only used where the leading eigenvalue is simple. No integrability of
the projection gradient near a vanishing gap is required. -/
structure Data (μ : Measure X) (J : X → CoreJet) (fB : Mat → ℝ) (feq : ℝ) : Prop where
  gradient : ∀ i j k, MemLp (fun x => (J x).dQ i j k) 2 μ
  gap : Measurable (fun x => (J x).gap)
  projection : AEStronglyMeasurable (fun x => (J x).gradP) (μ.restrict {x | 0 < (J x).gap})
  differential : ∀ᵐ x ∂μ, 0 < (J x).gap → (J x).Differential
  bulk : Integrable (fun x => fB (J x).Q - feq) μ
  minimum : ∀ᵐ x ∂μ, 0 ≤ fB (J x).Q - feq

/-- The second branch uses precisely the weak null-Lagrangian identity
permitted in Theorem 2(c). The first needs no boundary information. -/
def Regime (μ : Measure X) (J : X → CoreJet) (L₂ L₃ : ℝ) : Prop :=
  (0 ≤ L₂ ∧ L₃ = 0) ∨
    (0 ≤ L₂ + L₃ ∧ (∫ x, (J x).mixed ∂μ) = ∫ x, (J x).divSq ∂μ)

variable {μ : Measure X} {J : X → CoreJet} {fB : Mat → ℝ} {feq η S L₁ L₂ L₃ β : ℝ}

theorem Data.integrable_gradQ (h : Data μ J fB feq) :
    Integrable (fun x => (J x).gradQ) μ := by
  unfold CoreJet.gradQ frob
  refine integrable_finsetSum _ fun k _ => ?_
  refine integrable_finsetSum _ fun i _ => ?_
  exact integrable_finsetSum _ fun j _ => (h.gradient k i j).integrable_sq

theorem Data.integrable_divSq (h : Data μ J fB feq) :
    Integrable (fun x => (J x).divSq) μ := by
  unfold CoreJet.divSq
  refine integrable_finsetSum _ fun k _ => ?_
  exact (memLp_finsetSum Finset.univ fun i _ => h.gradient i i k).integrable_sq

theorem Data.integrable_mixed (h : Data μ J fB feq) :
    Integrable (fun x => (J x).mixed) μ := by
  unfold CoreJet.mixed
  refine integrable_finsetSum _ fun i _ => ?_
  refine integrable_finsetSum _ fun j _ => ?_
  refine integrable_finsetSum _ fun k _ => ?_
  exact memLp_one_iff_integrable.mp ((h.gradient i j k).mul (h.gradient j i k))

theorem Data.integrable_primary (h : Data μ J fB feq) (L₁ : ℝ) :
    Integrable (fun x => (J x).primary L₁ fB feq) μ :=
  (h.integrable_gradQ.const_mul (L₁ / 2)).add h.bulk

theorem Data.integrable_secondary (h : Data μ J fB feq) (L₂ L₃ : ℝ) :
    Integrable (fun x => (J x).secondary L₂ L₃) μ :=
  (h.integrable_divSq.const_mul (L₂ / 2)).add (h.integrable_mixed.const_mul (L₃ / 2))

theorem Data.secondary_nonneg (h : Data μ J fB feq) (hr : Regime μ J L₂ L₃) :
    0 ≤ ∫ x, (J x).secondary L₂ L₃ ∂μ := by
  have hd : 0 ≤ ∫ x, (J x).divSq ∂μ := integral_nonneg fun x => (J x).divSq_nonneg
  unfold CoreJet.secondary
  rw [integral_add (h.integrable_divSq.const_mul _) (h.integrable_mixed.const_mul _),
    integral_const_mul, integral_const_mul]
  rcases hr with ⟨h₂, rfl⟩ | ⟨h₂₃, hid⟩
  · rw [zero_div, zero_mul, add_zero]
    exact mul_nonneg (div_nonneg h₂ (by norm_num)) hd
  · rw [hid, ← add_mul, ← add_div]
    exact mul_nonneg (div_nonneg h₂₃ (by norm_num)) hd

theorem Data.measurable_exterior (h : Data μ J fB feq) (η S : ℝ) :
    MeasurableSet (exterior J η S) :=
  measurableSet_le measurable_const h.gap

theorem Data.on_exterior (h : Data μ J fB feq) (ht : 0 < η * S) :
    ∀ᵐ x ∂μ.restrict (exterior J η S), (η * S)^2 * (J x).gradP ≤ (J x).gradQ := by
  rw [ae_restrict_iff' (h.measurable_exterior η S)]
  filter_upwards [h.differential] with x hx
  intro (he : η * S ≤ (J x).gap)
  have hp := (J x).pointwise (hx (ht.trans_le he))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le he 2) (J x).gradP_nonneg).trans hp.2

/-- The pointwise bound gives integrability of the squared projection
gradient on each positive threshold set. -/
theorem Data.integrable_gradP (h : Data μ J fB feq) (ht : 0 < η * S) :
    IntegrableOn (fun x => (J x).gradP) (exterior J η S) μ := by
  have hs : exterior J η S ⊆ {x | 0 < (J x).gap} := fun _ hx => ht.trans_le hx
  have hm := h.projection.mono_measure (Measure.restrict_mono hs le_rfl)
  apply (h.integrable_gradQ.integrableOn.div_const ((η * S)^2)).mono_nonneg hm
    (Eventually.of_forall fun x => (J x).gradP_nonneg)
  filter_upwards [h.on_exterior ht] with x hx
  exact (le_div_iff₀' (pow_pos ht 2)).mpr hx

theorem Data.exterior_bound (h : Data μ J fB feq) (h₁ : 0 < L₁) (ht : 0 < η * S) :
    L₁ / 2 * η^2 * S^2 * (∫ x in exterior J η S, (J x).gradP ∂μ) ≤
      ∫ x in exterior J η S, (J x).primary L₁ fB feq ∂μ := by
  have hi : Integrable (fun x => (J x).gradP) (μ.restrict (exterior J η S)) :=
    h.integrable_gradP ht
  have hb := ae_restrict_of_ae (s := exterior J η S) h.minimum
  rw [mul_assoc (L₁ / 2) (η^2) (S^2), ← mul_pow, ← integral_const_mul]
  apply integral_mono_ae (hi.const_mul _) (h.integrable_primary L₁).integrableOn
  filter_upwards [h.on_exterior ht, hb] with x hx hmin
  dsimp only [CoreJet.primary]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans (le_add_of_nonneg_right hmin)

variable [IsFiniteMeasure μ]

theorem Data.core_bound (h : Data μ J fB feq) (h₁ : 0 < L₁)
    (hβ : ∀ᵐ x ∂μ, (J x).gap ≤ η * S → β ≤ fB (J x).Q - feq) :
    β * μ.real (region J η S) ≤ ∫ x in region J η S, (J x).primary L₁ fB feq ∂μ := by
  have hc : MeasurableSet (region J η S) := (h.measurable_exterior η S).compl
  rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
  apply integral_mono_ae (integrable_const β) (h.integrable_primary L₁).integrableOn
  apply (ae_restrict_iff' hc).mpr
  filter_upwards [hβ] with x hx
  intro (he : ¬η * S ≤ (J x).gap)
  exact (hx (le_of_not_ge he)).trans (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (J x).gradQ_nonneg))

/-- The integrated comparison. The secondary density may have either sign
at an individual point. Its integral is discarded before the partition. -/
theorem Data.global_bound (h : Data μ J fB feq) (h₁ : 0 < L₁) (ht : 0 < η * S)
    (hr : Regime μ J L₂ L₃)
    (hβ : ∀ᵐ x ∂μ, (J x).gap ≤ η * S → β ≤ fB (J x).Q - feq) :
    L₁ / 2 * η^2 * S^2 * (∫ x in exterior J η S, (J x).gradP ∂μ) +
      β * μ.real (region J η S) ≤ ∫ x, (J x).density L₁ L₂ L₃ fB feq ∂μ := by
  have hi := h.integrable_primary L₁
  unfold CoreJet.density
  rw [integral_add hi (h.integrable_secondary L₂ L₃)]
  apply le_trans _ (le_add_of_nonneg_right (h.secondary_nonneg hr))
  rw [← integral_add_compl (h.measurable_exterior η S) hi]
  exact add_le_add (h.exterior_bound h₁ ht) (h.core_bound h₁ hβ)

/-- Named conclusions of the defect core theorem, including finiteness
of the integrals and the resulting volume estimate. -/
structure Conclusions (μ : Measure X) (J : X → CoreJet) (fB : Mat → ℝ)
    (feq L₁ L₂ L₃ η S β : ℝ) : Prop where
  pointwise : ∀ᵐ x ∂μ, 0 < (J x).gap →
    (J x).gradP = 2 * (J x).gradE ∧ (J x).gap^2 * (J x).gradP ≤ (J x).gradQ
  integrable_projection : IntegrableOn (fun x => (J x).gradP) (exterior J η S) μ
  integrable_energy : Integrable (fun x => (J x).density L₁ L₂ L₃ fB feq) μ
  secondary_nonneg : 0 ≤ ∫ x, (J x).secondary L₂ L₃ ∂μ
  global_bound : L₁ / 2 * η^2 * S^2 * (∫ x in exterior J η S, (J x).gradP ∂μ) +
    β * μ.real (region J η S) ≤ ∫ x, (J x).density L₁ L₂ L₃ fB feq ∂μ
  volume_bound : μ.real (region J η S) ≤ (∫ x, (J x).density L₁ L₂ L₃ fB feq ∂μ) / β

/-- Theorem 2(c) on a finite measure space. Supply any positive lower bound
on the closed low-gap set, in particular the infimum from the paper.
The core itself is the strict sublevel set, so equality at the threshold
is included in the exterior. -/
theorem defect_cores (h : Data μ J fB feq) (h₁ : 0 < L₁) (hr : Regime μ J L₂ L₃)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hS : 0 < S) (hb : 0 < β)
    (hβ : ∀ᵐ x ∂μ, (J x).gap ≤ η * S → β ≤ fB (J x).Q - feq) :
    Conclusions μ J fB feq L₁ L₂ L₃ η S β := by
  have ht := mul_pos hη.1 hS
  have hbound := h.global_bound h₁ ht hr hβ
  refine ⟨?_, h.integrable_gradP ht, (h.integrable_primary L₁).add
    (h.integrable_secondary L₂ L₃), h.secondary_nonneg hr, hbound, ?_⟩
  · filter_upwards [h.differential] with x hx
    exact fun hg => (J x).pointwise (hx hg)
  · have hp : 0 ≤ ∫ x in exterior J η S, (J x).gradP ∂μ :=
      integral_nonneg fun x => (J x).gradP_nonneg
    exact (le_div_iff₀' hb).mpr ((le_add_of_nonneg_left (by positivity)).trans hbound)

/-! ### A two-point example with a genuine weak cancellation

With counting measure we can test the entire integral comparison on
two jets. Here S₊ = 3, and the potential is the squared Frobenius norm
of (Q - 2I)(Q + I). It vanishes at eigenvalues (2, -1, -1). -/
namespace Example

def potential (A : Mat) : ℝ := frob (A * A - A - (2 : ℝ) • (1 : Mat))

theorem potential_spectral (j : CoreJet) :
    potential j.Q = ∑ i, (j.eig i ^ 2 - j.eig i - 2)^2 := by
  have hmul : j.Q * j.Q = j.lab (Matrix.diagonal j.eig * Matrix.diagonal j.eig) := by
    rw [show j.Q * j.Q = j.Q * (j.O * Matrix.diagonal j.eig * j.O.transpose) from rfl,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, j.spectral.2.2]
    simp only [CoreJet.lab, Matrix.mul_assoc]
  have h₁ : j.lab ((2 : ℝ) • (1 : Mat)) = (2 : ℝ) • (1 : Mat) := by
    rw [CoreJet.lab, Matrix.mul_smul, mul_one, Matrix.smul_mul, mul_eq_one_comm.mpr j.ortho]
  have hsub (A B : Mat) : j.lab A - j.lab B = j.lab (A - B) := by
    simp only [CoreJet.lab, mul_sub, sub_mul]
  have h₂ : (2 : ℝ) • (1 : Mat) = Matrix.diagonal (fun _ => (2 : ℝ)) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1
    ext i
    simp
  rw [potential, hmul, CoreJet.Q, ← h₁, hsub, hsub, j.frob_lab,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub, h₂, Matrix.diagonal_sub]
  simp [frob, Matrix.diagonal_apply, sq]

/-- A uniform lower bound over *all* ordered traceless spectra with
gap at most 3/2. No claim of optimality of this particular β is needed. -/
theorem low_gap (j : CoreJet) (hg : j.gap ≤ 1 / 2 * 3) : 1 ≤ potential j.Q := by
  rw [potential_spectral, Fin.sum_univ_three]
  have ht := j.traceless
  rw [Fin.sum_univ_three] at ht
  have h₁ := j.order₁₂
  have h₂ := j.order₂₃
  unfold CoreJet.gap at hg
  have aux (a : ℝ) (ha : -(1 / 2) ≤ a) (hb : a ≤ 1) : 1 ≤ (a^2 - a - 2)^2 := by
    have ht' : a^2 - a - 2 ≤ -1 := by
      nlinarith only [ha, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    nlinarith only [ht', sq_nonneg (a^2 - a - 2 + 1)]
  rcases le_total (j.eig 0) 1 with ha | ha
  · exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (aux _ (by linarith) ha) (sq_nonneg _)) (sq_nonneg _)
  rcases le_total (j.eig 1) 1 with hb | hb
  · exact le_add_of_le_of_nonneg
      (le_add_of_nonneg_of_le (sq_nonneg _) (aux _ (by linarith) hb)) (sq_nonneg _)
  · have hc : j.eig 2 ≤ -2 := by linarith
    have hpoly : 1 ≤ j.eig 2 ^ 2 - j.eig 2 - 2 := by
      nlinarith only [hc, sq_nonneg (j.eig 2 + 2)]
    exact le_add_of_nonneg_of_le (by positivity) ((one_le_sq_iff₀
      (zero_le_one.trans hpoly)).mpr hpoly)

/-- Two off-diagonal pairs with a relative sign depending on the atom. -/
def tangent (b : Bool) (k : Fin 3) : Coord :=
  ![0, if k = 1 then 1 else 0, if k = 2 then (if b then 1 else -1) else 0]

def pair (b : Bool) (k : Fin 3) : Mat := Matrix.of fun i j =>
  tangent b k i * (if j = 0 then 1 else 0) + (if i = 0 then 1 else 0) * tangent b k j

def field (b : Bool) : CoreJet where
  O := 1
  ortho := by simp
  eig := if b then ![2, -1, -1] else 0
  order₁₂ := by cases b <;> norm_num
  order₂₃ := by cases b <;> norm_num
  traceless := by cases b <;> norm_num [Fin.sum_univ_three]
  q := fun k => (3 : ℝ) • pair b k
  symm := by
    intro k i j
    simp only [Matrix.smul_apply, pair, Matrix.of_apply]
    rw [mul_comm (tangent b k i), mul_comm _ (tangent b k j), add_comm]
  p := pair b
  v := tangent b

theorem differential : (field true).Differential := by
  refine ⟨fun _ => rfl, ?_, fun _ _ _ => rfl⟩
  intro k a ha
  fin_cases a
  · exact (ha rfl).elim
  · norm_num [field, pair, tangent]
  · norm_num [field, pair, tangent]

theorem data : Data Measure.count field potential 0 where
  gradient := fun _ _ _ => MemLp.of_discrete
  gap := measurable_of_finite _
  projection := .of_discrete
  differential := ae_of_all _ fun b => by
    cases b
    · norm_num [field, CoreJet.gap]
    · exact fun _ => differential
  bulk := memLp_one_iff_integrable.mp MemLp.of_discrete
  minimum := ae_of_all _ fun b => by
    rw [sub_zero, potential_spectral]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem exterior_eq : exterior field (1 / 2) 3 = {true} := by
  ext b
  cases b <;> norm_num [exterior, field, CoreJet.gap]

theorem region_eq : region field (1 / 2) 3 = {false} := by
  rw [region, exterior_eq]
  ext b
  cases b <;> simp

theorem gradient (b : Bool) : (field b).gradQ = 36 := by
  cases b <;> norm_num [CoreJet.gradQ, CoreJet.dQ, CoreJet.lab, frob,
    Fin.sum_univ_three, field, pair, tangent]

theorem projection_gradient : (field true).gradP = 4 := by
  rw [((field true).pointwise differential).1]
  norm_num [CoreJet.gradE, Fin.sum_univ_three, field, tangent]

theorem divergence (b : Bool) : (field b).divSq = if b then 36 else 0 := by
  cases b <;> norm_num [CoreJet.divSq, CoreJet.dQ, CoreJet.lab, Fin.sum_univ_three,
    field, pair, tangent]

theorem mixed (b : Bool) : (field b).mixed = 18 := by
  cases b <;> norm_num [CoreJet.mixed, CoreJet.dQ, CoreJet.lab, Fin.sum_univ_three,
    field, pair, tangent]

theorem bulk (b : Bool) : potential (field b).Q = if b then 0 else 12 := by
  rw [potential_spectral]
  cases b <;> norm_num [field, Fin.sum_univ_three]

theorem weak_identity : (∫ b, (field b).mixed ∂Measure.count) =
    ∫ b, (field b).divSq ∂Measure.count := by
  rw [integral_count, integral_count, Fintype.sum_bool, Fintype.sum_bool]
  norm_num [mixed, divergence]

/-- Apply the comparison in both branches. The second choice has L₂ < 0. -/
theorem both_regimes :
    Conclusions Measure.count field potential 0 2 1 0 (1 / 2) 3 1 ∧
    Conclusions Measure.count field potential 0 2 (-2) 3 (1 / 2) 3 1 := by
  have compare (L₂ L₃ : ℝ) (hr : Regime Measure.count field L₂ L₃) :
      Conclusions Measure.count field potential 0 2 L₂ L₃ (1 / 2) 3 1 := by
    refine defect_cores data (by norm_num) hr (by norm_num) (by norm_num) (by norm_num) ?_
    exact ae_of_all _ fun b hg => by simpa only [sub_zero] using low_gap (field b) hg
  exact ⟨compare 1 0 (.inl ⟨by norm_num, rfl⟩),
    compare (-2) 3 (.inr ⟨by norm_num, weak_identity⟩)⟩

/-- The projection estimate is sharp at the exterior atom. The secondary
density there is negative. Both terms on the right of the paper's global
bound are positive (9 and 1), and the total energy is 102. -/
theorem two_point :
    (field true).gap^2 * (field true).gradP = (field true).gradQ ∧
    (field true).secondary (-2) 3 = -9 ∧
    ((2 : ℝ) / 2 * (1 / 2)^2 * 3^2 *
      (∫ b in exterior field (1 / 2) 3, (field b).gradP ∂Measure.count)) = 9 ∧
    (Measure.count : Measure Bool).real (region field (1 / 2) 3) = 1 ∧
    (∫ b, (field b).density 2 (-2) 3 potential 0 ∂Measure.count) = 102 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [projection_gradient, gradient]
    norm_num [CoreJet.gap, field]
  · norm_num [CoreJet.secondary, mixed, divergence]
  · rw [exterior_eq, integral_singleton, projection_gradient]
    norm_num [measureReal_def]
  · rw [region_eq]
    norm_num [measureReal_def]
  · rw [integral_count, Fintype.sum_bool]
    norm_num [CoreJet.density, CoreJet.primary, CoreJet.secondary, gradient, mixed, divergence, bulk]

end Example
end Core
end Nematic
