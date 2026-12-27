-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SpectralSobolev

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic
namespace Spectral

/-! Construct the spectral data from laboratory tensors. The sorted
eigenvalues in Mathlib are indexed by Fin (Fintype.card (Fin 3)), so
reindex the columns of the unitary by the same equivalence. -/

theorem resolution (A : Mat) (hs : A.transpose = A) :
    ∃ (O : Mat) (d : Coord), O.transpose * O = 1 ∧ Antitone d ∧
      O * Matrix.diagonal d * O.transpose = A := by
  have h : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hs]
  let V : Mat := h.eigenvectorUnitary
  have ho : V.transpose * V = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hv : V * Matrix.diagonal h.eigenvalues * V.transpose = A := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
      using h.spectral_theorem.symm
  let c := Fin.castOrderIso (Fintype.card_fin 3).symm
  let re : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
  let p : Fin 3 ≃ Fin 3 := c.toEquiv.trans re
  let O : Mat := Matrix.of fun i j => V i (p j)
  refine ⟨O, h.eigenvalues ∘ p, ?_, ?_, ?_⟩
  · ext i j
    have he := congrArg (fun M : Mat => M (p i) (p j)) ho
    simpa [O, Matrix.mul_apply, Matrix.one_apply] using he
  · intro i j hij
    have he (k : Fin 3) : h.eigenvalues (p k) = h.eigenvalues₀ (c k) := by
      change h.eigenvalues₀ (re.symm (re (c k))) = _
      rw [re.symm_apply_apply]
    exact (he j).trans_le ((h.eigenvalues₀_antitone (c.monotone hij)).trans_eq (he i).symm)
  · refine Eq.trans ?_ hv
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, O, Matrix.of_apply, Function.comp_apply]
    exact p.sum_comp (fun a => V i a * h.eigenvalues a * V j a)

variable {U : Set Entries} {F : Entries → Entries}

theorem Kato.witness (hk : Kato U F) (A : Mat) (H : Fin 3 → Mat)
    (hs : A.transpose = A) (ht : A.trace = 0) (hh : ∀ k, (H k).transpose = H k) :
    ∃ J : CoreJet, J.Q = A ∧ J.dQ = H ∧ (0 < J.gap → Lift F J) := by
  obtain ⟨O, d, ho, hd, he⟩ := resolution A hs
  have htr : ∑ a, d a = 0 := by
    rw [← he, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ho, one_mul] at ht
    simpa only [Matrix.trace, Matrix.diag_diagonal] using ht
  let q := fun k => O.transpose * H k * O
  have hq (k i j : Fin 3) : q k i j = q k j i := by
    have hsym : (q k).transpose = q k := by
      simp only [q, Matrix.transpose_mul, Matrix.transpose_transpose, hh, Matrix.mul_assoc]
    exact congrArg (fun M : Mat => M j i) hsym
  let J : CoreJet := ⟨O, ho, d, hd (by decide), hd (by decide), htr, q, hq, 0, 0⟩
  obtain ⟨p, v, hl⟩ := hk.complete J
  refine ⟨{ J with p := p, v := v }, he, ?_, hl⟩
  funext k
  change O * (O.transpose * H k * O) * O.transpose = H k
  have hi : O * O.transpose = 1 := mul_eq_one_comm.mp ho
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, one_mul, Matrix.mul_assoc, hi, mul_one]

/-- Construct a spectral jet at every point with the given laboratory
derivatives. All output observables can be handled without measurability
of the individual eigenvector choices. -/
theorem Kato.field (hk : Kato U F) {D : Body} (A : Space → Mat) (H : Space → Fin 3 → Mat)
    (hm : Measurable (fun x => entries (A x)))
    (hs : ∀ x, (A x).transpose = A x) (ht : ∀ x, (A x).trace = 0)
    (hh : ∀ x k, (H x k).transpose = H x k)
    (hw : ∀ i j, W12 D (fun x => A x i j) (fun x k => H x k i j)) :
    ∃ J : Space → CoreJet, (∀ x, (J x).Q = A x) ∧ (∀ x, (J x).dQ = H x) ∧
      Field D J ∧ ∀ x, 0 < (J x).gap → Lift F (J x) := by
  choose J hq hd hl using fun x => hk.witness (A x) (H x) (hs x) (ht x) (hh x)
  exact ⟨J, hq, hd, ⟨by simpa only [hq] using hm,
    fun i j => by simpa only [hq, hd] using hw i j⟩, hl⟩

end Spectral
end Nematic
