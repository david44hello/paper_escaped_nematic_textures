-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Spectral
public import Nematic.KatoProof
public import Nematic.InfiniteProjection

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology NNReal ENNReal
namespace Nematic
namespace Infinite
open Spectral

/-! ## Theorem 2(c) on open domains of arbitrary volume

On an infinite-volume domain the separated set has finite measure at
every positive threshold. The core therefore has infinite measure.
A positive bulk floor there forces infinite energy even after adding
the integrable elastic terms. No boundary identity is needed in this case.
-/

variable {D : Body} {J : Space → CoreJet} {U : Set Entries} {F : Entries → Entries}
  {fB : Mat → ℝ} {feq S η L₁ L₂ L₃ : ℝ}

/-- Chebyshev's inequality for the square of the entrywise sup norm.
This includes points at which equality holds in the gap threshold. -/
theorem exterior_finite (h : Spectral.Field D J) (ht : 0 < η * S) :
    D.μ (Core.exterior J η S) < ∞ := by
  have hQ : MemLp (fun x => entries (J x).Q) 2 D.μ :=
    .of_eval fun i => .of_eval fun j => (h.weak i j).value
  have hp : 0 < η * S / 9 := by positivity
  refine (measure_mono ?_).trans_lt (hQ.norm.integrable_sq.measure_ge_lt_top (pow_pos hp 2))
  intro x hx
  apply pow_le_pow_left₀ hp.le
  rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 9)]
  exact le_trans hx (gap_le_norm _)

/-- The core has infinite volume as soon as the whole body does. -/
theorem core_volume (hvol : D.μ univ = ∞) (b : Potential fB feq S)
    (h : Spectral.Field D J) (ht : 0 < η * S) : D.μ (Core.region J η S) = ∞ := by
  have hm : MeasurableSet (Core.exterior J η S) :=
    measurableSet_le measurable_const (h.gap b.bulkLaw)
  have hf := (exterior_finite h ht).ne
  rw [Core.region, measure_compl hm hf, hvol, ENNReal.top_sub hf]

/-- A positive lower bound on a set of infinite volume forces an
infinite positive part. No conversion of that volume to ℝ is involved. -/
theorem bulk_infinite (h : Spectral.Field D J) (b : Potential fB feq S)
    (hη : η ∈ Ioo (0 : ℝ) 1)
    (hc : D.μ (Core.region J η S) = ∞) :
    (∫⁻ x, ENNReal.ofReal (fB (J x).Q - feq) ∂D.μ) = ∞ := by
  let β := Core.bulkFloor fB feq orderedGap η S
  have hp : 0 < β := Core.floor_positive b.bulkLaw hη
  apply top_unique
  calc
    ∞ = ∫⁻ _ in Core.region J η S, ENNReal.ofReal β ∂D.μ := by
      rw [setLIntegral_const, hc, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
    _ ≤ ∫⁻ x in Core.region J η S, ENNReal.ofReal (fB (J x).Q - feq) ∂D.μ := by
      apply setLIntegral_mono (h.bulk b).ennreal_ofReal
      intro x hx
      change ¬η * S ≤ (J x).gap at hx
      exact ENNReal.ofReal_le_ofReal (Core.floor_le b.bulkLaw (J x) (not_le.mp hx).le)
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Adding an integrable signed term to a nonnegative excess with
infinite integral leaves the negative part finite and the energy infinite. -/
theorem infinite_perturbation {μ : Measure Space} {u v w : Space → ℝ}
    (hu : Integrable u μ) (hv : ∀ x, 0 ≤ v x)
    (ht : (∫⁻ x, ENNReal.ofReal (v x) ∂μ) = ∞) (hw : ∀ x, w x = u x + v x) :
    (∫⁻ x, ENNReal.ofReal (-w x) ∂μ) < ∞ ∧ extendedIntegral μ w = ⊤ := by
  have hn := (integral_lower (v := w) hu fun x => by
    rw [hw]; exact le_add_of_nonneg_right (hv x)).1
  have hp : (∫⁻ x, ENNReal.ofReal (w x) ∂μ) = ∞ := by
    by_contra hfin
    have hlt : (∫⁻ x, ENNReal.ofReal (w x) + ENNReal.ofReal (-u x) ∂μ) < ∞ := by
      have hm : AEMeasurable (fun x => -u x) μ := hu.neg.aestronglyMeasurable.aemeasurable
      rw [lintegral_add_right' _ hm.ennreal_ofReal]
      exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin, positive_finite hu.neg⟩
    refine (lt_irrefl (∞ : ℝ≥0∞)) ?_
    refine lt_of_eq_of_lt ht.symm ((lintegral_mono ?_).trans_lt hlt)
    intro x
    calc
      _ = ENNReal.ofReal (w x + -u x) := by rw [hw]; ring_nf
      _ ≤ _ := ENNReal.ofReal_add_le
  refine ⟨hn, ?_⟩
  rw [extendedIntegral, hp, EReal.coe_ennreal_top,
    EReal.top_sub (fun he => hn.ne (EReal.coe_ennreal_eq_top_iff.mp he))]

/-- Includes the whole space and the exterior of any bounded inclusion.
The complement may even be an unbounded set of finite volume. -/
theorem volume_infinite (ho : IsOpen D.region) (hc : volume D.regionᶜ < ∞) :
    D.μ univ = ∞ := by
  rw [Body.μ, Measure.restrict_apply_univ, ← compl_compl D.region,
    measure_compl ho.measurableSet.compl hc.ne]
  simp [ENNReal.top_sub hc.ne]

theorem exterior_volume (ho : IsOpen D.region) (hc : Bornology.IsBounded D.regionᶜ) :
    D.μ univ = ∞ :=
  volume_infinite ho hc.measure_lt_top

theorem whole_volume (h : D.region = univ) : D.μ univ = ∞ := by
  simp [Body.μ, h]

/-- Strip off the potential to use the gradient estimates independently
of bulk integrability. -/
theorem gradient_data (hk : Kato U F) (b : Potential fB feq S) (h : Spectral.Field D J)
    (hl : ∀ᵐ x ∂D.μ, 0 < (J x).gap → Lift F (J x)) :
    Core.Data D.μ J (fun _ => 0) 0 where
  gradient := h.gradient
  gap := h.gap b.bulkLaw
  projection := h.projection hk hl (h.gap b.bulkLaw)
  differential := hl.mono fun _ hx hg => differential (hx hg).realized
  bulk := by simp
  minimum := by simp

/-- All real elastic coefficients are allowed here. No sign condition,
boundary hypothesis, or null-Lagrangian identity is needed for divergence. -/
theorem comparison (ho : IsOpen D.region) (hvol : D.μ univ = ∞)
    (hk : Kato U F) (chain : ZeroLipschitzChain D) (b : Potential fB feq S)
    (h : Spectral.Field D J) (hl : ∀ᵐ x ∂D.μ, 0 < (J x).gap → Lift F (J x))
    (hη : η ∈ Ioo (0 : ℝ) 1) :
    Estimates D J fB feq L₁ L₂ L₃ S η (Core.bulkFloor fB feq orderedGap η S) := by
  have hp := Core.floor_positive b.bulkLaw hη
  have hd := gradient_data hk b h hl
  have ht := mul_pos hη.1 b.positive
  have hc := core_volume hvol b h ht
  have hb := bulk_infinite h b hη hc
  have hi : Integrable (fun x => L₁ / 2 * (J x).gradQ + (J x).secondary L₂ L₃) D.μ :=
    (hd.integrable_gradQ.const_mul _).add (hd.integrable_secondary L₂ L₃)
  have he := infinite_perturbation (w := fun x => (J x).density L₁ L₂ L₃ fB feq) hi
    (fun x => by simpa only [Core.matrix_coordinates] using
      b.nonnegative (Core.coordinates (J x).Q)) hb (fun _ => add_right_comm _ _ _)
  have hproj := threshold_projection ho hk chain b h hl
  refine ⟨hp, hproj, local_eigenvectors chain hproj hd.differential,
    hd.differential.mono (fun x hx hg => (J x).pointwise (hx hg)), hd.integrable_gradP ht,
    exterior_finite h ht, hc, hb, hi, ?_, he.1, he.2, ?_, ?_⟩
  · exact ((hd.integrable_gradQ.const_mul (L₁ / 2)).aestronglyMeasurable.add
      (h.bulk b).aestronglyMeasurable).add (hd.integrable_secondary L₂ L₃).aestronglyMeasurable
  · rw [hc, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne', EReal.coe_ennreal_top,
      EReal.coe_add_top]
  · rw [he.2]
    exact le_top

/-- Theorem 2(c) from an arbitrary W¹,² tensor on an open domain of
infinite volume. Use `exterior_volume` or `whole_volume` for the usual
geometries. A single representative works at all thresholds. -/
theorem defect_cores (ho : IsOpen D.region) (hvol : D.μ univ = ∞)
    (chain : ZeroLipschitzChain D) (b : Potential fB feq S)
    (A : Space → Mat) (H : Space → Fin 3 → Mat)
    (hs : ∀ᵐ x ∂D.μ, (A x).transpose = A x ∧ (A x).trace = 0)
    (hw : ∀ i j, W12 D (fun x => A x i j) (fun x k => H x k i j)) :
    ∃ J : Space → CoreJet, (fun x => (J x).Q) =ᵐ[D.μ] A ∧
      (fun x => (J x).dQ) =ᵐ[D.μ] H ∧ Spectral.Field D J ∧
      (∀ x, 0 < (J x).gap → (J x).Differential) ∧
      ∀ L₁ L₂ L₃ η : ℝ, η ∈ Ioo (0 : ℝ) 1 →
        Estimates D J fB feq L₁ L₂ L₃ S η (Core.bulkFloor fB feq orderedGap η S) := by
  obtain ⟨U,F,hk⟩ := exists_kato
  obtain ⟨J, hq, hd, h, hl⟩ := representatives ho hk A H hs hw
  exact ⟨J, hq, hd, h, fun x hg => differential (hl x hg).realized,
    fun _ _ _ _ hη => comparison ho hvol hk chain b h (ae_of_all D.μ hl) hη⟩

/-- On a finite-volume open set, even an unbounded one, the usual
Lipschitz chain rule and the capped bulk comparison apply directly. -/
theorem finite_defect_cores [IsFiniteMeasure D.μ] (ho : IsOpen D.region)
    (hk : Kato U F) (chain : LipschitzChain D) (b : Potential fB feq S)
    (A : Space → Mat) (H : Space → Fin 3 → Mat)
    (hs : ∀ᵐ x ∂D.μ, (A x).transpose = A x ∧ (A x).trace = 0)
    (hw : ∀ i j, W12 D (fun x => A x i j) (fun x k => H x k i j)) :
    ∃ J : Space → CoreJet, (fun x => (J x).Q) =ᵐ[D.μ] A ∧
      (fun x => (J x).dQ) =ᵐ[D.μ] H ∧ Spectral.Field D J ∧
      (∀ x, 0 < (J x).gap → Lift F (J x)) ∧
      (∀ x, 0 < (J x).gap → (J x).Differential) ∧
      ∀ L₁ L₂ L₃ η : ℝ, 0 < L₁ → Conditions D J L₂ L₃ → η ∈ Ioo (0 : ℝ) 1 →
        Spectral.Estimates D J fB feq L₁ L₂ L₃ S η (Core.bulkFloor fB feq orderedGap η S) := by
  obtain ⟨J, hq, hd, h, hl⟩ := representatives ho hk A H hs hw
  exact ⟨J, hq, hd, h, hl, fun x hg => differential (hl x hg).realized,
    fun _ _ _ _ h₁ hc hη => extended_comparison ho hk chain b h (ae_of_all D.μ hl) h₁ hc hη⟩

end Infinite
end Nematic

