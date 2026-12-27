-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SpectralEnergy

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic
namespace Spectral

variable {D : Body} {f f' : Space → ℝ} {g g' : Space → Coord}

theorem W12.congr (h : W12 D f g) (hf : f =ᵐ[D.μ] f') (hg : g =ᵐ[D.μ] g') :
    W12 D f' g' where
  value := h.value.ae_eq hf
  gradient i := (h.gradient i).ae_eq (hg.mono fun _ hx => congrFun hx i)
  test φ hs hc hu i := by
    have he : (∫ x, g' x i * φ x ∂D.μ) = ∫ x, g x i * φ x ∂D.μ :=
      integral_congr_ae (hg.mono fun x hx => by simp only [hx])
    rw [he, h.test φ hs hc hu i]
    exact congrArg Neg.neg (integral_congr_ae (hf.mono fun x hx => by simp only [hx]))

theorem W12.unique (ho : IsOpen D.region) (h : W12 D f g) (h' : W12 D f' g')
    (he : f =ᵐ[D.μ] f') (k : Fin 3) : ∀ᵐ x ∂D.μ, g x k = g' x k := by
  let w := fun x => g x k - g' x k
  letI : IsLocallyFiniteMeasure D.μ := by unfold Body.μ; infer_instance
  have hw : LocallyIntegrable w D.μ :=
    ((h.gradient k).sub (h'.gradient k)).locallyIntegrable (by norm_num)
  have hz : ∀ᵐ x ∂D.μ, x ∈ D.region → w x = 0 := by
    refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hw.locallyIntegrableOn _) ?_
    intro u hs hc hu
    have hm : MemLp u 2 D.μ := hs.continuous.memLp_of_hasCompactSupport hc
    have hi : Integrable (fun x => g x k * u x) D.μ :=
      memLp_one_iff_integrable.mp ((h.gradient k).mul hm)
    have hi' : Integrable (fun x => g' x k * u x) D.μ :=
      memLp_one_iff_integrable.mp ((h'.gradient k).mul hm)
    simp only [w, smul_eq_mul, mul_comm (u _), sub_mul]
    rw [integral_sub hi hi', h.test u hs hc hu, h'.test u hs hc hu]
    exact sub_eq_zero.mpr (congrArg Neg.neg (integral_congr_ae
      (he.mono fun x hx => by simp only [hx])))
  filter_upwards [hz, ae_restrict_mem ho.measurableSet] with x hx hm
  exact sub_eq_zero.mp (hx hm)

/-- Starting with equivalence-class data, select the measurable
representative of Q in independent coordinates. Symmetry of the weak
derivative follows from uniqueness, so it costs only a null-set change
to impose symmetry everywhere before constructing the spectral jet. -/
theorem representatives {U : Set Entries} {F : Entries → Entries}
    (ho : IsOpen D.region) (hk : Kato U F) (A : Space → Mat) (H : Space → Fin 3 → Mat)
    (hs : ∀ᵐ x ∂D.μ, (A x).transpose = A x ∧ (A x).trace = 0)
    (hw : ∀ i j, W12 D (fun x => A x i j) (fun x k => H x k i j)) :
    ∃ J : Space → CoreJet, (fun x => (J x).Q) =ᵐ[D.μ] A ∧
      (fun x => (J x).dQ) =ᵐ[D.μ] H ∧ Field D J ∧
      ∀ x, 0 < (J x).gap → Lift F (J x) := by
  classical
  let z := fun x => Core.coordinates (A x)
  have hm : AEMeasurable z D.μ := by
    apply AEMeasurable.of_eval
    intro i
    fin_cases i <;> exact (hw _ _).value.aestronglyMeasurable.aemeasurable
  let B := fun x => Core.matrix (hm.mk z x)
  have hmB : Measurable (fun x => entries (B x)) :=
    continuous_matrix.measurable.comp hm.measurable_mk
  have hB : B =ᵐ[D.μ] A := by
    filter_upwards [hm.ae_eq_mk, hs] with x hx ha
    obtain ⟨K, he, _⟩ := hk.witness (A x) 0 ha.1 ha.2 (by simp)
    dsimp only [B]
    rw [← hx]
    dsimp only [z]
    rw [← he, Core.matrix_coordinates]
  have hsym : ∀ᵐ x ∂D.μ, ∀ k, (H x k).transpose = H x k := by
    have he : ∀ᵐ x ∂D.μ, ∀ k i j, H x k j i = H x k i j := by
      simp only [ae_all_iff]
      intro k i j
      exact W12.unique ho (hw j i) (hw i j)
        (hs.mono fun _ hx => congrArg (fun M : Mat => M i j) hx.1) k
    exact he.mono fun _ hx k => Matrix.ext (hx k)
  let R := fun x => if ∀ k, (H x k).transpose = H x k then H x else 0
  have hR : R =ᵐ[D.μ] H := hsym.mono fun x hx => ite_eq_left hx
  have hr (x : Space) (k : Fin 3) : (R x k).transpose = R x k := by
    unfold R
    split
    · next h => exact h k
    · simp
  have hw' (i j : Fin 3) : W12 D (fun x => B x i j) (fun x k => R x k i j) :=
    (hw i j).congr (hB.symm.mono fun x hx => by simp only [hx])
      (hR.symm.mono fun x hx => by simp only [hx])
  obtain ⟨J, hq, hd, h, hl⟩ := hk.field B R hmB
    (fun x => (Core.tensor_range _).1) (fun x => (Core.tensor_range _).2) hr hw'
  exact ⟨J, hB.mono fun x hx => (hq x).trans hx, hR.mono fun x hx => (hd x).trans hx, h, hl⟩

end Spectral
end Nematic
