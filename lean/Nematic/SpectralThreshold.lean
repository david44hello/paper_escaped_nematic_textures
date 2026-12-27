-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SpectralLipschitz
public import Nematic.SpectralParts

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff NNReal
namespace Nematic
namespace Spectral

variable {D : Body} {U : Set Entries} {F : Entries → Entries}
  {fB : Mat → ℝ} {G : Core.Tensor → ℝ} {feq S δ : ℝ}

theorem LipschitzChain.smooth (h : LipschitzChain D) : ChainRule D := by
  intro u du hw f hf hc
  obtain ⟨C, hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)
  have he (x : Space) (k : Fin 3) :
      lineDeriv ℝ f (u x) (du x k) = fderiv ℝ f (u x) (du x k) :=
    (hf.differentiable (by simp) _).lineDeriv_eq_fderiv
  simpa only [he] using h u du hw f C hl

theorem symmetric_direction (J : CoreJet) (k : Fin 3) :
    (J.dQ k).transpose = J.dQ k := by
  have he : (J.q k).transpose = J.q k := Matrix.ext fun i j => J.symm k j i
  simp only [CoreJet.dQ, CoreJet.lab, Matrix.transpose_mul, Matrix.transpose_transpose,
    he, Matrix.mul_assoc]

/-- Almost every weak derivative is tangent to the traceless subspace. -/
theorem Field.traceless {J : Space → CoreJet}
    (h : Field D J) (ho : IsOpen D.region) :
    ∀ᵐ x ∂D.μ, ∀ k, ((J x).dQ k).trace = 0 := by
  rw [ae_all_iff]
  intro k
  letI : IsLocallyFiniteMeasure D.μ := by unfold Body.μ; infer_instance
  have ht : LocallyIntegrable (fun x => ((J x).dQ k).trace) D.μ := by
    have hm : MemLp (fun x => ((J x).dQ k).trace) 2 D.μ := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
      exact ((h.gradient k 0 0).add (h.gradient k 1 1)).add (h.gradient k 2 2)
    exact hm.locallyIntegrable (by norm_num)
  have hz : ∀ᵐ x ∂D.μ, x ∈ D.region → ((J x).dQ k).trace = 0 := by
    refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (ht.locallyIntegrableOn _) ?_
    intro u hs hc hu
    have hm : MemLp u 2 D.μ := hs.continuous.memLp_of_hasCompactSupport hc
    have hd : MemLp (diff u k) 2 D.μ :=
      (smooth_diff hs k).continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)
    have hi (i : Fin 3) : Integrable (fun x => (J x).dQ k i i * u x) D.μ :=
      memLp_one_iff_integrable.mp ((h.gradient k i i).mul hm)
    have hi' (i : Fin 3) : Integrable (fun x => (J x).Q i i * diff u k x) D.μ :=
      memLp_one_iff_integrable.mp ((h.weak i i).value.mul hd)
    simp only [smul_eq_mul, mul_comm (u _), Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    have he (i : Fin 3) := (h.weak i i).test _ hs hc hu k
    simp only [he, Finset.sum_neg_distrib]
    rw [← integral_finsetSum _ (fun i _ => hi' i)]
    have hq (x : Space) : ∑ i, (J x).Q i i = 0 := (J x).spectral.2.1
    simp only [← Finset.sum_mul, hq, zero_mul, integral_zero, neg_zero]
  filter_upwards [hz, ae_restrict_mem ho.measurableSet] with x hx hm
  exact hx hm

/-- A trace-free symmetric perturbation of a separated tensor stays in
the half-gap set near zero. Use continuity on the five-entry chart. -/
theorem near_separated (hk : Kato U F) (law : Core.BulkLaw fB feq G S)
    (J : CoreJet) (k : Fin 3) (ht : (J.dQ k).trace = 0)
    (hδ : 0 < δ) (hg : δ ≤ J.gap) :
    ∀ᶠ t : ℝ in 𝓝 0, entries J.Q + t • entries (J.dQ k) ∈ separated (δ / 2) := by
  let A := fun t : ℝ => J.Q + t • J.dQ k
  have hs (t : ℝ) : (A t).transpose = A t := by
    simp only [A, Matrix.transpose_add, Matrix.transpose_smul, J.spectral.1,
      symmetric_direction]
  have ht' (t : ℝ) : (A t).trace = 0 := by
    simp [A, Matrix.trace_add, Matrix.trace_smul, ht, J.spectral.2.1]
  have hc : Continuous (fun t => G (Core.coordinates (A t))) := by
    apply law.continuousGap.comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Core.coordinates, A] <;> fun_prop
  have h₀ : δ / 2 < G (Core.coordinates (A 0)) := by
    simpa [A, law.gap] using (half_lt_self hδ).trans_le hg
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h₀)] with t hgap
  obtain ⟨K, he, _, _⟩ := hk.witness (A t) 0 (hs t) (ht' t) (by simp)
  refine ⟨K, ?_, ?_⟩
  · rw [he]
    rfl
  · rw [← law.gap K, he]
    exact le_of_lt hgap

theorem threshold_projection {J : Space → CoreJet} [IsFiniteMeasure D.μ]
    (ho : IsOpen D.region) (hk : Kato U F) (chain : LipschitzChain D)
    (law : Core.BulkLaw fB feq G S) (h : Field D J)
    (hl : ∀ᵐ x ∂D.μ, 0 < (J x).gap → Lift F (J x)) : ThresholdProjection D J := by
  intro δ hδ i j
  obtain ⟨g, hg, he⟩ := hk.extension (δ / 2) (half_pos hδ) i j
  refine ⟨_, _, chain (fun x => entries (J x).Q) (fun x k => entries ((J x).dQ k))
    h.weak g _ hg, ?_⟩
  filter_upwards [h.traceless ho, hl] with x ht hx
  intro hgap
  have hpos := hδ.trans_le hgap
  have hv := he (show entries (J x).Q ∈ separated (δ / 2) from
    ⟨J x, rfl, (half_lt_self hδ).le.trans hgap⟩)
  refine ⟨hv.symm.trans (congrFun (congrFun (hx hpos).projection i) j), fun k => ?_⟩
  have hu : entries (J x).Q ∈ U :=
    (hk.simple _ _ (J x).ortho (J x).order₂₃ (sub_pos.mp hpos)).1
  have hf := ((hk.smooth i j).contDiffAt (hk.domain.mem_nhds hu)).differentiableAt
    (by simp)
  rw [(hx hpos).derivative hk hpos, ← hf.lineDeriv_eq_fderiv]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [near_separated hk law (J x) k (ht k) hδ hgap] with t hs
  exact (he hs).symm

end Spectral
end Nematic
