-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Frank

@[expose] public section

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Real Topology
namespace Nematic
namespace Colloid

/-! Radial coarea in three dimensions, from the polar decomposition of
Lebesgue measure and Fubini. We keep r² in the radial measure. -/

abbrev Radius := Ioi (0 : ℝ)

theorem direction_norm (u : Direction) : ‖(u : Space)‖ = 1 := by
  simp

theorem ray_dist (c : Space) {r : ℝ} (hr : 0 < r) (u : Direction) :
    dist (ray c r u) c = r := by
  simp [ray, dist_eq_norm, norm_smul, abs_of_pos hr]

theorem polar (c : Space) {F : Space → ℝ} (hF : Integrable F) :
    Integrable (fun p : Direction × Radius => F (ray c p.2 p.1))
      (area.prod (Measure.volumeIoiPow 2)) ∧
    (∫ x, F x) = ∫ r : Radius, (∫ u : Direction, F (ray c r u) ∂area)
      ∂Measure.volumeIoiPow 2 := by
  let f : Direction × Radius → ℝ := fun p => F (ray c p.2 p.1)
  let e := homeomorphUnitSphereProd Space
  have he : MeasurePreserving e (volume.comap Subtype.val) (area.prod (Measure.volumeIoiPow 2)) := by
    simpa [Space, e, area] using (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have eq : f ∘ e = (fun x : Space => F (c + x)) ∘ Subtype.val := by
    funext x
    have h : (e x).2.val • (e x).1.val = x.val :=
      congrArg Subtype.val (e.symm_apply_apply x)
    exact congrArg (fun z => F (c + z)) h
  have hf : Integrable f (area.prod (Measure.volumeIoiPow 2)) := by
    rw [← he.integrable_comp_emb e.measurableEmbedding, eq,
      ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact ((measurePreserving_add_left volume c).integrable_comp_of_integrable hF).integrableOn
  refine ⟨hf, ?_⟩
  calc
    (∫ x, F x) = ∫ x : ({0}ᶜ : Set Space), F (c + x.val) ∂volume.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x => F (c + x)),
        restrict_compl_singleton, integral_add_left_eq_self]
    _ = ∫ p, f p ∂area.prod (Measure.volumeIoiPow 2) := by
      rw [← he.integral_comp e.measurableEmbedding f]
      exact integral_congr_ae (Eventually.of_forall (fun x => (congrFun eq x).symm))
    _ = _ := integral_prod_symm f hf

/-- Integrating C / r² in the radial measure costs exactly C times
the width of the open interval. -/
theorem radial_weight (C : ℝ) {R D : ℝ} (hR : 0 < R) (hD : R < D) :
    (∫ r : Radius, (Ioo R D).indicator (fun t => C / t^2) r.val
      ∂Measure.volumeIoiPow 2) = C * (D - R) := by
  let f := (Ioo R D).indicator (fun t => C / t^2)
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun a => Real.toNNReal (a^2) • f a)]
  · have h : EqOn (fun a => Real.toNNReal (a^2) • f a)
        ((Ioo R D).indicator (fun _ => C)) (Ioi 0) := by
      intro a ha
      have ha' : 0 < a := ha
      dsimp only
      rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]
      by_cases hmem : a ∈ Ioo R D
      · simp only [f, indicator_of_mem hmem]
        field_simp
      · simp [f, indicator_of_notMem hmem]
    rw [setIntegral_congr_fun measurableSet_Ioi h, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (show Ioo R D ⊆ Ioi 0 from fun _ hx => hR.trans hx.1),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hD.le, mul_comm]
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal

/-- A lower bound on angular integrals gives a volume lower bound. The
slices need only be integrable at almost every radius. -/
theorem polar_lower {F : Space → ℝ} (hF : Integrable F) (hn : ∀ x, 0 ≤ F x)
    {c : Space} {R D C : ℝ} (hR : 0 < R) (hD : R < D) (hC : 0 ≤ C)
    (h : ∀ r ∈ Ioo R D, Integrable (fun u => F (ray c r u)) area →
      C ≤ r^2 * ∫ u, F (ray c r u) ∂area) :
    C * (D - R) ≤ ∫ x, F x := by
  obtain ⟨hf, he⟩ := polar c hF
  rw [he, ← radial_weight C hR hD]
  refine integral_mono_of_nonneg ?_ hf.integral_prod_right ?_
  · filter_upwards with r
    change 0 ≤ (Ioo R D).indicator (fun t => C / t^2) r.val
    exact indicator_nonneg (f := fun t : ℝ => C / t^2) (fun _ _ => by positivity) r.val
  · filter_upwards [hf.prod_left_ae] with r hr
    change (Ioo R D).indicator (fun t => C / t^2) r.val ≤ ∫ u, F (ray c r u) ∂area
    by_cases hmem : r.val ∈ Ioo R D
    · rw [indicator_of_mem hmem, div_le_iff₀ (pow_pos (show 0 < r.val from r.property) 2),
        mul_comm]
      exact h _ hmem hr
    · rw [indicator_of_notMem hmem]
      exact integral_nonneg (fun _ => hn _)

end Colloid
end Nematic
