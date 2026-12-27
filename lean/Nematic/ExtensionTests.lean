-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Cylinder
public import Nematic.GlobalFrame
public import Nematic.ExtensionRadial

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology ContDiff Matrix InnerProductSpace

namespace Nematic.Extension

open Cylinder Flux RelativeDegree

theorem top_director (d : Director) : top d.n d.G = current d := by
  funext x
  rw [top, Director.n, Director.G, Colloid.frame_current]
  rfl

def gradient (R w c s : ℝ) (d : Director) (x : Space) : Mat :=
  if radius x < R then d.G x else Colloid.derivativeMatrix (radial w c s) x

/-- (A2) for the radial continuation. We take the exterior representative
at the rim. Both the field and the gradient there can be changed freely. -/
def A2 (R L w c s : ℝ) (d : Director) : Prop :=
  DivFree L (value R w c s d) (gradient R w c s d)

variable {R L w c s : ℝ} {d : Director}

theorem radius_ne_ae (R : ℝ) : ∀ᵐ x ∂(volume : Measure Space), radius x ≠ R := by
  have hp : ∀ᵐ y ∂(volume : Measure Plane), ‖y‖ ≠ R := by
    simpa [ae_iff, Metric.sphere] using volume.addHaar_sphere (0 : Plane) R
  have h : ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure Plane), ‖p.2‖ ≠ R :=
    Measure.quasiMeasurePreserving_snd.ae hp
  rw [← embed_preserving.map_eq]
  apply (ae_map_iff embed_measurable.aemeasurable
    (measurableSet_eq_fun horizontal.continuous.norm.measurable measurable_const).compl).mpr
  filter_upwards [h] with ⟨z,y⟩ hy
  change ‖horizontal (embed (z,y))‖ ≠ R
  rw [horizontal_embed]
  exact hy

theorem divFree_congr {u v : Space → Coord} {G H : Space → Mat}
    (h : ∀ᵐ x ∂volume.restrict (slab L), u x = v x ∧ G x = H x) :
    DivFree L u G ↔ DivFree L v H := by
  unfold DivFree
  have he (φ : Space → ℝ) :
      (∫ x in slab L, fderiv ℝ φ x (top u G x)) =
      (∫ x in slab L, fderiv ℝ φ x (top v H x)) := by
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [top, top, hx.1, hx.2]
  simp_rw [he]

/-- The representative of either factor on the seam is immaterial.
In particular one can use the interior values for ρ ≤ R as in the paper. -/
theorem a2_iff_of_eq_off_wall {u : Space → Coord} {G : Space → Mat}
    (hi : ∀ x, radius x < R → u x = d.n x ∧ G x = d.G x)
    (ho : ∀ x, R < radius x →
      u x = radial w c s x ∧ G x = Colloid.derivativeMatrix (radial w c s) x) :
    A2 R L w c s d ↔ DivFree L u G := by
  apply divFree_congr
  filter_upwards [ae_restrict_of_ae (radius_ne_ae R)] with x hx
  rcases hx.lt_or_gt with h|h
  · simp only [value, gradient, ite_eq_left h, (hi x h).1, (hi x h).2, and_self]
  · simp only [value, gradient, ite_eq_right h.not_gt, (ho x h).1, (ho x h).2, and_self]

theorem slab_open (L : ℝ) : IsOpen (slab L) :=
  isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous

theorem mem_body (x : Space) :
    x ∈ (body R L).region ↔ x ∈ slab L ∧ radius x < R := by
  change (_ ∧ horizontal x ∈ Metric.ball (0 : Plane) R) ↔ _
  rw [mem_ball_zero_iff]
  rfl

theorem body_measurable (R L : ℝ) : MeasurableSet (body R L).region :=
  (measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).measurable).inter
    (measurableSet_ball.preimage horizontal.measurable)

theorem top_inside (w c s : ℝ) (d : Director) {x : Space} (hx : radius x < R) :
    top (value R w c s d) (gradient R w c s d) x = current d x := by
  rw [← top_director]
  simp only [top, value, gradient, ite_eq_left hx]

theorem top_outside (hr : 0 < R) (w c s : ℝ) (d : Director) {x : Space}
    (hx : R ≤ radius x) :
    top (value R w c s d) (gradient R w c s d) x = 0 := by
  simp only [top, value, gradient, ite_eq_right hx.not_gt]
  exact radial_current w c s (hr.trans_le hx)

private theorem pairing_eq (hr : 0 < R) (L w c s : ℝ) (d : Director) (φ : Space → ℝ) :
    (fun x => fderiv ℝ φ x (top (value R w c s d) (gradient R w c s d) x))
      =ᵐ[volume.restrict (slab L)]
    (body R L).region.indicator (fun x => fderiv ℝ φ x (current d x)) := by
  filter_upwards [ae_restrict_mem (slab_open L).measurableSet] with x hx
  by_cases hb : x ∈ (body R L).region
  · rw [indicator_of_mem hb, top_inside w c s d ((mem_body x).mp hb).2]
  · have he : R ≤ radius x := le_of_not_gt fun hlt => hb ((mem_body x).mpr ⟨hx,hlt⟩)
    rw [indicator_of_notMem hb, top_outside hr w c s d he, map_zero]

/-- Every slab test reduces to the interior integral. This identity is
independent of the support shape and of the charge equation. -/
theorem integral_eq_body (hr : 0 < R) (L w c s : ℝ) (d : Director) (φ : Space → ℝ) :
    (∫ x in slab L, fderiv ℝ φ x (top (value R w c s d) (gradient R w c s d) x)) =
    ∫ x, fderiv ℝ φ x (current d x) ∂(body R L).μ := by
  let U := (body R L).region
  have sub : U ⊆ slab L := fun x hx => ((mem_body x).mp hx).1
  rw [Body.μ, ← Measure.restrict_restrict_of_subset sub, ← integral_indicator (body_measurable R L)]
  exact integral_congr_ae (pairing_eq hr L w c s d φ)

/-- The laboratory current is integrable under the physical H¹ assumption.
The original choice of frame need not even be measurable. -/
theorem current_integrable {D : Body} (hd : d.H1 D) : Integrable (current d) D.μ := by
  have hn : AEMeasurable d.n D.μ :=
    aemeasurable_pi_iff.mpr fun i => (hd.1 i).1.aemeasurable
  have hG : AEMeasurable (fun x => fun i j => d.G x i j) D.μ :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
      ((hd.1 i).2.2.1 j).aemeasurable
  have hcont : Continuous (fun p : (Fin 3 → Fin 3 → ℝ) × Coord =>
      (WithLp.toLp 2 ((Matrix.of p.1).adjugate *ᵥ p.2) : Space)) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_fst.matrixOf.matrix_adjugate.matrix_mulVec continuous_snd)
  have heq : (fun x => WithLp.toLp 2 ((d.G x).adjugate *ᵥ d.n x)) = current d := by
    funext x
    rw [Pullback.adj_lab, Pullback.unit_dot, one_smul]
  have hm : AEStronglyMeasurable (current d) D.μ := by
    rw [← heq]
    exact (hcont.measurable.comp_aemeasurable (hG.prodMk hn)).aestronglyMeasurable
  apply (integrable_norm_iff hm).mp
  rw [← Global.reframe_current]
  simpa only [norm_current] using mass_integrable (Global.reframe_finite hd)

theorem test_integrable (hd : d.H1 (body R L)) {φ : Space → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => fderiv ℝ φ x (current d x)) (cyl R L) := by
  rw [← body_volume]
  have hi := current_integrable hd
  have hφ' := hφ.continuous_fderiv (by simp)
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hφ'
  have hm : Continuous (fun p : Space × Space => fderiv ℝ φ p.1 p.2) :=
    (hφ'.comp continuous_fst).clm_apply continuous_snd
  refine (hi.norm.const_mul C).mono' ?_ (ae_of_all _ fun x =>
    ((fderiv ℝ φ x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)))
  exact hm.comp_aestronglyMeasurable
    (continuous_id.aestronglyMeasurable.prodMk hi.aestronglyMeasurable)

/-- Every pairing in (A2) is genuinely integrable. -/
theorem slab_test_integrable (hr : 0 < R) (hd : d.H1 (body R L)) (w c s : ℝ)
    {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    IntegrableOn (fun x => fderiv ℝ φ x (top (value R w c s d) (gradient R w c s d) x))
      (slab L) := by
  have hi := test_integrable hd hφ hs
  rw [← body_volume] at hi
  have h : Integrable ((body R L).region.indicator (fun x => fderiv ℝ φ x (current d x))) :=
    (integrable_indicator_iff (body_measurable R L)).mpr hi
  exact (h.restrict (s := slab L)).congr (pairing_eq hr L w c s d φ).symm

def product (η : ℝ → ℝ) (χ : Plane → ℝ) (x : Space) := η (x 2) * χ (horizontal x)

theorem product_test {η : ℝ → ℝ} {χ : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηt : tsupport η ⊆ Ioo 0 L)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ContDiff ℝ ∞ (product η χ) ∧ HasCompactSupport (product η χ) ∧
    tsupport (product η χ) ⊆ slab L := by
  have he : Continuous embed :=
    coordinateIsometry.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ Plane)
  let K := embed '' (tsupport η ×ˢ tsupport χ)
  have hk : IsCompact K := (hηc.isCompact.prod hχc.isCompact).image he
  have hs : Function.support (product η χ) ⊆ K := by
    intro x hx
    have hn := mul_ne_zero_iff.mp (show η (x 2) * χ (horizontal x) ≠ 0 from hx)
    exact ⟨RelativeDegree.split x, ⟨subset_tsupport η hn.1, subset_tsupport χ hn.2⟩, embed_split x⟩
  refine ⟨(hη.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).mul
    (hχ.comp horizontal.contDiff), HasCompactSupport.of_support_subset_isCompact hk hs,
    (closure_minimal hs hk.isClosed).trans ?_⟩
  rintro _ ⟨⟨z,y⟩,hz,rfl⟩
  exact hηt hz.1

theorem product_deriv {η : ℝ → ℝ} {χ : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hχ : ContDiff ℝ ∞ χ) (d : Director) (z : ℝ) (y : Plane) :
    fderiv ℝ (product η χ) (embed (z,y)) (current d (embed (z,y))) =
    deriv η z * χ y * d.ax zAxis (embed (z,y)) +
      η z * fderiv ℝ χ y (planarCurrent d (embed (z,y))) := by
  let x := embed (z,y)
  let Z : Space →L[ℝ] ℝ := EuclideanSpace.proj 2
  have h₁ := ((hη.differentiable (by simp)) (Z x)).hasDerivAt.comp_hasFDerivAt
    x Z.hasFDerivAt
  have h₂ := ((hχ.differentiable (by simp)) (horizontal x)).hasFDerivAt.comp
    x horizontal.hasFDerivAt
  have he := (h₁.mul h₂).fderiv
  change fderiv ℝ (product η χ) x = _ at he
  rw [he, vertical_ax]
  change η z * fderiv ℝ χ (horizontal (embed (z,y))) (planarCurrent d x) +
    χ (horizontal (embed (z,y))) * (deriv η z * current d x 2) =
      deriv η z * χ y * current d x 2 + η z * fderiv ℝ χ y (planarCurrent d x)
  rw [horizontal_embed]
  ring

/-- (A2) implies the separated weak equation used by the slicing argument.
No end conditions, finite-jet hypothesis, or extra regularity of the trace
are needed for this implication. -/
theorem noCharge (hr : 0 < R) (hd : d.H1 (body R L)) (ha : A2 R L w c s d) :
    NoCharge R L d := by
  intro η hη hηc hηt χ hχ hχc
  obtain ⟨hp,hpc,hpt⟩ := product_test hη hηc hηt hχ hχc
  have h := ha _ hp hpc hpt
  rw [integral_eq_body hr, body_volume, slicing _ _ _ (test_integrable hd hp hpc)] at h
  simpa only [product_deriv hη hχ] using h

end Nematic.Extension
