-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.ExtensionGlue

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology ContDiff Matrix InnerProductSpace

namespace Nematic.Extension

open Cylinder Flux RelativeDegree

variable {R L w c s : ℝ} {d : Director} {f : Space → Coord}

theorem wall_param (hr : 0 < R) {x : Space} (hx : radius x = R) :
    ∃ a : RelativeDegree.Circle, wallPoint R (x 2) a = x := by
  have hn : ‖R⁻¹ • horizontal x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      show ‖horizontal x‖ = R from hx, inv_mul_cancel₀ hr.ne']
  refine ⟨⟨_,mem_sphere_zero_iff_norm.mpr hn⟩,?_⟩
  change embed (x 2, R • R⁻¹ • horizontal x) = x
  rw [smul_inv_smul₀ hr.ne']
  exact embed_split x

/-- A continuous scalar vanishing for surface-a.e. point of an open
patch vanishes everywhere on its intersection with the open lateral wall. -/
theorem wall_zero (hr : 0 < R) {g : Space → ℝ} (hg : Continuous g)
    {U : Set Space} (hu : IsOpen U) (hz : ∀ᵐ y ∂(body R L).σ, y ∈ U → g y = 0)
    {x : Space} (hx : x ∈ slab L) (hrx : radius x = R) (hU : x ∈ U) : g x = 0 := by
  obtain ⟨a,ha⟩ := wall_param hr hrx
  have hv : Continuous (fun z : ℝ => wallPoint R z a) :=
    (continuous_lateral R).comp (continuous_id.prodMk continuous_const)
  let V := Ioo 0 L ∩ (fun z => wallPoint R z a) ⁻¹' U
  have hopen : IsOpen V := isOpen_Ioo.inter (hu.preimage hv)
  have h : (fun z => g (wallPoint R z a)) =ᵐ[volume.restrict V] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem hopen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset (show V ⊆ Ioo 0 L from inter_subset_left)
        (ae_lateral hr hz)] with z hz' hz''
    have hp : Continuous (wallPoint R z) :=
      (continuous_lateral R).comp (continuous_const.prodMk continuous_id)
    have h' : (fun b => g (wallPoint R z b)) =ᵐ[arc.restrict (wallPoint R z ⁻¹' U)]
        (fun _ => 0) := by
      filter_upwards [ae_restrict_of_ae hz'', ae_restrict_mem (hu.preimage hp).measurableSet]
        with b hb hU'
      exact hb hU'
    exact Measure.eqOn_open_of_ae_eq h' (hu.preimage hp) (hg.comp hp).continuousOn
      continuousOn_const hz'.2
  have hm : x 2 ∈ V := ⟨hx,show wallPoint R (x 2) a ∈ U by rwa [ha]⟩
  simpa only [ha] using Measure.eqOn_open_of_ae_eq h hopen (hg.comp hv).continuousOn
    continuousOn_const hm

private theorem comp_h1 (hd : d.H1 (body R L)) (hc : ChainTrace (body R L))
    (i : Fin 3) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    (compose (d.component i) F (deriv F)).H1 (body R L) := by
  have hb {v : Coord} (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
      v i ∈ Icc (-1 : ℝ) 1 := by
    fin_cases i <;> simp <;> constructor <;>
      nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
  exact hc _ (hd.1 i) (ae_of_all _ fun x => hb (d.frame x).unit)
    (hd.2.mono fun _ h => hb h) _ _
    ⟨(hF.continuous_deriv (by simp)).continuousOn,
      fun x _ => (hF.differentiable (by simp) x).hasDerivAt⟩

/-- A smooth scalar function of a director coordinate which vanishes
with its derivative on a patch in the interior also vanishes for the
prescribed trace on that patch. Test the scalar chain in both horizontal
directions so the nonzero normal component can be chosen afterwards. -/
private theorem trace_local (hr : 0 < R) (hd : d.H1 (body R L)) (ht : WallTrace R L w c s d)
    (hc : ChainTrace (body R L)) (hf : ∀ i, ContDiff ℝ ∞ (fun x => f x i))
    (he : ∀ x, R ≤ radius x → f =ᶠ[𝓝 x] radial w c s)
    (i : Fin 3) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {U : Set Space} (hu : IsOpen U) (hus : U ⊆ slab L)
    (hz : ∀ y ∈ U, y ∈ (body R L).region → F (d.n y i) = 0 ∧ deriv F (d.n y i) = 0)
    {x : Space} (hx : x ∈ U) (hrx : radius x = R) : F (f x i) = 0 := by
  let : IsFiniteMeasure (body R L).σ := by
    let : IsFiniteMeasure (area R) := isFiniteMeasure_restrict.mpr
      measure_ball_lt_top.ne
    let : IsFiniteMeasure (dz L) := by unfold dz; infer_instance
    let : IsFiniteMeasure (((dz L).prod arc).map (lateral R)) :=
      Measure.isFiniteMeasure_map _ _
    let h (z : ℝ) : IsFiniteMeasure ((area R).map (fun y => embed (z,y))) :=
      Measure.isFiniteMeasure_map _ _
    let : IsFiniteMeasure (ENNReal.ofReal R • ((dz L).prod arc).map (lateral R)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    simp only [body]
    exact @isFiniteMeasureAdd _ _ _ _ (@isFiniteMeasureAdd _ _ _ _ (by
      change IsFiniteMeasure (ENNReal.ofReal R • ((dz L).prod arc).map (lateral R))
      infer_instance) (h 0)) (h L)
  have h (j : Fin 3) (hj : j ≠ 2) : F (f x i) * (x j / R) = 0 := by
    have hg : Continuous (fun y => F (f y i) * (y j / R)) :=
      (hF.continuous.comp (hf i).continuous).mul (by fun_prop)
    refine wall_zero hr hg hu ?_ (hus hx) hrx hx
    apply hu.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.locallyIntegrable.locallyIntegrableOn _)
    intro φ hφ hs hs'
    have h0 := (comp_h1 hd hc i hF).2.2.2 φ hφ hs j
    have hzero : (∫ y, F (d.n y i) * fderiv ℝ φ y (EuclideanSpace.single j 1) +
        deriv F (d.n y i) * d.G y i j * φ y ∂(body R L).μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (body_measurable R L)] with y hy
      by_cases hy' : y ∈ U
      · simp [(hz y hy' hy).1, (hz y hy' hy).2]
      · have hn := mt (@hs' y) hy'
        simp [fderiv_of_notMem_tsupport ℝ hn, image_eq_zero_of_notMem_tsupport hn]
    refine Eq.trans (integral_congr_ae ?_) (h0.symm.trans hzero)
    filter_upwards [trace_ae hr hd ht hf he i] with y hy
    change φ y * (F (f y i) * (y j / R)) = F (d.tr y i) * φ y * (body R L).ν y j
    by_cases hy' : y ∈ U
    · have hyl : y 2 ∈ Ioo 0 L := hus hy'
      have hn : (body R L).ν y j = y j / R := by
        simp only [body, ite_eq_right hyl.1.ne', ite_eq_right hyl.2.ne]
        fin_cases j <;> first | rfl | exact (hj rfl).elim
      rw [hy (hus hy'), hn]
      ring
    · simp [image_eq_zero_of_notMem_tsupport (mt (@hs' y) hy')]
  by_contra hn
  have ha := (mul_eq_zero.mp (h 0 (by decide))).resolve_left hn
  have hb := (mul_eq_zero.mp (h 1 (by decide))).resolve_left hn
  have h₀ := (div_eq_zero_iff.mp ha).resolve_right hr.ne'
  have h₁ := (div_eq_zero_iff.mp hb).resolve_right hr.ne'
  have hsq := radius_sq x
  rw [hrx, h₀, h₁] at hsq
  nlinarith

/-- For a continuous representative up to the side, the a.e. anchoring
condition already enforces pointwise matching. A bump separating two
different values would be zero on the inside and one at the trace. -/
theorem wall_match (hr : 0 < R) (hd : d.H1 (body R L)) (ht : WallTrace R L w c s d)
    (hc : ChainTrace (body R L)) (hn : ContinuousOn d.n (withWall R L))
    {x : Space} (hx : x ∈ slab L) (hrx : radius x = R) :
    d.n x = radial w c s x := by
  obtain ⟨f,hf,he⟩ := smooth_fill hr w c s
  rw [← (he x hrx.ge).eq_of_nhds]
  funext i
  by_contra hne
  let r := dist (d.n x i) (f x i)
  have hpos : 0 < r := dist_pos.mpr hne
  let F : ContDiffBump (f x i) := ⟨r/4,r/2,by positivity,by linarith⟩
  have h₀ : d.n x i ∉ tsupport F := by
    rw [F.tsupport_eq, Metric.mem_closedBall]
    change ¬ r ≤ r / 2
    linarith
  have hi : ContinuousWithinAt (fun y => d.n y i) (withWall R L) x :=
    (continuous_apply i).continuousAt.comp_continuousWithinAt (hn x ⟨hx,hrx.le⟩)
  obtain ⟨V,hV,hxV,hsub⟩ := mem_nhdsWithin.mp
    (hi.preimage_mem_nhdsWithin ((isClosed_tsupport _).isOpen_compl.mem_nhds h₀))
  have hz : ∀ y ∈ V ∩ slab L, y ∈ (body R L).region →
      F (d.n y i) = 0 ∧ deriv F (d.n y i) = 0 := by
    intro y hy hy'
    have h : d.n y i ∉ tsupport F := hsub ⟨hy.1,hy.2,((mem_body y).mp hy').2.le⟩
    exact ⟨image_eq_zero_of_notMem_tsupport h, deriv_of_notMem_tsupport h⟩
  have hzero := trace_local hr hd ht hc hf he i F.contDiff (hV.inter (slab_open L))
    inter_subset_right hz ⟨hxV,hx⟩ hrx
  exact one_ne_zero ((F.one_of_mem_closedBall (Metric.mem_closedBall_self F.rIn_pos.le)).symm.trans
    hzero)

theorem continuous_value (hr : 0 < R) (hd : d.H1 (body R L)) (ht : WallTrace R L w c s d)
    (hc : ChainTrace (body R L)) (hn : ContinuousOn d.n (withWall R L)) :
    ContinuousOn (value R w c s d) (slab L) := by
  let T := {x | radius x < R}
  have h₁ : closure T ⊆ {x | radius x ≤ R} :=
    closure_minimal (fun x hx => (show radius x < R from hx).le)
      (isClosed_le horizontal.continuous.norm continuous_const)
  have h₂ : closure Tᶜ ⊆ {x | R ≤ radius x} :=
    closure_minimal (fun x hx => le_of_not_gt (show ¬ radius x < R from hx))
      (isClosed_le continuous_const horizontal.continuous.norm)
  change ContinuousOn (T.piecewise d.n (radial w c s)) (slab L)
  apply ContinuousOn.piecewise
  · intro x hx
    have hfr := hx.2
    rw [frontier_eq_closure_inter_closure] at hfr
    exact wall_match hr hd ht hc hn hx.1 (le_antisymm (h₁ hfr.1) (h₂ hfr.2))
  · exact hn.mono fun _ hx => ⟨hx.1,h₁ hx.2⟩
  · intro x hx
    exact (continuousAt_pi.mpr fun i =>
      (radial_smooth w c s (hr.trans_le (h₂ hx.2)) i).continuousAt).continuousWithinAt

end Nematic.Extension
