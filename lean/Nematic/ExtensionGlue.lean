-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.ExtensionWeak

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology ContDiff Matrix InnerProductSpace

namespace Nematic.Extension

open Cylinder Flux RelativeDegree

variable {R L w c s : ℝ} {d : Director} {f : Space → Coord}

theorem ae_lateral {p : Space → Prop} (hr : 0 < R) (h : ∀ᵐ x ∂(body R L).σ, p x) :
    ∀ᵐ z ∂dz L, ∀ᵐ a ∂arc, p (wallPoint R z a) := by
  have h' := (ae_add_measure_iff.mp (ae_add_measure_iff.mp h).1).1
  have h'' := (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr hr).ne').mp h'
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map (continuous_lateral R).measurable.aemeasurable h'')

/-- Convert the iterated a.e. trace on the wall into a boundary-measure
identity. Measurability here comes from the H¹ trace, not a choice of values. -/
theorem trace_ae (hr : 0 < R) (hd : d.H1 (body R L)) (ht : WallTrace R L w c s d)
    (hf : ∀ i, ContDiff ℝ ∞ (fun x => f x i))
    (he : ∀ x, R ≤ radius x → f =ᶠ[𝓝 x] radial w c s) (i : Fin 3) :
    ∀ᵐ x ∂(body R L).σ, x ∈ slab L → d.tr x i = f x i := by
  let t := fun x => d.tr x i
  have hm : AEMeasurable t (body R L).σ := (hd.1 i).2.1.aemeasurable
  have h : ∀ᵐ x ∂(body R L).σ, x ∈ slab L → hm.mk t x = f x i := by
    apply boundary_ae
    · simp only [imp_iff_not_or, ofPred_or]
      exact (slab_open L).measurableSet.compl.union
        (measurableSet_eq_fun hm.measurable_mk (hf i).continuous.measurable)
    · intro y hy
      exact hy.1.false.elim
    · intro y hy
      exact hy.2.false.elim
    filter_upwards [ae_lateral hr hm.ae_eq_mk, radial_trace hr ht] with z hz hz'
    filter_upwards [hz,hz'] with a ha ha'
    intro _
    exact ha.symm.trans (congrFun (ha'.trans
      (he _ (radius_wall hr z a).ge).eq_of_nhds.symm) i)
  filter_upwards [hm.ae_eq_mk, h] with x hx hx' hs
  exact hx.trans (hx' hs)

/-- The constant chain in the existing cylinder calculus gives scalar
Gauss–Green with exactly the normals and surface measure of this body. -/
theorem constant_green (hd : d.H1 (body R L)) (hc : ChainTrace (body R L))
    {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (j : Fin 3) :
    (∫ x, fderiv ℝ ψ x (EuclideanSpace.single j 1) ∂(body R L).μ) =
      ∫ x, ψ x * (body R L).ν x j ∂(body R L).σ := by
  have h : Chain (fun _ => 1) (fun _ => 0) :=
    ⟨continuousOn_const, fun _ _ => hasDerivAt_const _ _⟩
  simpa [tiltScalar, compose] using (tiltScalar_h1 hd hc h).2.2.2 ψ hψ hs j

private theorem matched_ibp (hr : 0 < R) (hd : d.H1 (body R L)) (ht : WallTrace R L w c s d)
    (hc : ChainTrace (body R L)) (hf : ∀ i, ContDiff ℝ ∞ (fun x => f x i))
    (he : ∀ x, R ≤ radius x → f =ᶠ[𝓝 x] radial w c s) (i j : Fin 3)
    {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hs' : tsupport φ ⊆ slab L) :
    (∫ x, d.n x i * fderiv ℝ φ x (EuclideanSpace.single j 1) + d.G x i j * φ x ∂(body R L).μ) =
    (∫ x, f x i * fderiv ℝ φ x (EuclideanSpace.single j 1) +
      Colloid.derivativeMatrix f x i j * φ x ∂(body R L).μ) := by
  refine ((hd.1 i).2.2.2 φ hφ hs j).trans ?_
  have h := constant_green hd hc ((hf i).mul hφ) hs.mul_left j
  refine Eq.trans (integral_congr_ae ?_) (h.symm.trans (integral_congr_ae ?_))
  · filter_upwards [trace_ae hr hd ht hf he i] with x hx
    change d.tr x i * φ x * _ = f x i * φ x * _
    by_cases hm : x ∈ slab L
    · rw [hx hm]
    · simp [image_eq_zero_of_notMem_tsupport (mt (@hs' x) hm)]
  · filter_upwards with x
    have hp := (((hf i).differentiable (by simp) x).hasFDerivAt.mul
      (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => f y i * φ y) x = _ at hp
    rw [hp]
    change f x i * _ + φ x * Colloid.derivativeMatrix f x i j = _
    rw [mul_comm (φ x)]
    rfl

private theorem piece_l2 {g h v : Space → ℝ} (hg : MemLp g 2 (body R L).μ)
    {K : Set Space} (hh : MemLp h 2 (volume.restrict K)) (hs : K ⊆ slab L)
    (hk : IsCompact K) (hi : ∀ x, radius x < R → v x = g x)
    (ho : ∀ x, R ≤ radius x → v x = h x) : MemLp v 2 (volume.restrict K) := by
  let U := (body R L).region
  have hm : MeasurableSet U := body_measurable R L
  have hg' : MemLp (U.indicator g) 2 := (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr hg
  apply ((hg'.restrict K).add (hh.indicator hm.compl.nullMeasurableSet)).ae_eq
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  by_cases hu : x ∈ U
  · simp [hu, hi x ((mem_body x).mp hu).2]
  · have hle : R ≤ radius x := le_of_not_gt fun hlt => hu ((mem_body x).mpr ⟨hs hx,hlt⟩)
    simp [hu, ho x hle]

private theorem integral_patch {a b g : Space → ℝ} {U : Set Space} (hm : MeasurableSet U)
    (ha : IntegrableOn a U) (hb : Integrable b)
    (hi : ∀ x ∈ U, g x = a x) (ho : ∀ x ∉ U, g x = b x)
    (he : (∫ x in U, a x) = ∫ x in U, b x) : (∫ x, g x) = ∫ x, b x := by
  have eq : g = fun x => b x + U.indicator (fun y => a y - b y) x := by
    funext x
    by_cases hx : x ∈ U
    · rw [hi x hx, indicator_of_mem hx]
      ring
    · rw [ho x hx, indicator_of_notMem hx, add_zero]
  have hh : Integrable (U.indicator (fun y => a y - b y)) :=
    (integrable_indicator_iff hm).mpr (ha.sub hb.integrableOn)
  rw [eq, integral_add hb hh,
    integral_indicator hm, integral_sub ha hb.integrableOn, he, sub_self, add_zero]

/-- Sobolev gluing for this radial extension. The constant scalar chain
and the component IBP identities give the same lateral integral, so the
piecewise matrix really is the weak gradient across the whole wall. -/
theorem weak_gradient (hr : 0 < R) (hd : d.H1 (body R L)) (ht : WallTrace R L w c s d)
    (hc : ChainTrace (body R L)) :
    WeakGradient (slab L) (value R w c s d) (gradient R w c s d) := by
  obtain ⟨f,hf,he⟩ := smooth_fill hr w c s
  have h := smooth_weak (U := slab L) hf
  have hv (x : Space) (hx : R ≤ radius x) : value R w c s d x = f x := by
    simp only [value, ite_eq_right hx.not_gt, (he x hx).eq_of_nhds]
  have hg (x : Space) (hx : R ≤ radius x) :
      gradient R w c s d x = Colloid.derivativeMatrix f x := by
    simp only [gradient, ite_eq_right hx.not_gt, derivativeMatrix_congr (he x hx)]
  refine ⟨fun i K hs hk => ?_, fun i j K hs hk => ?_, fun i j φ hφ hs hs' => ?_⟩
  · exact piece_l2 (g := fun x => d.n x i) (hd.1 i).1 (h.val i K hs hk) hs hk
      (fun x hx => by simp [value,hx]) (fun x hx => congrFun (hv x hx) i)
  · exact piece_l2 (g := fun x => d.G x i j) ((hd.1 i).2.2.1 j) (h.grad i j K hs hk) hs hk
      (fun x hx => by simp [gradient,hx]) (fun x hx => by rw [hg x hx])
  have hδ : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) 2 :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ _)
  have hp : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hs
  refine Eq.trans (integral_patch (body_measurable R L) ?_ (h.integrable i j hφ hs hs')
    ?_ ?_ (matched_ibp hr hd ht hc hf he i j hφ hs hs')) (h.ibp i j φ hφ hs hs')
  · exact ((hd.1 i).1.integrable_mul (hδ.restrict _)).add
      (((hd.1 i).2.2.1 j).integrable_mul (hp.restrict _))
  · intro x hx
    simp [value, gradient, ((mem_body x).mp hx).2]
  · intro x hx
    by_cases ha : x ∈ slab L
    · have hle := le_of_not_gt fun hb => hx ((mem_body x).mpr ⟨ha,hb⟩)
      rw [hv x hle, hg x hle]
    · have hn := mt (@hs' x) ha
      simp [fderiv_of_notMem_tsupport ℝ hn, image_eq_zero_of_notMem_tsupport hn]

end Nematic.Extension
