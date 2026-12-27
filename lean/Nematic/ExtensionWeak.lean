-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.ExtensionTests

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology ContDiff Matrix InnerProductSpace

namespace Nematic.Extension

open Cylinder Flux RelativeDegree

variable {R L w c s : ℝ} {d : Director} {U : Set Space} {u : Space → Coord} {G H : Space → Mat}

theorem WeakGradient.integrable (h : WeakGradient U u G)
    (i j : Fin 3) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ U) :
    Integrable (fun x => u x i * fderiv ℝ φ x (EuclideanSpace.single j 1) + G x i j * φ x) := by
  let e : Space := EuclideanSpace.single j 1
  have hδ : MemLp (fun x => fderiv ℝ φ x e) 2 :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ e)
  have hp : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hc
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
  · exact ((h.val i _ ht hc.isCompact).integrable_mul (hδ.restrict _)).add
      ((h.grad i j _ ht hc.isCompact).integrable_mul (hp.restrict _))
  intro x hx
  by_contra hn
  apply hx
  simp [fderiv_of_notMem_tsupport ℝ hn, image_eq_zero_of_notMem_tsupport hn]

theorem WeakGradient.unique (hU : IsOpen U) (h : WeakGradient U u G) (k : WeakGradient U u H) :
    ∀ᵐ x, x ∈ U → G x = H x := by
  have he (i j : Fin 3) : ∀ᵐ x, x ∈ U → G x i j - H x i j = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · apply (locallyIntegrableOn_iff hU.isLocallyClosed).mpr
      intro K hk hc
      let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
      exact ((h.grad i j _ hk hc).sub (k.grad i j _ hk hc)).integrable (by norm_num)
    intro φ hφ hc ht
    have hh := congrArg₂ (· - ·) (h.ibp i j φ hφ hc ht) (k.ibp i j φ hφ hc ht)
    rw [← integral_sub (h.integrable i j hφ hc ht) (k.integrable i j hφ hc ht), sub_self] at hh
    refine Eq.trans (integral_congr_ae ?_) hh
    filter_upwards with x
    simp only [smul_eq_mul]
    ring
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (he i))] with x hx hu
  exact Matrix.ext fun i j => sub_eq_zero.mp (hx i j hu)

theorem WeakGradient.restrict {V : Set Space} (h : WeakGradient U u G) (hV : V ⊆ U)
    {v : Space → Coord} (hu : EqOn u v V) : WeakGradient V v G := by
  refine ⟨fun i K hK hc => ?_, fun i j K hK => h.grad i j K (hK.trans hV),
    fun i j φ hφ hc ht => ?_⟩
  · refine (h.val i K (hK.trans hV) hc).ae_eq ?_
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    rw [hu (hK hx)]
  refine Eq.trans (integral_congr_ae ?_) (h.ibp i j φ hφ hc (ht.trans hV))
  filter_upwards with x
  by_cases hx : x ∈ V
  · rw [hu hx]
  · simp [fderiv_of_notMem_tsupport ℝ (mt (@ht x) hx)]

theorem radial_smooth (w c s : ℝ) {x : Space} (hx : 0 < radius x) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => radial w c s y i) x := by
  have hr : ContDiffAt ℝ ∞ radius x :=
    horizontal.contDiff.contDiffAt.norm ℝ (norm_pos_iff.mp hx)
  have hi := hx.ne'
  fin_cases i <;> simp [radial] <;> fun_prop

/-- Smoothly fill in the axis without changing the prescribed continuation
on an open neighbourhood of the closed exterior. -/
theorem smooth_fill (hr : 0 < R) (w c s : ℝ) :
    ∃ f : Space → Coord, (∀ i, ContDiff ℝ ∞ (fun x => f x i)) ∧
      ∀ x, R ≤ radius x → f =ᶠ[𝓝 x] radial w c s := by
  let b : ContDiffBump (0 : Plane) := ⟨R/4, R/2, by positivity, by linarith⟩
  let f := fun (x : Space) (i : Fin 3) => (1 - b (horizontal x)) * radial w c s x i
  refine ⟨f, fun i => contDiff_iff_contDiffAt.mpr (fun x => ?_), fun x hx => ?_⟩
  · by_cases hx : 0 < radius x
    · exact (contDiffAt_const.sub (b.contDiff.comp horizontal.contDiff).contDiffAt).mul
        (radial_smooth w c s hx i)
    have hm : horizontal x ∈ Metric.ball (0 : Plane) b.rIn :=
      mem_ball_zero_iff.mpr (lt_of_le_of_lt (not_lt.mp hx) b.rIn_pos)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(b.eventuallyEq_one_of_mem_ball hm).comp_tendsto
      (horizontal.continuous.continuousAt (x := x))] with y hy
    change b (horizontal y) = 1 at hy
    simp [f, hy]
  · have hn : b.rOut < radius x := lt_of_lt_of_le (by change R/2 < R; linarith) hx
    filter_upwards [horizontal.continuous.norm.continuousAt.eventually
      (lt_mem_nhds hn)] with y hy
    have he : b (horizontal y) = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hy)
    funext i
    simp [f, he]

private theorem continuous_l2 {f : Space → ℝ} (h : Continuous f) {K : Set Space}
    (hc : IsCompact K) : MemLp f 2 (volume.restrict K) :=
  (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
    ((h.pow 2).continuousOn.integrableOn_compact hc)

theorem smooth_weak {f : Space → Coord} (hf : ∀ i, ContDiff ℝ ∞ (fun x => f x i)) :
    WeakGradient U f (Colloid.derivativeMatrix f) := by
  have hp (i j : Fin 3) : Continuous (fun x => Colloid.derivativeMatrix f x i j) :=
    ((hf i).continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨fun i _ _ hc => continuous_l2 (hf i).continuous hc,
    fun i j _ _ hc => continuous_l2 (hp i j) hc, fun i j φ hφ hc _ => ?_⟩
  let e : Space := EuclideanSpace.single j 1
  have hi : Integrable (fun x => f x i * fderiv ℝ φ x e) :=
    ((hf i).continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ e).mul_left
  have hg : Integrable (fun x => Colloid.derivativeMatrix f x i j * φ x) :=
    ((hp i j).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h0 : Integrable (fun x => f x i * φ x) :=
    ((hf i).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  rw [integral_add hi hg, add_eq_zero_iff_eq_neg]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun x => f x i) (g := φ) (v := e) hg hi h0
    (fun x _ => (hf i).differentiable (by simp) x)
    (fun x _ => hφ.differentiable (by simp) x)

def lateral (R : ℝ) (q : ℝ × RelativeDegree.Circle) := wallPoint R q.1 q.2

theorem continuous_lateral (R : ℝ) : Continuous (lateral R) := by
  have he : Continuous embed :=
    coordinateIsometry.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ Plane)
  unfold lateral wallPoint rim
  exact he.comp (show Continuous (fun q : ℝ × RelativeDegree.Circle => (q.1, R • q.2.val))
    from by fun_prop)

theorem boundary_ae (R L : ℝ) {p : Space → Prop}
    (hm : MeasurableSet {x | p x})
    (h0 : ∀ y, p (embed (0,y))) (hL : ∀ y, p (embed (L,y)))
    (hw : ∀ᵐ z ∂dz L, ∀ᵐ a ∂arc, p (wallPoint R z a)) :
    ∀ᵐ x ∂(body R L).σ, p x := by
  have hc (z : ℝ) : Measurable (fun y => embed (z,y)) :=
    embed_measurable.comp (measurable_const.prodMk measurable_id)
  simp only [body, ae_add_measure_iff]
  refine ⟨⟨?_, (ae_map_iff (hc 0).aemeasurable hm).mpr (ae_of_all _ h0)⟩,
    (ae_map_iff (hc L).aemeasurable hm).mpr (ae_of_all _ hL)⟩
  have hl := (continuous_lateral R).measurable
  apply Measure.ae_smul_measure
  apply (ae_map_iff hl.aemeasurable hm).mpr
  exact (Measure.ae_prod_iff_ae_ae (hl hm)).mpr hw

theorem body_open (R L : ℝ) : IsOpen (body R L).region :=
  (slab_open L).inter (Metric.isOpen_ball.preimage horizontal.continuous)

theorem boundary_off_body (hr : 0 < R) (L : ℝ) :
    ∀ᵐ x ∂(body R L).σ, x ∉ (body R L).region := by
  apply boundary_ae R L (body_open R L).measurableSet.compl
  · intro y h
    exact h.1.1.false
  · intro y h
    exact h.1.2.false
  filter_upwards with z
  filter_upwards with a
  rw [mem_body, radius_wall hr]
  simp

theorem director_weak (hr : 0 < R) (hd : d.H1 (body R L)) :
    WeakGradient (body R L).region d.n d.G := by
  refine ⟨fun i _ hk _ => (hd.1 i).1.mono_measure (Measure.restrict_mono hk le_rfl),
    fun i j _ hk _ => ((hd.1 i).2.2.1 j).mono_measure (Measure.restrict_mono hk le_rfl),
    fun i j φ hφ hc ht => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (body R L).region)
    (fun x hx => by
      have hn := mt (@ht x) hx
      simp [fderiv_of_notMem_tsupport ℝ hn, image_eq_zero_of_notMem_tsupport hn])]
  refine ((hd.1 i).2.2.2 φ hφ hc j).trans ?_
  apply integral_eq_zero_of_ae
  filter_upwards [boundary_off_body hr L] with x hx
  simp [image_eq_zero_of_notMem_tsupport (mt (@ht x) hx)]

theorem derivativeMatrix_congr {f g : Space → Coord} {x : Space} (h : f =ᶠ[𝓝 x] g) :
    Colloid.derivativeMatrix f x = Colloid.derivativeMatrix g x := by
  ext i j
  have e : (fun y => f y i) =ᶠ[𝓝 x] (fun y => g y i) := h.mono fun y hy => congrFun hy i
  exact congrArg (fun l : Space →L[ℝ] ℝ => l (EuclideanSpace.single j 1)) e.fderiv_eq

/-- Any local Sobolev representative of the extension has the indicated
weak gradient a.e. No conditions on the lateral surface values are needed. -/
theorem identify_gradient (hr : 0 < R) (hd : d.H1 (body R L)) (hu : WeakGradient (slab L) u G)
    (hin : EqOn u d.n (body R L).region)
    (hout : ∀ x ∈ slab L, R < radius x → u x = radial w c s x) :
    ∀ᵐ x ∂volume.restrict (slab L),
      u x = value R w c s d x ∧ G x = gradient R w c s d x := by
  obtain ⟨f,hf,he⟩ := smooth_fill hr w c s
  let V := {x | x ∈ slab L ∧ R < radius x}
  have hV : IsOpen V := (slab_open L).inter (isOpen_lt continuous_const horizontal.continuous.norm)
  have hi := (hu.restrict (V := (body R L).region) (fun x hx => ((mem_body x).mp hx).1)
    hin).unique (body_open R L) (director_weak hr hd)
  have ho := (hu.restrict (V := V) (fun _ hx => hx.1)
    (v := f) (fun x hx => (hout x hx.1 hx.2).trans (he x hx.2.le).eq_of_nhds.symm)).unique
      hV (smooth_weak hf)
  filter_upwards [ae_restrict_mem (slab_open L).measurableSet, ae_restrict_of_ae hi,
    ae_restrict_of_ae ho, ae_restrict_of_ae (radius_ne_ae R)] with x hx hi' ho' hne
  rcases hne.lt_or_gt with h|h
  · have hb := (mem_body (R := R) x).mpr ⟨hx,h⟩
    simp only [value, gradient, ite_eq_left h]
    exact ⟨hin hb,hi' hb⟩
  · simp only [value, gradient, ite_eq_right h.not_gt]
    exact ⟨hout x hx h,(ho' ⟨hx,h⟩).trans (derivativeMatrix_congr (he x h.le))⟩

/-- Physical formulation with an independently supplied local H¹ field,
its distributional derivatives and the unrestricted divergence equation. -/
theorem noCharge_of_weak (hr : 0 < R) (hd : d.H1 (body R L))
    (hu : WeakGradient (slab L) u G) (hin : EqOn u d.n (body R L).region)
    (hout : ∀ x ∈ slab L, R < radius x → u x = radial w c s x)
    (ha : DivFree L u G) : NoCharge R L d :=
  noCharge hr hd (w := w) (c := c) (s := s)
    ((divFree_congr (identify_gradient hr hd hu hin hout)).mp ha)

/-- Changing representatives on a volume-null set preserves the local
Sobolev data, even when the tests meet the exceptional set. -/
theorem WeakGradient.congr (h : WeakGradient U u G) {v : Space → Coord}
    (he : ∀ᵐ x ∂volume.restrict U, u x = v x ∧ G x = H x) : WeakGradient U v H := by
  refine ⟨fun i K hk hc => ?_,fun i j K hk hc => ?_,fun i j φ hφ hc ht => ?_⟩
  · refine (h.val i K hk hc).ae_eq ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hk he] with x hx
    rw [hx.1]
  · refine (h.grad i j K hk hc).ae_eq ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hk he] with x hx
    rw [hx.2]
  refine Eq.trans (integral_congr_ae ?_) (h.ibp i j φ hφ hc ht)
  filter_upwards [ae_imp_of_ae_restrict he] with x hx
  by_cases hm : x ∈ U
  · rw [(hx hm).1, (hx hm).2]
  · have hn := mt (@ht x) hm
    simp [fderiv_of_notMem_tsupport ℝ hn, image_eq_zero_of_notMem_tsupport hn]

end Nematic.Extension
