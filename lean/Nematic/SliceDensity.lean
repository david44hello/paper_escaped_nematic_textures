-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SmoothDensity

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ENNReal

namespace Nematic.Cylinder
open RelativeDegree
open SurfaceTrace (Test diff)

namespace SmoothDensity

variable {R L : ℝ} {u : ℕ → Space → ℝ} {f : Space → ℝ}

private theorem limit_mono {μ ν : Measure Space} (h : L2Limit μ u f) (hle : ν ≤ μ) :
    L2Limit ν u f := by
  refine ⟨h.1.mono_measure hle, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2
    (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hle)

private theorem limit_smul {μ : Measure Space} (h : L2Limit μ u f) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) : L2Limit (c • μ) u f := by
  refine ⟨h.1.smul_measure hc, ?_⟩
  simp_rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top two_ne_zero ENNReal.ofNat_ne_top c,
    smul_eq_mul]
  have ht := ENNReal.Tendsto.const_mul h.2 (Or.inr
    (ENNReal.rpow_ne_top_of_nonneg (ENNReal.toReal_nonneg (a := 1 / 2)) hc))
  rwa [mul_zero] at ht

private theorem pullback {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {e : Y → Space} (he : Measurable e) (hu : ∀ n, Test (u n))
    (h : L2Limit (ν.map e) u f) : L2Limit ν (fun n => u n ∘ e) (f ∘ e) := by
  refine ⟨h.1.comp_of_map he.aemeasurable, h.2.congr' (Eventually.of_forall fun n => ?_)⟩
  exact eLpNorm_map_measure
    ((hu n).smooth.continuous.aestronglyMeasurable.sub h.1.aestronglyMeasurable)
    he.aemeasurable

private theorem cont_embed : Continuous embed :=
  coordinateIsometry.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ Plane)

private theorem cont_face (z : ℝ) : Continuous (fun y => embed (z,y)) :=
  cont_embed.comp (continuous_const.prodMk continuous_id)

/-- The two disk measures are summands of the boundary measure, so both
cap traces converge along the original sequence. -/
theorem caps (hd : SmoothDensity) {R L : ℝ} (hr : 0 < R) (hl : 0 < L) :
    SmoothCapDensity R L := by
  intro a ha
  obtain ⟨v, hv, _, hg, ht⟩ := hd R L hr hl a ha
  rw [body_volume] at hg
  refine ⟨v, hv, hg, ?_⟩
  intro z hz
  apply pullback (cont_face z).measurable hv
  apply limit_mono ht
  dsimp only [body]
  rcases hz with rfl | rfl
  · exact Measure.le_add_right (Measure.le_add_left le_rfl)
  · exact Measure.le_add_left le_rfl

/- The wall carries R dz dθ. Remove the positive constant only after
restricting to this summand, retaining the unit-circle arclength measure. -/
private theorem wall_limit (hr : 0 < R) (h : L2Limit (body R L).σ u f) :
    L2Limit (((dz L).prod arc).map (fun q => wallPoint R q.1 q.2)) u f := by
  have hw := limit_mono h (Measure.le_add_right (Measure.le_add_right le_rfl))
  have hR := (ENNReal.ofReal_pos.mpr hr).ne'
  simpa only [smul_smul, ENNReal.inv_mul_cancel hR ENNReal.ofReal_ne_top, one_smul]
    using limit_smul hw (ENNReal.inv_ne_top.mpr hR)

/- The line derivative calculation from CylinderMixed, on an arbitrary
horizontal section. The two partials are restrictions of the bulk partials. -/
private theorem regular_slice {φ : Space → ℝ} (hφ : Test φ) (R z : ℝ) :
    Regular R (fun y => φ (embed (z,y))) (fun y => diff 0 φ (embed (z,y)))
      (fun y => diff 1 φ (embed (z,y))) := by
  refine ⟨(hφ.smooth.continuous.comp (cont_face z)).continuousOn,
    ((hφ.partial 0).smooth.continuous.comp (cont_face z)).continuousOn,
    ((hφ.partial 1).smooth.continuous.comp (cont_face z)).continuousOn, ?_⟩
  intro p _ v
  let w := v 0 • Global.axisVector 0 + v 1 • Global.axisVector 1
  have he : (fun t => embed (z, line p v t)) = fun t => embed (z,p) + t • w := by
    funext t
    ext j
    fin_cases j <;> simp [embed, line, w, Global.axisVector]
  have h := (hφ.smooth.differentiable (by simp) (embed (z,p))).hasFDerivAt.hasLineDerivAt w
  unfold HasLineDerivAt at h
  simp_rw [← congrFun he] at h
  simpa only [w, map_add, map_smul, smul_eq_mul, diff] using h

section Fubini

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

private theorem norm_two {g : X → ℝ} (hg : MemLp g 2 μ) :
    eLpNorm g 2 μ = ENNReal.ofReal √(∫ x, g x ^ 2 ∂μ) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs]

private theorem integral_sq_tendsto {d : ℕ → X → ℝ} (hd : ∀ n, MemLp (d n) 2 μ)
    (h : Tendsto (fun n => eLpNorm (d n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, d n x ^ 2 ∂μ) atTop (𝓝 0) := by
  have ht := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).pow 2
  rw [ENNReal.toReal_zero, zero_pow (by decide : 2 ≠ 0)] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [Function.comp_apply, norm_two (hd n), ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

variable [SFinite μ] [SFinite ν]

private theorem fiber_memLp {g : X × Y → ℝ} (hg : MemLp g 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => g (x,y)) 2 ν := by
  filter_upwards [hg.aestronglyMeasurable.prodMk_left, hg.integrable_sq.prod_right_ae]
    with x hm hi
  exact (memLp_two_iff_integrable_sq hm).mpr hi

/- The L¹ norm of the squared fiber error equals the integral of the
squared error on the product. Fubini therefore gives convergence in
measure in the first variable, hence almost everywhere on a subsequence. -/
private theorem fiber_errors {d : ℕ → X × Y → ℝ} (hd : ∀ n, MemLp (d n) 2 (μ.prod ν))
    (h : Tendsto (fun n => eLpNorm (d n) 2 (μ.prod ν)) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂μ,
      Tendsto (fun n => eLpNorm (fun y => d (s n) (x,y)) 2 ν) atTop (𝓝 0) := by
  let E (n : ℕ) (x : X) := ∫ y, d n (x,y) ^ 2 ∂ν
  have hi (n : ℕ) : Integrable (E n) μ := (hd n).integrable_sq.integral_prod_left
  have hE (n : ℕ) : eLpNorm (E n) 1 μ =
      ENNReal.ofReal (∫ q, d n q ^ 2 ∂μ.prod ν) := by
    have hn (x : X) : 0 ≤ E n x := integral_nonneg fun _ => sq_nonneg _
    rw [MemLp.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr (hi n)), integral_prod _ (hd n).integrable_sq]
    simp only [ENNReal.toReal_one, inv_one, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (hn _)]
    rfl
  have hm : TendstoInMeasure μ E atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    change Tendsto (fun n => eLpNorm (E n - 0) 1 μ) atTop (𝓝 0)
    simp_rw [sub_zero, hE]
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (integral_sq_tendsto hd h)
  obtain ⟨s, hs, ht⟩ := hm.exists_seq_tendsto_ae
  refine ⟨s, hs, ?_⟩
  filter_upwards [ht, ae_all_iff.mpr (fun n => fiber_memLp (hd (s n)))] with x hx hdx
  have he := ENNReal.tendsto_ofReal hx.sqrt
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at he
  exact he.congr' (Eventually.of_forall fun n => (norm_two (hdx n)).symm)

end Fubini

private theorem fiber_limit {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasure ν] {e : ℝ × Y → Space} (he : Measurable e)
    (hu : ∀ n, Test (u n)) (h : L2Limit (((dz L).prod ν).map e) u f) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ z ∂dz L,
      L2Limit ν (fun n y => u (s n) (e (z,y))) (fun y => f (e (z,y))) := by
  let : IsFiniteMeasure (dz L) := by unfold dz; infer_instance
  have hp := pullback he hu h
  have hv (n : ℕ) : MemLp (u n ∘ e) 2 ((dz L).prod ν) := by
    apply MemLp.comp_of_map _ he.aemeasurable
    exact (hu n).smooth.continuous.memLp_of_hasCompactSupport (hu n).compact
  obtain ⟨s, hs, ht⟩ := fiber_errors (fun n => (hv n).sub hp.1) hp.2
  refine ⟨s, hs, ?_⟩
  filter_upwards [fiber_memLp hp.1, ht] with z hz htz
  exact ⟨hz, htz⟩

private theorem subseq {X : Type} [MeasurableSpace X] {μ : Measure X}
    {v : ℕ → X → ℝ} {g : X → ℝ} {s : ℕ → ℕ} (h : L2Limit μ v g)
    (hs : StrictMono s) : L2Limit μ (fun n => v (s n)) g :=
  ⟨h.1, h.2.comp hs.tendsto_atTop⟩

/-- Smooth scalar density yields disk graph closure with the prescribed
lateral trace. Successive extractions give a single sequence for all four
limits, so the rim approximants are restrictions of the disk approximants. -/
theorem slicing (hd : SmoothDensity) : RelativeDegree.TraceSlicing := by
  intro R L hr hl a ha
  obtain ⟨v, hv, hval, hg, htr⟩ := hd R L hr hl a ha
  rw [body_volume] at hval hg
  let : IsFiniteMeasure (area R) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hw : Continuous (fun q : ℝ × RelativeDegree.Circle => wallPoint R q.1 q.2) :=
    cont_embed.comp (continuous_fst.prodMk (by unfold rim; fun_prop))
  obtain ⟨s, hs, h₀⟩ := fiber_limit (ν := area R) (L := L) embed_measurable hv hval
  have gx := subseq (hg 0) hs
  obtain ⟨t, ht, hx⟩ := fiber_limit (ν := area R) (L := L) embed_measurable
    (fun n => (hv (s n)).partial 0) gx
  have gy := subseq (subseq (hg 1) hs) ht
  obtain ⟨j, hj, hy⟩ := fiber_limit (ν := area R) (L := L) embed_measurable
    (fun n => (hv (s (t n))).partial 1) gy
  have gt := subseq (subseq (subseq (wall_limit hr htr) hs) ht) hj
  obtain ⟨k, hk, hb⟩ := fiber_limit (ν := arc) (L := L) hw.measurable
    (fun n => hv (s (t (j n)))) gt
  filter_upwards [h₀, hx, hy, hb] with z hz hxz hyz hbz
  -- All four limits now use the same tests indexed by s ∘ t ∘ j ∘ k.
  have hval' := subseq hz (ht.comp (hj.comp hk))
  have hx' := subseq hxz (hj.comp hk)
  have hy' := subseq hyz hk
  refine ⟨_, _, _, ?_, hval', hx', hy', hbz⟩
  exact fun n => regular_slice (hv (s (t (j (k n))))) R z

end SmoothDensity
end Nematic.Cylinder
