-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TraceChain

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.Cylinder
open RelativeDegree SurfaceTrace

namespace DensityTrace

variable {R L : ℝ}

/-! The affine vector field below has outward normal component exactly one
on the two caps and on the wall. Thus the weak equation recovers unweighted
surface pairings. Using one smooth approximant as the test for another
gives a joint limit of all pairings, hence a Cauchy sequence in L². -/

private def weight (R L : ℝ) (i : Fin 3) (x : Space) : ℝ :=
  ![x 0 / R, x 1 / R, 2 * (x 2 / L) - 1] i

private theorem smooth_weight (R L : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (weight R L i) := by
  unfold weight
  fin_cases i <;> simp <;> fun_prop

private theorem continuous_embed : Continuous embed :=
  coordinateIsometry.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ Plane)

private theorem unit_flux (hr : 0 < R) (hl : 0 < L) :
    ∀ᵐ x ∂(body R L).σ, ∑ i, weight R L i x * (body R L).ν x i = 1 := by
  let P (x : Space) := x 2 = 0 ∨ x 2 = L ∨ (x 0 / R)^2 + (x 1 / R)^2 = 1
  have hm : MeasurableSet {x | P x} := by
    unfold P
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).union
      ((measurableSet_eq_fun (by fun_prop) measurable_const).union
        (measurableSet_eq_fun (by fun_prop) measurable_const))
  have hs : ∀ᵐ x ∂(body R L).σ, P x := by
    have hc (z : ℝ) : Measurable (fun y => embed (z,y)) :=
      embed_measurable.comp (measurable_const.prodMk measurable_id)
    have hw : Continuous (fun q : ℝ × RelativeDegree.Circle => wallPoint R q.1 q.2) :=
      continuous_embed.comp (continuous_fst.prodMk (by unfold rim; fun_prop))
    simp only [body, ae_add_measure_iff]
    refine ⟨⟨?_, (ae_map_iff (hc 0).aemeasurable hm).mpr (ae_of_all _ fun _ => .inl rfl)⟩,
      (ae_map_iff (hc L).aemeasurable hm).mpr (ae_of_all _ fun _ => .inr (.inl rfl))⟩
    apply Measure.ae_smul_measure
    apply (ae_map_iff hw.measurable.aemeasurable hm).mpr
    refine ae_of_all _ fun ⟨_, p⟩ => .inr (.inr ?_)
    change (R * p.val 0 / R)^2 + (R * p.val 1 / R)^2 = 1
    rw [mul_div_cancel_left₀ _ hr.ne', mul_div_cancel_left₀ _ hr.ne']
    have hn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    have hp : ‖p.val‖^2 = (1:ℝ) := by rw [hn, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hp
    simpa using hp
  filter_upwards [hs] with x hx
  by_cases h₀ : x 2 = 0
  · simp [Fin.sum_univ_three, weight, body, h₀, axial]
  by_cases hL : x 2 = L
  · norm_num [Fin.sum_univ_three, weight, body, hL, hl.ne', axial]
  simpa [Fin.sum_univ_three, weight, body, h₀, hL, sq] using
    (hx.resolve_left h₀).resolve_left hL

private theorem bounded_bulk {w : Space → ℝ} (hw : Continuous w) :
    MemLp w ⊤ (body R L).μ := by
  have hk := (isCompact_Icc (a := (0 : ℝ)) (b := L)).prod (isCompact_closedBall (0 : Plane) R)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hw.comp continuous_embed).continuousOn
  apply memLp_top_of_bound hw.aestronglyMeasurable C
  have hm : MeasurableSet {x | ‖w x‖ ≤ C} := measurableSet_le hw.norm.measurable measurable_const
  let : IsFiniteMeasure (area R) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  rw [body_volume, cyl]
  apply (ae_map_iff embed_measurable.aemeasurable hm).mpr
  apply (Measure.ae_prod_iff_ae_ae (embed_measurable hm)).mpr
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => ?_
  exact ae_restrict_of_forall_mem measurableSet_ball fun y hy =>
    hC (z,y) ⟨Ioo_subset_Icc_self hz, Metric.ball_subset_closedBall hy⟩

private theorem finite_surface (R L : ℝ) : IsFiniteMeasure (body R L).σ := by
  let : IsFiniteMeasure (area R) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (dz L) := by unfold dz; infer_instance
  dsimp only [body]
  exact @isFiniteMeasureAdd _ _ _ _ (@isFiniteMeasureAdd _ _ _ _
    (Measure.smul_finite _ ENNReal.ofReal_ne_top) (Measure.isFiniteMeasure_map _ _))
    (Measure.isFiniteMeasure_map _ _)

private theorem normal_lp {φ : Space → ℝ} (hφ : Test φ) (i : Fin 3) :
    MemLp (fun x => φ x * (body R L).ν x i) 2 (body R L).σ := by
  classical
  let μ := (body R L).σ
  let : IsFiniteMeasure μ := finite_surface R L
  have hc (v : Space → ℝ) (hv : Continuous v) :
      MemLp (fun x => φ x * v x) 2 μ :=
    (hφ.smooth.continuous.mul hv).memLp_of_hasCompactSupport hφ.compact.mul_right
  have hm (z : ℝ) : MeasurableSet {x : Space | x 2 = z} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hp := hc (fun x => ![x 0 / R, x 1 / R, (0 : ℝ)] i)
    (by fin_cases i <;> simp <;> fun_prop)
  have hL := MemLp.piecewise (hm L).nullMeasurableSet
    ((hc _ (continuous_const (y := axial 1 i))).restrict _) (hp.restrict _)
  have h0 := MemLp.piecewise (hm 0).nullMeasurableSet
    ((hc _ (continuous_const (y := axial (-1) i))).restrict _) (hL.restrict _)
  convert h0 using 1
  funext x
  simp only [body, piecewise, mem_ofPred_eq, ite_apply, mul_ite]

private theorem continuous_diff {w : Space → ℝ} (hw : ContDiff ℝ ∞ w) (i : Fin 3) :
    Continuous (diff i w) :=
  (hw.continuous_fderiv (by simp)).clm_apply continuous_const

private def bulkPair (R L : ℝ) (f : Scalar) (v : Space → ℝ) (d : Fin 3 → Space → ℝ) :=
  ∑ i, ((∫ x, f.val x * (weight R L i x * d i x) ∂(body R L).μ) +
    (∫ x, f.val x * (diff i (weight R L i) x * v x) ∂(body R L).μ) +
    (∫ x, f.g x i * (weight R L i x * v x) ∂(body R L).μ))

private theorem prod_int {μ : Measure Space} {a b : Space → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun x => a x * b x) μ := ha.integrable_mul hb

private theorem boundary_pair (hr : 0 < R) (hl : 0 < L) {f : Scalar} (hf : f.H1 (body R L))
    {φ : Space → ℝ} (hφ : Test φ) :
    (∫ x, f.tr x * φ x ∂(body R L).σ) = bulkPair R L f φ (fun i => diff i φ) := by
  let w := weight R L
  have hw (i : Fin 3) : ContDiff ℝ ∞ (w i) := smooth_weight R L i
  have ht (i : Fin 3) : Test (w i * φ) :=
    ⟨(hw i).mul hφ.smooth, hφ.compact.mul_left⟩
  have hi (i : Fin 3) :
      Integrable (fun x => f.tr x * (w i * φ) x * (body R L).ν x i) (body R L).σ := by
    simp_rw [mul_assoc]
    exact hf.2.1.integrable_mul (normal_lp (ht i) i)
  calc
    _ = ∫ x, ∑ i, f.tr x * (w i * φ) x * (body R L).ν x i ∂(body R L).σ := by
      apply integral_congr_ae
      filter_upwards [unit_flux hr hl] with x hx
      calc
        _ = f.tr x * φ x * (∑ i, w i x * (body R L).ν x i) := by rw [show
            (∑ i, w i x * (body R L).ν x i) = 1 from hx, mul_one]
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [Pi.mul_apply]
          ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      unfold bulkPair
      apply Finset.sum_congr rfl
      intro i _
      rw [← hf.2.2.2 _ (ht i).smooth (ht i).compact i]
      have hd : diff i (w i * φ) = w i * diff i φ + diff i (w i) * φ := by
        funext x
        unfold diff
        rw [fderiv_mul ((hw i).differentiable (by simp) x) (hφ.smooth.differentiable (by simp) x)]
        simp [mul_comm]
      have h₁ : MemLp (w i * diff i φ) 2 (body R L).μ :=
        (bounded_bulk (hw i).continuous).mul ((hφ.partial i).lp _)
      have h₂ : MemLp (diff i (w i) * φ) 2 (body R L).μ :=
        (bounded_bulk (continuous_diff (hw i) i)).mul (hφ.lp _)
      have h₃ : MemLp (w i * φ) 2 (body R L).μ := (ht i).lp _
      change (∫ x, f.val x * diff i (w i * φ) x + f.g x i * (w i * φ) x ∂(body R L).μ) = _
      rw [integral_add (prod_int hf.1 (((ht i).partial i).lp _))
        (prod_int (hf.2.2.1 i) h₃), hd]
      simp only [Pi.add_apply, mul_add]
      rw [integral_add (prod_int hf.1 h₁) (prod_int hf.1 h₂)]
      rfl

section Pairings

variable {μ : Measure Space} {a b w : Space → ℝ} {A B : ℕ → Space → ℝ}
  {ι : Type} {l : Filter ι} {p q : ι → ℕ}

private theorem inner_eq (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    inner ℝ (ha.toLp a) (hb.toLp b) = ∫ x, a x * b x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

private theorem pairing (hp : Tendsto p l atTop) (hq : Tendsto q l atTop)
    (ha : L2Limit μ A a) (hb : L2Limit μ B b)
    (hA : ∀ n, MemLp (A n) 2 μ) (hB : ∀ n, MemLp (B n) 2 μ) :
    Tendsto (fun j => ∫ x, A (p j) x * B (q j) x ∂μ) l (𝓝 (∫ x, a x * b x ∂μ)) := by
  have ta := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' A hA a ha.1).mpr ha.2
  have tb := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' B hB b hb.1).mpr hb.2
  have ht := (ta.comp hp).inner (𝕜 := ℝ) (tb.comp hq)
  simp only [Function.comp_apply, inner_eq] at ht
  exact ht

private theorem mul_limit (hw : MemLp w ⊤ μ) (hb : L2Limit μ B b) :
    L2Limit μ (fun n => w * B n) (w * b) := by
  refine ⟨hw.mul hb.1, ?_⟩
  have ht := ENNReal.Tendsto.const_mul hb.2 (Or.inr hw.eLpNorm_lt_top.ne)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun n => ?_)
  change eLpNorm (w * B n - w * b) 2 μ ≤ eLpNorm w ⊤ μ * eLpNorm (B n - b) 2 μ
  rw [← mul_sub]
  exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (f := B n - b) 2 hw.aestronglyMeasurable

private theorem weighted_pair (hp : Tendsto p l atTop) (hq : Tendsto q l atTop)
    (ha : L2Limit μ A a) (hb : L2Limit μ B b)
    (hA : ∀ n, MemLp (A n) 2 μ) (hB : ∀ n, MemLp (B n) 2 μ) (hw : MemLp w ⊤ μ) :
    Tendsto (fun j => ∫ x, A (p j) x * (w x * B (q j) x) ∂μ) l
      (𝓝 (∫ x, a x * (w x * b x) ∂μ)) :=
  pairing hp hq ha (mul_limit hw hb) hA (fun n => hw.mul (hB n))

private theorem fixed_limit (ha : MemLp a 2 μ) : L2Limit μ (fun _ => a) a := by
  refine ⟨ha, ?_⟩
  simp

end Pairings

variable {f : Scalar} {u : ℕ → Space → ℝ}

/-- The indices may vary independently. The first sequence supplies the
weak equation and the second supplies its compactly supported tests. -/
private theorem pair_limit (hr : 0 < R) (hl : 0 < L)
    (ht : ∀ n, Test (u n))
    (hv : L2Limit (body R L).μ u f.val)
    (hg : ∀ i, L2Limit (body R L).μ (fun n => diff i (u n)) (fun x => f.g x i))
    {v : ℕ → Space → ℝ} {b : Space → ℝ} {d : Fin 3 → Space → ℝ}
    (hs : ∀ n, Test (v n))
    (hb : L2Limit (body R L).μ v b)
    (hd : ∀ i, L2Limit (body R L).μ (fun n => diff i (v n)) (d i))
    {ι : Type} {l : Filter ι} {p q : ι → ℕ} (hp : Tendsto p l atTop) (hq : Tendsto q l atTop) :
    Tendsto (fun j => ∫ x, u (p j) x * v (q j) x ∂(body R L).σ) l
      (𝓝 (bulkPair R L f b d)) := by
  let a (n : ℕ) := Scalar.mk (u n) (fun x i => diff i (u n) x) (u n)
  have ha (n : ℕ) : (a n).H1 (body R L) :=
    TraceChain.contDiff_h1 hr hl ((ht n).smooth.of_le (by simp))
  have h : Tendsto (fun j =>
      bulkPair R L (a (p j)) (v (q j)) (fun i => diff i (v (q j)))) l
      (𝓝 (bulkPair R L f b d)) := by
    unfold bulkPair
    apply tendsto_finsetSum
    intro i _
    have hw : MemLp (weight R L i) ⊤ (body R L).μ :=
      bounded_bulk (smooth_weight R L i).continuous
    have hw' : MemLp (diff i (weight R L i)) ⊤ (body R L).μ :=
      bounded_bulk (continuous_diff (smooth_weight R L i) i)
    have h₁ := weighted_pair hp hq hv (hd i) (fun n => (ht n).lp _)
      (fun n => ((hs n).partial i).lp _) hw
    have h₂ := weighted_pair hp hq hv hb (fun n => (ht n).lp _) (fun n => (hs n).lp _) hw'
    have h₃ := weighted_pair hp hq (hg i) hb (fun n => ((ht n).partial i).lp _)
      (fun n => (hs n).lp _) hw
    exact (h₁.add h₂).add h₃
  exact h.congr' (Eventually.of_forall fun j =>
    (boundary_pair hr hl (ha (p j)) (hs (q j))).symm)

private theorem fst_top : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_fst

private theorem snd_top : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_snd

/-- The two diagonal terms and the mixed term have the same limit. -/
private theorem cauchy_of_pairings {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : ℕ → E} {c : ℝ}
    (h : Tendsto (fun j : ℕ × ℕ => inner ℝ (U j.1) (U j.2)) atTop (𝓝 c)) :
    CauchySeq U := by
  have hd : Tendsto (fun n => inner ℝ (U n) (U n)) atTop (𝓝 c) :=
    h.comp tendsto_atTop_diagonal
  have ht := (((hd.comp fst_top).sub h).sub (h.sub (hd.comp snd_top))).sqrt
  simp only [sub_self, Real.sqrt_zero] at ht
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply]
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (U j.1 - U j.2)),
    ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm (U j.1) (U j.2)]

private theorem trace_exists (hr : 0 < R) (hl : 0 < L)
    (ht : ∀ n, Test (u n))
    (hv : L2Limit (body R L).μ u f.val)
    (hg : ∀ i, L2Limit (body R L).μ (fun n => diff i (u n)) (fun x => f.g x i)) :
    ∃ g, L2Limit (body R L).σ u g := by
  have hu (n : ℕ) : MemLp (u n) 2 (body R L).σ :=
    (TraceChain.contDiff_h1 hr hl ((ht n).smooth.of_le (by simp))).2.1
  let U (n : ℕ) := (hu n).toLp (u n)
  have hc : CauchySeq U := by
    have h := pair_limit (f := f) hr hl ht hv hg ht hv (d := fun i x => f.g x i)
      hg fst_top snd_top
    apply cauchy_of_pairings
    exact h.congr' (Eventually.of_forall fun j => (inner_eq (hu j.1) (hu j.2)).symm)
  obtain ⟨g, h⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨g, Lp.memLp g, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu g (Lp.memLp g)).mp ?_⟩
  rw [Lp.toLp_coeFn]
  exact h

end DensityTrace

open DensityTrace

/-- Strong convergence of the values and weak derivatives in the cylinder
forces strong convergence to the prescribed trace on its entire boundary. -/
theorem trace_limit {R L : ℝ} {f : Scalar} {u : ℕ → Space → ℝ}
    (hr : 0 < R) (hl : 0 < L) (hf : f.H1 (body R L)) (ht : ∀ n, Test (u n))
    (hv : L2Limit (body R L).μ u f.val)
    (hg : ∀ i, L2Limit (body R L).μ (fun n => diff i (u n)) (fun x => f.g x i)) :
    L2Limit (body R L).σ u f.tr := by
  let : IsFiniteMeasure (body R L).σ := finite_surface R L
  obtain ⟨g, h⟩ := trace_exists (f := f) hr hl ht hv hg
  have he : g =ᵐ[(body R L).σ] f.tr := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (h.1.integrable (by norm_num)).locallyIntegrable
      (hf.2.1.integrable (by norm_num)).locallyIntegrable
    intro φ hφ hk
    have hs : Test φ := ⟨hφ, hk⟩
    have hu (n : ℕ) : MemLp (u n) 2 (body R L).σ :=
      (ht n).smooth.continuous.memLp_of_hasCompactSupport (ht n).compact
    have hp : MemLp φ 2 (body R L).σ := hφ.continuous.memLp_of_hasCompactSupport hk
    have hb := pair_limit (f := f) hr hl ht hv hg (v := fun _ => φ)
      (fun _ => hs) (fixed_limit (hs.lp _)) (d := fun i => diff i φ)
      (fun i => fixed_limit ((hs.partial i).lp _)) tendsto_id tendsto_id
    rw [← boundary_pair hr hl hf hs] at hb
    have hσ := pairing tendsto_id tendsto_id h (fixed_limit hp) hu (fun _ => hp)
    simpa only [smul_eq_mul, mul_comm] using tendsto_nhds_unique hσ hb
  refine ⟨hf.2.1, h.2.congr' (Eventually.of_forall fun n => ?_)⟩
  exact eLpNorm_congr_ae (EventuallyEq.rfl.sub he)

end Nematic.Cylinder
