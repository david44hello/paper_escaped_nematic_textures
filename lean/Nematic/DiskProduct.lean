-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EndGreen
public import Nematic.CylinderMixedDisk

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology

namespace Nematic.Cylinder
open RelativeDegree

/-- Scalar composition on the disk, including the trace. The outer function
has a derivative at every point of `[-1,1]`, continuous on that interval.
This includes the ordinary derivative at each endpoint. -/
def DiskChain (R : ℝ) : Prop :=
  ∀ (u x y : Plane → ℝ) (a : RelativeDegree.Circle → ℝ), H1 R u x y a →
    (∀ᵐ q ∂area R, u q ∈ Icc (-1:ℝ) 1) → (∀ᵐ p ∂arc, a p ∈ Icc (-1:ℝ) 1) →
    ∀ P h, Chain P h → H1 R (P ∘ u) (fun q => h (u q) * x q)
      (fun q => h (u q) * y q) (P ∘ a)

namespace DiskProduct

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {U V : ℕ → X → ℝ} {u v : X → ℝ} {R : ℝ}

private theorem limit_congr (hu : L2Limit μ U u) (he : u =ᵐ[μ] v) :
    L2Limit μ U v := by
  refine ⟨hu.1.ae_eq he, hu.2.congr' (Eventually.of_forall fun n => ?_)⟩
  apply eLpNorm_congr_ae
  filter_upwards [he] with q hq
  exact congrArg (U n q - ·) hq

private theorem limit_of_bound (hu : L2Limit μ U u) (hv : MemLp v 2 μ)
    (hm : ∀ n, AEStronglyMeasurable (V n) μ) (C : ℝ)
    (hb : ∀ n q, ‖V n q - v q‖ ≤ C * ‖U n q - u q‖) : L2Limit μ V v := by
  refine ⟨hv, ?_⟩
  have ht := ENNReal.Tendsto.const_mul hu.2 (Or.inr (ENNReal.ofReal_ne_top (r := C)))
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hm n).sub hv.aestronglyMeasurable) (ae_of_all _ (hb n)) 2)

/- A uniformly bounded continuous multiplier can vary with the
approximants. Vitali applies because the products are dominated by
a fixed multiple of a strongly convergent sequence. -/
private theorem limit_mul [IsFiniteMeasure μ] (hu : L2Limit μ U u) (hv : L2Limit μ V v)
    (hU : ∀ n, MemLp (U n) 2 μ) (hV : ∀ n, MemLp (V n) 2 μ)
    {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hb : ∀ t, ‖g t‖ ≤ C) :
    L2Limit μ (fun n q => g (U n q) * V n q) (fun q => g (u q) * v q) := by
  have bound (s t : ℝ) : ‖g s * t‖ ≤ ‖C * t‖ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hb s).trans (le_abs_self _)) (norm_nonneg _)
  have hm (n : ℕ) : AEStronglyMeasurable (fun q => g (U n q) * V n q) μ :=
    (hg.comp_aestronglyMeasurable (hU n).aestronglyMeasurable).mul (hV n).aestronglyMeasurable
  have hl : MemLp (fun q => g (u q) * v q) 2 μ :=
    (hv.1.const_mul C).mono ((hg.comp_aestronglyMeasurable hu.1.aestronglyMeasurable).mul
      hv.1.aestronglyMeasurable)
      (ae_of_all _ fun q => bound _ _)
  have hs : L2Limit μ (fun n q => C * V n q) (fun q => C * v q) := by
    refine limit_of_bound hv (hv.1.const_mul C)
      (fun n => ((hV n).const_mul C).aestronglyMeasurable) ‖C‖ ?_
    intro n q
    rw [← mul_sub, norm_mul]
  refine ⟨hl, tendsto_Lp_finite_of_tendstoInMeasure (by norm_num) (by norm_num) hm hl ?_ ?_⟩
  · have hi := unifIntegrable_of_tendsto_Lp (by norm_num) (by norm_num)
      (fun n => (hV n).const_mul C) hs.1 hs.2
    exact hi.ae_mono hm fun n => ae_of_all _ fun q => eNorm_le_iff_norm_le.mpr (bound _ _)
  · have tu : TendstoInMeasure μ U atTop u :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hu.2
    have tv : TendstoInMeasure μ V atTop v :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hv.2
    apply (exists_seq_tendstoInMeasure_atTop_iff hm).mpr
    intro k hk
    obtain ⟨l, hl', ha⟩ := (tu.comp hk.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨m, hm', hd⟩ := (tv.comp (hk.comp hl').tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨l ∘ m, hl'.comp hm', ?_⟩
    filter_upwards [ha, hd] with q hq hq'
    exact (hg.continuousAt.tendsto.comp (hq.comp hm'.tendsto_atTop)).mul hq'

/-- Continue along the endpoint tangents by integrating the derivative
held constant beyond the two endpoints. -/
private theorem extend_chain {P h : ℝ → ℝ} (hp : Chain P h) :
    ∃ (F g : ℝ → ℝ) (C : ℝ), Continuous g ∧ (∀ t, ‖g t‖ ≤ C) ∧
      (∀ t, HasDerivAt F (g t) t) ∧ EqOn F P (Icc (-1) 1) ∧ EqOn g h (Icc (-1) 1) := by
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  let r := projIcc (-1) 1 hab
  let g := fun t => h (r t)
  have hg : Continuous g := hp.1.comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) fun t => (r t).property
  have he : EqOn g h (Icc (-1) 1) := by
    intro t ht
    simp [g, r, projIcc_of_mem, ht]
  obtain ⟨C, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hp.1
  let F := fun t => P 0 + ∫ s in (0:ℝ)..t, g s
  refine ⟨F, g, C, hg, fun t => hc _ (r t).property, ?_, ?_, he⟩
  · intro t
    exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _
  · intro t ht
    have hd (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt P (g s) s := by
      have hst := uIcc_subset_Icc (show (0:ℝ) ∈ Icc (-1) 1 by norm_num) ht hs
      rw [he hst]
      exact hp.2 s hst
    unfold F
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable _ _)]
    exact add_sub_cancel _ _

private theorem limit_comp [IsFiniteMeasure μ] (hu : L2Limit μ U u)
    (hU : ∀ n, MemLp (U n) 2 μ) (hrange : ∀ᵐ q ∂μ, u q ∈ Icc (-1:ℝ) 1)
    {F g : ℝ → ℝ} {C : ℝ} (hd : ∀ t, HasDerivAt F (g t) t) (hb : ∀ t, ‖g t‖ ≤ C) :
    L2Limit μ (fun n => F ∘ U n) (F ∘ u) := by
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have h : MemLp (F ∘ u) 2 μ := MemLp.of_bound
    (hf.comp_aestronglyMeasurable hu.1.aestronglyMeasurable) M (hrange.mono fun q hq => hM _ hq)
  refine limit_of_bound hu h (fun n => hf.comp_aestronglyMeasurable
    (hU n).aestronglyMeasurable) C ?_
  intro n q
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) (mem_univ (u q)) (mem_univ (U n q))

private theorem regular_lp (hr : 0 < R) {a b c : Plane → ℝ} (ha : Regular R a b c) :
    MemLp a 2 (area R) ∧ MemLp b 2 (area R) ∧ MemLp c 2 (area R) ∧
      MemLp (a ∘ rim R) 2 arc := by
  obtain ⟨_, _, _, _, ha', hb, hc, ht⟩ := ha.h1 hr
  exact ⟨ha'.1, hb.1, hc.1, ht.1⟩

private theorem line_zero (p v : Plane) : line p v 0 = p := by
  ext j
  fin_cases j <;> simp [line]

private theorem regular_comp {a b c : Plane → ℝ} (ha : Regular R a b c)
    {F g : ℝ → ℝ} (hg : Continuous g) (hd : ∀ t, HasDerivAt F (g t) t) :
    Regular R (F ∘ a) (fun q => g (a q) * b q) (fun q => g (a q) * c q) := by
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  refine ⟨hf.comp_continuousOn ha.1, (hg.comp_continuousOn ha.1).mul ha.2.1,
    (hg.comp_continuousOn ha.1).mul ha.2.2.1, ?_⟩
  intro p hp v
  have hh := (hd _).comp 0 (ha.2.2.2 p hp v)
  rw [line_zero] at hh
  rw [show v 0 * (g (a p) * b p) + v 1 * (g (a p) * c p) =
    g (a p) * (v 0 * b p + v 1 * c p) by ring]
  exact hh

end DiskProduct

open DiskProduct

/-- Apply the extended chain to the same approximants for all four
limits. Only their limits need to lie in the prescribed interval. -/
theorem diskChain {R : ℝ} (hr : 0 < R) : DiskChain R := by
  intro u x y a hu hur har P h hp
  obtain ⟨F, g, C, hg, hb, hd, hF, he⟩ := extend_chain hp
  obtain ⟨U, A, B, hreg, hU, hA, hB, ht⟩ := hu
  have hl (n : ℕ) := regular_lp hr (hreg n)
  let : IsFiniteMeasure (area R) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine ⟨fun n => F ∘ U n, fun n q => g (U n q) * A n q, fun n q => g (U n q) * B n q,
    fun n => regular_comp (hreg n) hg hd, ?_, ?_, ?_, ?_⟩
  · exact limit_congr (limit_comp hU (fun n => (hl n).1) hur hd hb)
      (hur.mono fun _ hq => hF hq)
  · refine limit_congr (limit_mul hU hA (fun n => (hl n).1) (fun n => (hl n).2.1) hg hb) ?_
    exact hur.mono fun q hq => congrArg (· * x q) (he hq)
  · refine limit_congr (limit_mul hU hB (fun n => (hl n).1) (fun n => (hl n).2.2.1) hg hb) ?_
    exact hur.mono fun q hq => congrArg (· * y q) (he hq)
  · exact limit_congr (limit_comp ht (fun n => (hl n).2.2.2) har hd hb)
      (har.mono fun _ hq => hF hq)

namespace DiskProduct

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {U V : ℕ → X → ℝ} {u v : X → ℝ} {R : ℝ}

private theorem prod_int (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun q => u q * v q) μ :=
  memLp_one_iff_integrable.mp (hu.mul hv)

/-- Both factors may vary along the approximating sequence. -/
private theorem pairing (hu : L2Limit μ U u) (hv : L2Limit μ V v)
    (hU : ∀ n, MemLp (U n) 2 μ) (hV : ∀ n, MemLp (V n) 2 μ) :
    Tendsto (fun n => ∫ q, U n q * V n q ∂μ) atTop (𝓝 (∫ q, u q * v q ∂μ)) := by
  have tu := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU u hu.1).mpr hu.2
  have tv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' V hV v hv.1).mpr hv.2
  have he {a b : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      inner ℝ (ha.toLp a) (hb.toLp b) = ∫ q, a q * b q ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with q hq hq'
    simp [hq, hq', mul_comm]
  have ht := tu.inner (𝕜 := ℝ) tv
  simp_rw [he] at ht
  exact ht

private theorem rim_pairing {A B : ℕ → RelativeDegree.Circle → ℝ}
    {a b : RelativeDegree.Circle → ℝ} (ha : L2Limit arc A a) (hb : L2Limit arc B b)
    (hA : ∀ n, MemLp (A n) 2 arc) (hB : ∀ n, MemLp (B n) 2 arc) (i : Fin 2) :
    Tendsto (fun n => ∫ p, A n p * B n p * p.val i ∂arc) atTop
      (𝓝 (∫ p, a p * b p * p.val i ∂arc)) := by
  have hn (p : RelativeDegree.Circle) : ‖p.val i‖ ≤ 1 := by
    exact (PiLp.norm_apply_le p.val i).trans_eq (mem_sphere_zero_iff_norm.mp p.property)
  have hm {f : RelativeDegree.Circle → ℝ} (hf : MemLp f 2 arc) :
      MemLp (fun p => f p * p.val i) 2 arc := by
    refine hf.mono (hf.aestronglyMeasurable.mul
      (show Continuous (fun p : RelativeDegree.Circle => p.val i) by fun_prop).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hn p)
  have ht : L2Limit arc (fun n p => B n p * p.val i) (fun p => b p * p.val i) := by
    refine limit_of_bound hb (hm hb.1) (fun n => (hm (hB n)).aestronglyMeasurable) 1 ?_
    intro n p
    rw [← sub_mul, norm_mul, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hn p)
  simp_rw [mul_assoc]
  exact pairing ha ht hA (fun n => hm (hB n))

private theorem regular_parts (hr : 0 < R) {f g : Plane → ℝ} {df dg : Fin 2 → Plane → ℝ}
    (hf : Regular R f (df 0) (df 1)) (hg : Regular R g (dg 0) (dg 1)) (i : Fin 2) :
    (∫ q, f q * dg i q ∂area R) + (∫ q, df i q * g q ∂area R) =
      R * ∫ p, f (rim R p) * g (rim R p) * p.val i ∂arc := by
  let D := fun j q => f q * dg j q + df j q * g q
  have h : Regular R (fun q => f q * g q) (D 0) (D 1) := by
    refine ⟨hf.1.mul hg.1, (hf.1.mul hg.2.1).add (hf.2.1.mul hg.1),
      (hf.1.mul hg.2.2.1).add (hf.2.2.1.mul hg.1), ?_⟩
    intro p hp v
    have hp' := (hf.2.2.2 p hp v).mul (hg.2.2.2 p hp v)
    rw [line_zero] at hp'
    convert hp' using 1
    unfold D
    ring
  obtain ⟨hf', hx, hy, _⟩ := regular_lp hr hf
  obtain ⟨hg', hx', hy', _⟩ := regular_lp hr hg
  fin_cases i
  · exact (integral_add (prod_int hf' hx') (prod_int hx hg')).symm.trans (diskGauss hr h 0)
  · exact (integral_add (prod_int hf' hy') (prod_int hy hg')).symm.trans (diskGauss hr h 1)

private theorem grad_limit (hr : 0 < R) {A B E : ℕ → Plane → ℝ}
    {d : Fin 2 → Plane → ℝ} (h : ∀ n, Regular R (A n) (B n) (E n))
    (hx : L2Limit (area R) B (d 0)) (hy : L2Limit (area R) E (d 1)) (i : Fin 2) :
    L2Limit (area R) (fun n => ![B n, E n] i) (d i) ∧
      ∀ n, MemLp (![B n, E n] i) 2 (area R) := by
  fin_cases i
  · exact ⟨hx, fun n => (regular_lp hr (h n)).2.1⟩
  · exact ⟨hy, fun n => (regular_lp hr (h n)).2.2.1⟩

end DiskProduct

/-- Disk product formula for two arbitrary scalar H¹ functions. The
value, derivative and trace pairings all converge by L² continuity. -/
theorem diskProduct {R : ℝ} (hr : 0 < R) {u v : Plane → ℝ}
    {du dv : Fin 2 → Plane → ℝ} {a b : RelativeDegree.Circle → ℝ}
    (hu : H1 R u (du 0) (du 1) a) (hv : H1 R v (dv 0) (dv 1) b) (i : Fin 2) :
    Integrable (fun q => u q * dv i q + du i q * v q) (area R) ∧
    (∫ q, u q * dv i q + du i q * v q ∂area R) =
      R * ∫ p, a p * b p * p.val i ∂arc := by
  obtain ⟨U, A, B, hU, hu', hx, hy, ha⟩ := hu
  obtain ⟨V, E, F, hV, hv', hx', hy', hb⟩ := hv
  obtain ⟨hdu, hdu'⟩ := grad_limit (d := du) hr hU hx hy i
  obtain ⟨hdv, hdv'⟩ := grad_limit (d := dv) hr hV hx' hy' i
  have h₁ := prod_int hu'.1 hdv.1
  have h₂ := prod_int hdu.1 hv'.1
  refine ⟨h₁.add h₂, ?_⟩
  rw [integral_add h₁ h₂]
  have t₁ := pairing hu' hdv (fun n => (regular_lp hr (hU n)).1) hdv'
  have t₂ := pairing hdu hv' hdu' (fun n => (regular_lp hr (hV n)).1)
  have t₃ := rim_pairing ha hb (fun n => (regular_lp hr (hU n)).2.2.2)
    (fun n => (regular_lp hr (hV n)).2.2.2) i
  exact tendsto_nhds_unique_of_eventuallyEq (t₁.add t₂) (t₃.const_mul R)
    (Eventually.of_forall fun n => regular_parts (df := ![A n, B n]) (dg := ![E n, F n])
      hr (hU n) (hV n) i)

/-- Green's formula for the composed product on a positive-radius disk. -/
theorem diskIBP_of_chain {R : ℝ} (hr : 0 < R) : DiskIBP R := by
  intro u v du dv a b hu hv hur har P h hp i
  have hP := diskChain hr u _ _ a hu hur har P h hp
  have ht := diskProduct (du := fun j q => h (u q) * du q j.castSucc)
    (dv := fun j q => dv q j.castSucc) hr hP hv i
  simpa only [Function.comp_apply, mul_right_comm (h _) (du _ _) (v _)] using ht

end Nematic.Cylinder
