-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.CompactComposition

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix ContDiff
namespace Nematic.CompactSystem

open Global (CompactComposition Sobolev WeakPartial axisVector)
open Nematic.Pullback

/-! # Locality on the far-field level set

For a bounded region the gradient of its constant extension is needed on
the entire complement, including any part of the boundary of positive
volume. The scaled arctangents tend uniformly to zero and their derivatives
converge boundedly to the indicator of zero. Apply compact composition to
each shifted coordinate and pass to the limit in the weak derivative.
-/

private def scaledArctan (r t : ℝ) : ℝ := Real.arctan (r * t) / r

private def slope (r t : ℝ) : ℝ := 1 / (1 + (r * t) ^ 2)

private theorem slope_continuous (r : ℝ) : Continuous (slope r) := by
  unfold slope
  fun_prop (disch := intro; positivity)

private theorem scaledArctan_deriv {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (scaledArctan r) (slope r t) t := by
  simpa [slope, mul_div_cancel_right₀ _ hr.ne'] using!
    (((hasDerivAt_id' t).const_mul r).arctan.div_const r)

private theorem scaledArctan_limit (t : ℝ) :
    Tendsto (fun r => scaledArctan r t) atTop (𝓝 0) :=
  tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall fun r => (Real.neg_pi_div_two_lt_arctan (r * t)).le)
    (Eventually.of_forall fun r => (Real.arctan_lt_pi_div_two (r * t)).le) tendsto_id

private theorem slope_limit {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun r => slope r t) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => r ^ 2 * t ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_mul_const (sq_pos_of_ne_zero ht)
  simp only [slope, mul_pow]
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_left zero_le_one) h)

private theorem scaledArctan_bound {r : ℝ} (hr : 0 < r) (t a b : ℝ) :
    ‖scaledArctan r t * a + slope r t * b‖ ≤ ‖t * a‖ + ‖b‖ := by
  have ht : ‖scaledArctan r t‖ ≤ ‖t‖ := by
    rw [scaledArctan, Real.norm_eq_abs, abs_div, Real.norm_eq_abs,
      div_le_iff₀ (abs_pos.mpr hr.ne')]
    exact Real.abs_arctan_le_abs.trans (by rw [abs_mul, mul_comm])
  have hd : ‖slope r t‖ ≤ 1 := by
    rw [slope, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg _))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hd

variable {d : Director} {v : Coord} {K : Set Space}

private theorem scaledArctan_weak (hcomp : CompactComposition) (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v) (i j : Fin 3)
    {r : ℝ} (hr : 0 < r) :
    WeakPartial (fun x => scaledArctan r (d.n x i - v i))
      (fun x => slope r (d.n x i - v i) * d.G x i j) j := by
  let u := fun y : Coord => cov (basis i) y - v i
  -- Normalize at the target origin. This offset cancels in F(n) - F(v).
  let F := fun y => scaledArctan r (u y) - scaledArctan r (u 0)
  let A := fun y => slope r (u y) • basis i
  have hA : Continuous A := by
    have hu : Continuous u := (cov (basis i)).continuous.sub continuous_const
    exact ((slope_continuous r).comp hu).smul continuous_const
  have hF (y : Coord) : HasFDerivAt F (cov (A y)) y := by
    have hu : HasFDerivAt u (cov (basis i)) y := (cov (basis i)).hasFDerivAt.sub_const _
    rw [show cov (A y) = slope r (u y) • cov (basis i) by
      ext z
      simp [A, cov_apply, smul_dotProduct]]
    exact ((scaledArctan_deriv hr (u y)).comp_hasFDerivAt y hu).sub_const _
  have hw := ((hcomp d v K hd hK hv F A (sub_self _) hA hF).2 j).2
  simp only [F, A, u, basis, cov_apply, single_dotProduct, one_mul,
    Matrix.mulVec_smul, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply,
    Pi.smul_apply, smul_eq_mul, sub_sub_sub_cancel_right, sub_self] at hw
  simpa [scaledArctan] using hw

private theorem level_weak {u g : Space → ℝ} {j : Fin 3}
    (hu : MemLp u 2) (hg : MemLp g 2)
    (hw : ∀ r : ℝ, 0 < r → WeakPartial (fun x => scaledArctan r (u x))
      (fun x => slope r (u x) * g x) j) :
    WeakPartial (fun _ => 0) ({x | u x = 0}.indicator g) j := by
  intro φ hφ hs
  let δ := fun x => fderiv ℝ φ x (axisVector j)
  have hδ : MemLp δ 2 := ((hφ.continuous_fderiv (by simp)).clm_apply
    continuous_const).memLp_of_hasCompactSupport (hs.fderiv_apply ℝ _)
  let H := fun r x => scaledArctan r (u x) * δ x + slope r (u x) * (g x * φ x)
  have hφ' : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hs
  have hi := hg.integrable_mul hφ'
  have hlim : Tendsto (fun r => ∫ x, H r x) atTop
      (𝓝 (∫ x, {x | u x = 0}.indicator g x * φ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖u x * δ x‖ + ‖g x * φ x‖) ?_ ?_
      ((hu.integrable_mul hδ).norm.add hi.norm) ?_
    · filter_upwards with r
      have ht : Continuous (scaledArctan r) := by unfold scaledArctan; fun_prop
      have hd := slope_continuous r
      exact ((ht.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
        hδ.aestronglyMeasurable).add
        ((hd.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul hi.aestronglyMeasurable)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact Eventually.of_forall fun x => scaledArctan_bound hr (u x) (δ x) (g x * φ x)
    · filter_upwards with x
      by_cases h : u x = 0
      · simp [H, h, scaledArctan, slope, Set.indicator]
      · rw [indicator_of_notMem (show x ∉ {x | u x = 0} from h)]
        simpa only [zero_mul, zero_add] using
          ((scaledArctan_limit (u x)).mul_const (δ x)).add
            ((slope_limit h).mul_const (g x * φ x))
  simp only [zero_mul, zero_add]
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simpa only [H, δ, mul_assoc] using (hw r hr φ hφ hs).symm

/-- The lab gradient vanishes almost everywhere on the entire far-field
level set, even where that set has no interior. -/
theorem gradient_zero_of_eq (hcomp : CompactComposition) (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v) :
    ∀ᵐ x, d.n x = v → d.G x = 0 := by
  have h (i j : Fin 3) : ∀ᵐ x, d.n x i = v i → d.G x i j = 0 := by
    let s := {x | d.n x i - v i = 0}
    have hm : NullMeasurableSet s volume :=
      (hd.value i).aestronglyMeasurable.nullMeasurableSet_eq_fun aestronglyMeasurable_const
    have hw := level_weak (hd.value i) (hd.grad i j)
      (fun _ hr => scaledArctan_weak hcomp hd hK hv i j hr)
    have hz := hw.zero (((hd.grad i j).indicator hm).locallyIntegrable (by norm_num))
      isOpen_univ (Eventually.of_forall fun _ _ => rfl)
    filter_upwards [hz] with x hx he
    have hxs : x ∈ s := sub_eq_zero.mpr he
    exact (indicator_of_mem hxs (fun x => d.G x i j)).symm.trans (hx (mem_univ x))
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx he
  exact Matrix.ext fun i j => hx i j (congrFun he i)

end Nematic.CompactSystem
