-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.LocalFlux

/-!
# Localization of a flux pairing at isolated charges

At each charge `a`, split the test into its part away from `a`, a multiple of a
shrinking unit bump, and a remainder. The factor `φ x - φ a` in the remainder
gives a uniform derivative bound, so its pairing tends to zero by dominated
convergence. Induction on the allowed charges then gives the full pairing.
-/

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff NNReal
namespace Nematic.LocalFlux

variable {J : Space → Space} {φ ψ : Space → ℝ} {a x : Space}

private theorem pairing_integrable (hJ : Integrable J) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun x => fderiv ℝ φ x (J x)) := by
  have hd := hφ.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hd
  refine (hJ.norm.const_mul C).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact Continuous.comp_aestronglyMeasurable₂
      (g := fun (L : Space →L[ℝ] ℝ) (v : Space) => L v)
      (continuous_fst.clm_apply continuous_snd) hd.aestronglyMeasurable hJ.aestronglyMeasurable
  · exact ((fderiv ℝ φ x).le_opNorm (J x)).trans
      (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

private theorem pairing_sub (hJ : Integrable J)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    pairing J (φ - ψ) = pairing J φ - pairing J ψ := by
  unfold pairing
  rw [← integral_sub (pairing_integrable hJ hφ hcφ) (pairing_integrable hJ hψ hcψ)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [fderiv_sub (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
  rfl

private theorem pairing_smul (J : Space → Space) (c : ℝ) (φ : Space → ℝ) :
    pairing J (c • φ) = c * pairing J φ := by
  unfold pairing
  rw [fderiv_const_smul_field, ← integral_const_mul]
  rfl

/-! The positive parameter is the inverse length scale. -/

private def profile : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩

private def cutoff (a : Space) (t : ℝ) : Space → ℝ :=
  profile ∘ fun x => t • (x - a)

private theorem cutoff_smooth (a : Space) (t : ℝ) : ContDiff ℝ ∞ (cutoff a t) :=
  profile.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul t)

private theorem cutoff_one (a : Space) (t : ℝ) :
    ∀ᶠ x in 𝓝 a, cutoff a t x = 1 := by
  have h : Tendsto (fun x => t • (x - a)) (𝓝 a) (𝓝 (0 : Space)) := by
    simpa using (show Continuous (fun x : Space => t • (x - a)) by fun_prop).tendsto a
  exact h.eventually profile.eventuallyEq_one

private theorem cutoff_radius {t : ℝ} (hx : x ∈ tsupport (cutoff a t)) :
    ‖t‖ * ‖x - a‖ ≤ 2 := by
  have h : t • (x - a) ∈ tsupport profile :=
    tsupport_comp_subset_preimage profile
      (show Continuous (fun y : Space => t • (y - a)) by fun_prop) hx
  rw [profile.tsupport_eq, Metric.mem_closedBall, dist_zero_right, norm_smul] at h
  exact h

private theorem cutoff_compact (a : Space) {t : ℝ} (ht : 0 < t) :
    HasCompactSupport (cutoff a t) := by
  refine (isCompact_closedBall a (2 / ‖t‖)).of_isClosed_subset (isClosed_tsupport _) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ (norm_pos_iff.mpr ht.ne'), mul_comm]
  exact cutoff_radius hx

private theorem cutoff_away (hx : x ≠ a) :
    ∀ᶠ t in atTop, x ∉ tsupport (cutoff a t) := by
  have hp : 0 < ‖x - a‖ := norm_sub_pos_iff.mpr hx
  filter_upwards [eventually_gt_atTop (2 / ‖x - a‖)] with t ht
  exact fun h => (not_lt_of_ge (cutoff_radius h))
    ((div_lt_iff₀ hp).mp (ht.trans_le (Real.le_norm_self t)))

/-- The part of the local test left after taking out its value at the center. -/
private def remainder (φ : Space → ℝ) (a : Space) (t : ℝ) : Space → ℝ :=
  (fun x => φ x - φ a) * cutoff a t

private theorem remainder_outside (φ : Space → ℝ) {t : ℝ}
    (hx : x ∉ tsupport (cutoff a t)) : fderiv ℝ (remainder φ a t) x = 0 :=
  fderiv_of_notMem_tsupport ℝ fun h =>
    hx (tsupport_mul_subset_right (f := fun y => φ y - φ a) (g := cutoff a t) h)

/-- On the support, the factor ‖x - a‖ from the test absorbs the derivative scale ‖t‖. -/
private theorem remainder_bound (hφ : ContDiff ℝ ∞ φ)
    {K L : ℝ≥0} (hK : LipschitzWith K φ) (hL : LipschitzWith L profile)
    (a x : Space) (t : ℝ) :
    ‖fderiv ℝ (remainder φ a t) x‖ ≤ K * (L : ℝ) * 2 + (K : ℝ) := by
  by_cases hx : x ∈ tsupport (cutoff a t)
  · have hscale : LipschitzWith ‖t‖₊ (fun y : Space => t • (y - a)) := by
      refine lipschitzWith_iff_norm_sub_le.mpr fun y z => ?_
      simp [← smul_sub, norm_smul]
    have hdχ : ‖fderiv ℝ (cutoff a t) x‖ ≤ (L : ℝ) * ‖t‖ :=
      norm_fderiv_le_of_lipschitz ℝ (hL.comp hscale)
    have hχ : ‖cutoff a t x‖ ≤ 1 := by
      unfold cutoff
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg profile.nonneg]
      exact profile.le_one
    unfold remainder
    rw [fderiv_mul ((hφ.sub contDiff_const).differentiable (by simp) x)
      ((cutoff_smooth a t).differentiable (by simp) x), fderiv_sub_const]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    apply add_le_add
    · calc
        _ ≤ ((K : ℝ) * ‖x - a‖) * ((L : ℝ) * ‖t‖) :=
          mul_le_mul (hK.norm_sub_le x a) hdχ (norm_nonneg _) (by positivity)
        _ = (K : ℝ) * L * (‖t‖ * ‖x - a‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (cutoff_radius hx) (by positivity)
    · exact (mul_le_mul hχ (norm_fderiv_le_of_lipschitz ℝ hK)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [remainder_outside φ hx, norm_zero]
    positivity

/-- The localized remainder has pairing tending to zero for every integrable flux.
Away from the center the derivative is eventually zero, and the center is a null set. -/
private theorem remainder_tendsto (hJ : Integrable J) (hφ : ContDiff ℝ ∞ φ)
    (hcφ : HasCompactSupport φ) (a : Space) :
    Tendsto (fun t => pairing J (remainder φ a t)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcφ hφ (by simp)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport profile.hasCompactSupport
    (show ContDiff ℝ ∞ profile from profile.contDiff) (by simp)
  let C : ℝ := K * (L : ℝ) * 2 + (K : ℝ)
  have h0 : (0 : ℝ) = ∫ _ : Space, (0 : ℝ) := by simp
  unfold pairing
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => C * ‖J x‖)
    ?_ ?_ (hJ.norm.const_mul C) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hs : ContDiff ℝ ∞ (remainder φ a t) :=
      (hφ.sub contDiff_const).mul (cutoff_smooth a t)
    have hc : HasCompactSupport (remainder φ a t) := (cutoff_compact a ht).mul_left
    exact (pairing_integrable hJ hs hc).aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall fun x =>
      ((fderiv ℝ (remainder φ a t) x).le_opNorm (J x)).trans
        (mul_le_mul_of_nonneg_right (remainder_bound hφ hK hL a x t) (norm_nonneg _))
  · filter_upwards [volume.ae_ne a] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_away hx] with t ht
    simp [remainder_outside φ ht]

/-- Removing a small neighborhood of a point of mass `w` costs exactly
`φ a * w` in the limit. -/
private theorem remove_point (hJ : Integrable J) (hφ : ContDiff ℝ ∞ φ)
    (hcφ : HasCompactSupport φ) {w b : ℝ}
    (h : ∀ᶠ t in atTop, pairing J (cutoff a t) = w ∧
      pairing J (φ - φ * cutoff a t) = b) :
    pairing J φ = b + φ a * w := by
  have hl : Tendsto (fun t => pairing J (remainder φ a t)) atTop
      (𝓝 (pairing J φ - b - φ a * w)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with t ht hpos
    have hχ := cutoff_smooth a t
    have hcχ := cutoff_compact a hpos
    have hs : ContDiff ℝ ∞ (φ * cutoff a t) := hφ.mul hχ
    have hc : HasCompactSupport (φ * cutoff a t) := hcφ.mul_right
    have hsc : ContDiff ℝ ∞ (φ a • cutoff a t) := hχ.const_smul (φ a)
    have hcc : HasCompactSupport (φ a • cutoff a t) :=
      hcχ.comp_left (g := fun u => φ a * u) (mul_zero _)
    have he : remainder φ a t = φ * cutoff a t - φ a • cutoff a t := by
      funext x
      exact sub_mul (φ x) (φ a) (cutoff a t x)
    rw [he, pairing_sub hJ hs hc hsc hcc, pairing_smul, ht.1,
      ← ht.2, pairing_sub hJ hφ hcφ hs hc, sub_sub_cancel]
  have hz := tendsto_nhds_unique hl (remainder_tendsto hJ hφ hcφ a)
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hz)

/-- An integrable flux whose distributional pairing is supported at finitely
many distinct charges is determined by its values on their local unit tests. -/
theorem isolated : Isolated := by
  intro J c hJ hinj hzero hmass
  -- Allow the test to meet only those charges indexed by s.
  have aux : ∀ (s : Finset (Fin c.size)) (φ : Space → ℝ), ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ j, j ∉ s → c.a j ∉ tsupport φ) →
      pairing J φ = -(4 * π) * ∑ j ∈ s, (c.d j : ℝ) * φ (c.a j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro φ hφ hcφ hout
      rw [hzero φ hφ hcφ (fun j => hout j (Finset.notMem_empty j))]
      simp
    | @insert i s hi ih =>
      intro φ hφ hcφ hout
      have hsep : ∀ᶠ t in atTop, ∀ j, j ≠ i → c.a j ∉ tsupport (cutoff (c.a i) t) := by
        refine eventually_all.mpr fun j => ?_
        by_cases hji : j = i
        · simp [hji]
        · exact (cutoff_away (hinj.ne hji)).mono fun _ ht _ => ht
      rw [Finset.sum_insert hi]
      calc
        pairing J φ = -(4 * π) * (∑ j ∈ s, (c.d j : ℝ) * φ (c.a j)) +
            φ (c.a i) * (-(4 * π) * (c.d i : ℝ)) := by
          apply remove_point hJ hφ hcφ
          filter_upwards [hsep, eventually_gt_atTop (0 : ℝ)] with t ht hpos
          have hs := cutoff_smooth (c.a i) t
          refine ⟨hmass i _ hs (cutoff_compact _ hpos) (cutoff_one _ _) ht, ?_⟩
          have haway : ∀ j, j ∉ s → c.a j ∉ tsupport (φ - φ * cutoff (c.a i) t) := by
            intro j hj
            apply notMem_tsupport_iff_eventuallyEq.mpr
            by_cases hji : j = i
            · subst j
              filter_upwards [cutoff_one (c.a i) t] with y hy
              simp [hy]
            · have hj' := hout j (by simp [hji, hj])
              filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hj'] with y hy
              simp [hy]
          rw [ih (φ - φ * cutoff (c.a i) t) (hφ.sub (hφ.mul hs)) (hcφ.sub hcφ.mul_right) haway]
          refine congrArg (fun z : ℝ => -(4 * π) * z) (Finset.sum_congr rfl ?_)
          intro j hj
          have hji : j ≠ i := fun he => hi (he ▸ hj)
          simp [image_eq_zero_of_notMem_tsupport (ht j hji)]
        _ = _ := by ring
  intro φ hφ hcφ
  exact aux Finset.univ φ hφ hcφ (by simp)

end Nematic.LocalFlux
