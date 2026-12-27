-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.PhysicalScaleEnergy

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix ContDiff
namespace Nematic.PhysicalScale

open Global

/-! The nonconstant version of the zero-field statement in Step 3.2.
A locally integrable function with zero weak gradient pairs identically
with every translate of a given smooth test. -/

private theorem convolution_const {f : Space → ℝ} (hf : LocallyIntegrable f)
    (hw : ∀ j, WeakPartial f (fun _ => 0) j) {φ : Space → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (p : Space) :
    (∫ y, φ y * f (p-y)) = ∫ y, φ y * f (0-y) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let F := convolution f φ L volume
  have hF (x : Space) : F x = ∫ y, φ y * f (x-y) := by
    unfold F
    rw [convolution_def]
    conv_rhs => rw [← integral_sub_left_eq_self _ volume x]
    apply integral_congr_ae
    filter_upwards with y
    change f y * φ (x-y) = φ (x-y) * f (x-(x-y))
    rw [sub_sub_cancel, mul_comm]
  have hder := hk.hasFDerivAt_convolution_right L hf (hφ.of_le (by simp))
  have hz (x : Space) : fderiv ℝ F x = 0 := by
    have h (i : Fin 3) : fderiv ℝ F x (axisVector i) = 0 := by
      let ψ := fun y => φ (x-y)
      have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.sub contDiff_id)
      have he (y : Space) :
          fderiv ℝ ψ y (axisVector i) = -fderiv ℝ φ (x-y) (axisVector i) := by
        have ht := ((hφ.differentiable (by simp) (x-y)).hasFDerivAt).comp y
          ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
        change fderiv ℝ (φ ∘ (fun z => x-z)) y (axisVector i) = _
        rw [ht.fderiv]
        simp
      have hi := hw i ψ hψ (hk.comp_homeomorph (Homeomorph.subLeft x))
      simp only [he, mul_neg, zero_mul, add_zero, integral_neg, neg_eq_zero] at hi
      unfold F
      rw [(hder x).fderiv,
        convolution_precompR_apply L hf (hk.fderiv ℝ) (hφ.continuous_fderiv (by simp))]
      exact hi
    apply ContinuousLinearMap.ext
    intro v
    have eq : (fderiv ℝ F x).toLinearMap = 0 := by
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      intro i
      change fderiv ℝ F x (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0
      rw [EuclideanSpace.basisFun_apply]
      exact h i
    exact LinearMap.congr_fun eq v
  rw [← hF, ← hF]
  exact is_const_of_fderiv_eq_zero (fun x => (hder x).differentiableAt) hz p 0

variable {d : Director}

/-- Rigidity on all of space, without a global integrability assumption on n. -/
theorem Homogeneous.constant (hd : Homogeneous d) (hz : ∀ᵐ x, d.G x = 0) :
    ∃ c : Coord, ∀ᵐ x, d.n x = c := by
  have hc (i : Fin 3) : ∃ c : ℝ, ∀ᵐ x, d.n x i = c := by
    let f := fun x => d.n x i
    have hw (j : Fin 3) : WeakPartial f (fun _ => 0) j := by
      intro φ hφ hk
      refine Eq.trans (integral_congr_ae ?_) (hd.weak i j φ hφ hk)
      filter_upwards [hz] with x hx
      rw [hx]
      rfl
    have hl {u : Space → ℝ} (hm : AEStronglyMeasurable u volume)
        (hu : ∀ x, ‖u x‖ ≤ 1) : LocallyIntegrable u := by
      rw [locallyIntegrable_iff]
      intro K hK
      let : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
      exact memLp_one_iff_integrable.mp
        (MemLp.of_bound hm.restrict 1 (Eventually.of_forall hu))
    have hloc (p : Space) : LocallyIntegrable (fun y => f (p-y)) :=
      hl ((hd.value i).comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume p).quasiMeasurePreserving)
        (fun y => coord_bound d i (p-y))
    have hshift (p : Space) : ∀ᵐ y, f (p-y) = f (0-y) := by
      apply ae_eq_of_integral_contDiff_smul_eq (hloc p) (hloc 0)
      intro φ hφ hk
      exact convolution_const (hl (hd.value i) (coord_bound d i)) hw hφ hk p
    obtain ⟨g, hg, he⟩ := (hd.value i).aemeasurable
    have hpair : ∀ᵐ p : Space, ∀ᵐ y, g (p-y) = g (0-y) := by
      refine Eventually.of_forall fun p => ?_
      filter_upwards [hshift p,
        (Measure.measurePreserving_sub_left volume p).quasiMeasurePreserving.ae he,
        (Measure.measurePreserving_sub_left volume (0 : Space)).quasiMeasurePreserving.ae he]
        with y hy h1 h2
      exact h1.symm.trans (hy.trans h2)
    have hm : MeasurableSet {z : Space × Space | g (z.1 - z.2) = g (0-z.2)} :=
      measurableSet_eq_fun (hg.comp (by fun_prop)) (hg.comp (by fun_prop))
    obtain ⟨y, hy⟩ := ((Measure.ae_ae_comm hm).mp hpair).exists
    refine ⟨g (0-y), ?_⟩
    filter_upwards [he, (measurePreserving_add_right volume y).quasiMeasurePreserving.ae hy]
      with x hx hx'
    exact hx.trans (by simpa using hx')
  choose c h using hc
  exact ⟨c, (ae_all_iff.mpr h).mono fun _ hx => funext hx⟩

/-- In the presence of null cancellation the strict positivity required
in the theorem follows from nonconstancy, for positive elastic moduli. -/
theorem Homogeneous.E₂_pos (hd : Homogeneous d) {s t k : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hz : (∫ x, nullTerm (d.G x)) = 0) (hn : ¬ ∃ c : Coord, ∀ᵐ x, d.n x = c) :
    0 < E₂ d s t k := by
  let q := min s t
  have hq : 0 < q := lt_min hs ht
  have hp := kpw_pos s t k q hk hq (by change q < 2*q; linarith)
  have he := hd.elastic_integrable s t k q
  have hlow (x : Space) : 0 ≤ (d.jet x).energy s t k q :=
    (mul_nonneg (by positivity) (d.jet x).grad_nonneg).trans ((d.jet x).coercive s t k q)
  rw [← hd.energy_eq hz s t k q, Global.energy]
  refine lt_of_le_of_ne (integral_nonneg hlow) ?_
  intro hz'
  have hzero := (integral_eq_zero_iff_of_nonneg hlow he).mp hz'.symm
  apply hn
  apply hd.constant
  filter_upwards [hzero] with x hx
  have hgrad : (d.jet x).grad ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (show 0 < kpw s t k q / 2 by positivity)
    exact ((d.jet x).coercive s t k q).trans_eq hx
  rw [← (d.frame x).lab_grad] at hgrad
  change frob (d.G x) ≤ 0 at hgrad
  ext i j
  have hsq : (d.G x i j)^2 ≤ frob (d.G x) := by
    exact (Finset.single_le_sum (f := fun b => (d.G x i b)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (d.G x a b)^2)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i))
  exact sq_eq_zero_iff.mp (le_antisymm (hsq.trans hgrad) (sq_nonneg _))

end Nematic.PhysicalScale
