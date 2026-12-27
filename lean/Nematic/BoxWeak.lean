-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Frank

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff ENNReal

namespace Nematic.Box

/-! Remark 1. We use the zero-extension definition of the strong Dirichlet
condition. This lets both domains use their actual Lebesgue measures, without
having to choose a surface measure or normals at the edges of a box. -/

/-! Extend weak integration by parts to nonsmooth tests. Pairing two L²
functions after a translation gives a continuous function of the shift.
Its integrals against all smooth tests are computable by convolution, so
we can recover its value at zero without choosing an approximating sequence. -/

local instance : IsFiniteMeasure (volume.restrict ball) :=
  isFiniteMeasure_restrict.mpr measure_ball_ne_top

theorem measurable_ball : MeasurableSet ball := measurableSet_ball

abbrev Square (f : Space → ℝ) := MemLp f 2 (volume.restrict ball)

variable {a b f φ : Space → ℝ} {g : Space → Coord} {c : ℝ}

theorem ext_int (hf : Square f) : Integrable (ball.indicator f) :=
  (integrable_indicator_iff measurableSet_ball).mpr (hf.integrable (by norm_num))

def corr (a b : Space → ℝ) (t : Space) :=
  ∫ x, ball.indicator a x * ball.indicator b (x - t)

theorem corr_continuous (ha : Square a) (hb : Square b) : Continuous (corr a b) := by
  have H₁ := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr ha
  have H₂ := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hb
  let S : Space → C(Space, Space) := fun t => ⟨fun x => x - t, by fun_prop⟩
  have hs : Continuous S := ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous (fun p : Space × Space => p.2 - p.1) by fun_prop)
  have hp (t : Space) : MeasurePreserving (S t) volume volume :=
    measurePreserving_sub_right volume t
  let A := H₁.toLp _
  let B := H₂.toLp _
  have hc := (continuous_const (y := A)).inner (𝕜 := ℝ)
    ((continuous_const (y := B)).compMeasurePreservingLp hs hp (by norm_num))
  refine hc.congr ?_
  intro t
  rw [L2.inner_def, corr]
  apply integral_congr_ae
  have hh := (Lp.coeFn_compMeasurePreserving B (hp t)).trans
    ((hp t).quasiMeasurePreserving.ae_eq_comp H₂.coeFn_toLp)
  filter_upwards [H₁.coeFn_toLp, hh] with x hx hy
  exact (Real.inner_apply _ _).trans (congrArg₂ (· * ·) hx hy)

theorem corr_zero (a b : Space → ℝ) : corr a b 0 = ∫ x in ball, a x * b x := by
  rw [corr, ← integral_indicator measurable_ball]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ ball <;> simp [hx]

def smooth (b φ : Space → ℝ) :=
  convolution (ball.indicator b) φ (ContinuousLinearMap.mul ℝ ℝ) volume

theorem corr_test (ha : Square a) (hb : Square b)
    (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    (∫ t, φ t * corr a b t) = ∫ x in ball, a x * smooth b φ x := by
  have hs : MeasurePreserving (fun p : Space × Space => (p.1,p.1 - p.2))
      (volume.prod volume) (volume.prod volume) := by
    have h := ((MeasurePreserving.id (volume : Measure Space)).prod
      (Measure.measurePreserving_neg (volume : Measure Space))).comp
      (measurePreserving_prod_sub volume volume)
    simpa [Function.comp_def, Prod.map, neg_sub] using h
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hφ
  have hi : Integrable (Function.uncurry fun x t =>
      φ t * (ball.indicator a x * ball.indicator b (x-t))) (volume.prod volume) :=
    (hs.integrable_comp_of_integrable ((ext_int ha).mul_prod (ext_int hb))).bdd_mul
      (hφ.comp continuous_snd).aestronglyMeasurable (Eventually.of_forall fun _ => hC _)
  simp only [corr, ← integral_const_mul]
  rw [← integral_integral_swap hi, ← integral_indicator measurable_ball]
  apply integral_congr_ae
  filter_upwards with x
  rw [indicator_mul_left ball a (smooth b φ), smooth, convolution_def, ← integral_const_mul,
    ← integral_sub_left_eq_self _ volume x]
  apply integral_congr_ae
  filter_upwards with y
  change φ (x-y) * (ball.indicator a x * ball.indicator b (x-(x-y))) =
    ball.indicator a x * (ball.indicator b y * φ (x-y))
  rw [sub_sub_cancel]
  ring

abbrev basis (i : Fin 3) := EuclideanSpace.single i (1 : ℝ)
def diff (φ : Space → ℝ) (i : Fin 3) (x : Space) := fderiv ℝ φ x (basis i)

theorem smooth_apply (b φ : Space → ℝ) (x : Space) :
    smooth b φ x = ∫ y in ball, b y * φ (x-y) := by
  rw [smooth, convolution_def, ← integral_indicator measurable_ball]
  apply integral_congr_ae
  filter_upwards with y
  exact (indicator_mul_left ball b (fun z => φ (x-z))).symm

theorem smooth_test (hb : Square b) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ContDiff ℝ ∞ (smooth b φ) ∧ HasCompactSupport (smooth b φ) := by
  have hh : HasCompactSupport (ball.indicator b) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 1)
    intro x hx
    apply Metric.ball_subset_closedBall
    by_contra h
    exact hx (indicator_of_notMem (show x ∉ ball from h) _)
  exact ⟨hk.contDiff_convolution_right _ (ext_int hb).locallyIntegrable hφ, hh.convolution _ hk⟩

theorem square_on_ball (h : Continuous φ) : Square φ := by
  apply (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
  exact (((h.pow 2).continuousOn).integrableOn_compact
    (isCompact_closedBall (0 : Space) 1)).mono_set Metric.ball_subset_closedBall

def offset (f : Space → ℝ) (c : ℝ) (x : Space) := f x - c

theorem offset_sq (hf : Dirichlet ball f g c) : Square (offset f c) :=
  hf.1.sub (memLp_const _)

theorem smooth_diff (hf : Dirichlet ball f g c)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (i : Fin 3) :
    diff (smooth (offset f c) φ) i = smooth (fun y => g y i) φ := by
  funext x
  let L := ContinuousLinearMap.mul ℝ ℝ
  have h0 := (ext_int (offset_sq hf)).locallyIntegrable
  have he := (hk.hasFDerivAt_convolution_right L h0 (hφ.of_le (by simp)) x).fderiv
  have hint := (hk.fderiv ℝ).convolutionExists_right (L.precompR Space) h0
    (hφ.continuous_fderiv (by simp)) x
  rw [diff, smooth_apply, smooth, he, convolution_def, ContinuousLinearMap.integral_apply hint]
  let ψ := fun y => φ (x-y)
  have hc : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.sub contDiff_id)
  have hd (y : Space) : fderiv ℝ ψ y (basis i) = -diff φ i (x-y) := by
    have ht := ((hφ.differentiable (by simp) (x-y)).hasFDerivAt).comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
    change fderiv ℝ (φ ∘ (fun z => x-z)) y (basis i) = _
    rw [ht.fderiv]
    simp [diff]
  have h := hf.2.2 ψ hc (hk.comp_homeomorph (Homeomorph.subLeft x)) i
  have hi : IntegrableOn (fun y => (f y-c) * fderiv ℝ ψ y (basis i)) ball :=
    (offset_sq hf).integrable_mul
      (square_on_ball ((hc.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hj : IntegrableOn (fun y => g y i * ψ y) ball :=
    (hf.2.1 i).integrable_mul (square_on_ball hc.continuous)
  change (∫ y in ball, (f y - c) * fderiv ℝ ψ y (basis i) + g y i * ψ y) = 0 at h
  rw [integral_add hi hj, add_eq_zero_iff_neg_eq] at h
  change _ = ∫ y in ball, g y i * ψ y
  rw [← h, ← integral_neg, ← integral_indicator measurable_ball]
  apply integral_congr_ae
  filter_upwards with y
  change ball.indicator (offset f c) y * diff φ i (x-y) = _
  by_cases hy : y ∈ ball <;> simp [hy, offset, hd]

/-- A linear identity involving two first derivatives extends from test
functions to a zero-extended H¹ function. -/
theorem extend_test {q : Space → ℝ}
    (ha : Square a) (hb : Square b) (hq : Square q) (i j : Fin 3)
    (h : ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x in ball, a x * ψ x) + (∫ x in ball, b x * diff ψ i x) =
        (∫ x in ball, q x * diff ψ j x))
    (hf : Dirichlet ball f g c) :
    (∫ x in ball, a x * (f x - c)) + (∫ x in ball, b x * g x i) =
      (∫ x in ball, q x * g x j) := by
  let A := corr a (offset f c)
  let B := corr b (fun x => g x i)
  let Q := corr q (fun x => g x j)
  have hA := corr_continuous ha (offset_sq hf)
  have hB := corr_continuous hb (hf.2.1 i)
  have hQ := corr_continuous hq (hf.2.1 j)
  have hu : Continuous (fun t => A t + B t - Q t) := (hA.add hB).sub hQ
  have he : (fun t => A t + B t - Q t) = (fun _ => 0) := by
    apply (hu.ae_eq_iff_eq volume continuous_const).mp
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hu.locallyIntegrable
    intro φ hφ hk
    have hi {F : Space → ℝ} (hF : Continuous F) : Integrable (fun t => φ t * F t) :=
      (hφ.continuous.mul hF).integrable_of_hasCompactSupport hk.mul_right
    have hAB : Integrable (fun t => φ t * A t + φ t * B t) := (hi hA).add (hi hB)
    simp only [smul_eq_mul, mul_sub, mul_add]
    rw [integral_sub hAB (hi hQ), integral_add (hi hA) (hi hB), sub_eq_zero]
    rw [corr_test ha (offset_sq hf) hφ.continuous hk,
      corr_test hb (hf.2.1 i) hφ.continuous hk, corr_test hq (hf.2.1 j) hφ.continuous hk,
      ← smooth_diff hf hφ hk i, ← smooth_diff hf hφ hk j]
    exact h _ (smooth_test (offset_sq hf) hφ hk).1 (smooth_test (offset_sq hf) hφ hk).2
  simpa only [A, B, Q, corr_zero, offset, sub_eq_zero] using congrFun he 0

theorem diff_smooth (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) : ContDiff ℝ ∞ (diff φ i) :=
  (hφ.fderiv_right (by simp)).clm_apply contDiff_const

theorem diff_support (hk : HasCompactSupport φ) (i : Fin 3) : HasCompactSupport (diff φ i) :=
  (hk.fderiv ℝ).comp_left (g := fun T : Space →L[ℝ] ℝ => T (basis i)) rfl

theorem diff_comm (hφ : ContDiff ℝ ∞ φ) (i j : Fin 3) :
    diff (diff φ i) j = diff (diff φ j) i := by
  funext x
  have h : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have he (k l : Fin 3) :
      diff (diff φ k) l x = fderiv ℝ (fderiv ℝ φ) x (basis l) (basis k) := by
    have hd := (h.differentiable (by simp) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) (basis k) x)
    unfold diff
    rw [hd.fderiv]
    simp
  rw [he, he]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem ibp (hf : Dirichlet ball f g c) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (i : Fin 3) :
    (∫ x in ball, g x i * φ x) = -(∫ x in ball, (f x - c) * diff φ i x) := by
  have h : (∫ x in ball, (f x - c) * diff φ i x + g x i * φ x) = 0 := hf.2.2 φ hφ hk i
  rw [integral_add] at h
  · linarith only [h]
  · exact (offset_sq hf).integrable_mul (square_on_ball (diff_smooth hφ i).continuous)
  · exact (hf.2.1 i).integrable_mul (square_on_ball hφ.continuous)

/-- Mixed gradient pairing. Approximation is needed on only one side. -/
theorem mixed_ibp {k : Space → ℝ} {l : Space → Coord} {b : ℝ}
    (hf : Dirichlet ball f g c) (hk : Dirichlet ball k l b) (i j : Fin 3) :
    (∫ x in ball, g x i * l x j) = (∫ x in ball, g x j * l x i) := by
  have h := extend_test (a := fun _ => 0) (square_on_ball continuous_const)
    (hf.2.1 i) (hf.2.1 j) j i (by
      intro ψ hψ hs
      simp only [zero_mul, integral_zero, zero_add]
      rw [ibp hf (diff_smooth hψ j) (diff_support hs j) i,
        ibp hf (diff_smooth hψ i) (diff_support hs i) j, diff_comm hψ j i]) hk
  simpa using h

theorem square_mul_bounded {u : Space → ℝ} {C : ℝ} (hf : Square f)
    (hu : Square u) (h : ∀ x, |u x| ≤ C) : Square (fun x => f x * u x) := by
  apply hf.of_le_mul (c := C) (hf.aestronglyMeasurable.mul hu.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply, norm_mul, mul_comm, Real.norm_eq_abs (u x)]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

theorem square_mul_test (hf : Square f) (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) : Square (fun x => f x * φ x) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hφ.continuous
  exact square_mul_bounded hf (square_on_ball hφ.continuous) (C := C) fun x =>
    by simpa [Real.norm_eq_abs] using hC x

theorem diff_mul {ψ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (x : Space) (i : Fin 3) :
    diff (φ * ψ) i x = φ x * diff ψ i x + ψ x * diff φ i x := by
  unfold diff
  rw [((hφ.differentiable (by simp) x).hasFDerivAt.mul
    (hψ.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp [smul_eq_mul]

/-- Leibniz rule, retaining zero boundary values of the first factor. -/
theorem mul_dirichlet {k : Space → ℝ} {l : Space → Coord} {b : ℝ}
    (hf : Dirichlet ball f g 0) (hk : Dirichlet ball k l b)
    (hf' : ∀ x, |f x| ≤ 1) (hk' : ∀ x, |k x| ≤ 1) :
    Dirichlet ball (fun x => f x * k x)
      (fun x i => g x i * k x + l x i * f x) 0 := by
  refine ⟨square_mul_bounded hf.1 hk.1 hk', fun i =>
    (square_mul_bounded (hf.2.1 i) hk.1 hk').add (square_mul_bounded (hk.2.1 i) hf.1 hf'), ?_⟩
  intro φ hφ hs i
  let A := fun x => f x * diff φ i x + g x i * φ x
  let B := fun x => f x * φ x
  have ha : Square A := (square_mul_test hf.1 (diff_smooth hφ i) (diff_support hs i)).add
    (square_mul_test (hf.2.1 i) hφ hs)
  have hb : Square B := square_mul_test hf.1 hφ hs
  have h0 : (∫ x in ball, A x) = 0 := by
    simpa only [A, diff, basis, sub_zero] using hf.2.2 φ hφ hs i
  have hh (ψ : Space → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) :
      (∫ x in ball, A x * ψ x) + (∫ x in ball, B x * diff ψ i x) =
        (∫ x in ball, (0 : ℝ) * diff ψ i x) := by
    rw [← integral_add]
    · simp only [zero_mul, integral_zero]
      refine Eq.trans ?_ (hf.2.2 (φ * ψ) (hφ.mul hψ) hs.mul_right i)
      apply integral_congr_ae
      filter_upwards with x
      change A x * ψ x + B x * diff ψ i x =
        (f x - 0) * diff (φ * ψ) i x + g x i * (φ * ψ) x
      rw [diff_mul hφ hψ, Pi.mul_apply]
      unfold A B
      ring
    · exact (square_mul_test ha hψ hψs).integrable (by norm_num)
    · exact (square_mul_test hb (diff_smooth hψ i) (diff_support hψs i)).integrable (by norm_num)
  have he := extend_test ha hb (q := fun _ => 0) (square_on_ball continuous_const) i i hh hk
  simp only [zero_mul, integral_zero] at he
  have hi : IntegrableOn (fun x => A x * (k x - b)) ball :=
    ha.integrable_mul (offset_sq hk)
  have hj : IntegrableOn (fun x => B x * l x i) ball := hb.integrable_mul (hk.2.1 i)
  have hab : IntegrableOn (fun x => A x * (k x - b) + B x * l x i) ball := hi.add hj
  calc
    _ = ∫ x in ball, A x * (k x - b) + B x * l x i + b * A x := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [A, B, diff, basis]
      ring
    _ = 0 := by
      rw [integral_add hab ((ha.integrable (by norm_num)).const_mul b),
        integral_add hi hj, he, integral_const_mul, h0, mul_zero, add_zero]

/-- Test a zero-trace function against a coordinate, with a smooth cutoff
identically one on the open ball. -/
theorem coordinate_test (hf : Dirichlet ball f g 0) (i j : Fin 3) :
    IntegrableOn (fun x => f x * (basis i) j + g x i * x j) ball ∧
    (∫ x in ball, f x * (basis i) j + g x i * x j) = 0 := by
  let χ : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
  let p : Space →L[ℝ] ℝ := PiLp.proj 2 _ j
  let ψ := fun x => χ x * p x
  have hc : ContDiff ℝ ∞ ψ := χ.contDiff.mul p.contDiff
  have hs : HasCompactSupport ψ := χ.hasCompactSupport.mul_right
  have hi : IntegrableOn (fun x => f x * diff ψ i x + g x i * ψ x) ball :=
    ((square_mul_test hf.1 (diff_smooth hc i) (diff_support hs i)).integrable
      (by norm_num)).add ((square_mul_test (hf.2.1 i) hc hs).integrable (by norm_num))
  have he : (fun x => f x * diff ψ i x + g x i * ψ x) =ᵐ[volume.restrict ball]
      (fun x => f x * (basis i) j + g x i * x j) := by
    filter_upwards [ae_restrict_mem measurable_ball] with x hx
    have hp : ψ =ᶠ[𝓝 x] p := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact (congrArg (· * p y) (χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy))).trans
        (one_mul _)
    rw [diff, hp.fderiv_eq, p.hasFDerivAt.fderiv, hp.eq_of_nhds]
    rfl
  refine ⟨hi.congr he, (integral_congr_ae he.symm).trans ?_⟩
  simpa only [diff, basis, sub_zero] using hf.2.2 ψ hc hs i

end Nematic.Box
