-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.BoxWeak
public import Nematic.Inputs.Published

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Mixed
open scoped ContDiff ENNReal
open Box (Dirichlet basis diff diff_smooth diff_support diff_comm)

class Domain where
  region : Set Space
  measurable : MeasurableSet region
  bounded : Bornology.IsBounded region

section
variable [D : Domain]

local instance : IsFiniteMeasure (volume.restrict D.region) :=
  isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne

abbrev Square (f : Space → ℝ) := MemLp f 2 (volume.restrict D.region)

variable {a b f φ : Space → ℝ} {g : Space → Coord} {c : ℝ}

theorem ext_int (hf : Square f) : Integrable (D.region.indicator f) :=
  (integrable_indicator_iff D.measurable).mpr (hf.integrable (by norm_num))

def corr (a b : Space → ℝ) (t : Space) :=
  ∫ x, D.region.indicator a x * D.region.indicator b (x - t)

theorem corr_continuous (ha : Square a) (hb : Square b) : Continuous (corr a b) := by
  have H₁ := (memLp_indicator_iff_restrict D.measurable.nullMeasurableSet).mpr ha
  have H₂ := (memLp_indicator_iff_restrict D.measurable.nullMeasurableSet).mpr hb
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

theorem corr_zero (a b : Space → ℝ) : corr a b 0 = ∫ x in D.region, a x * b x := by
  rw [corr, ← integral_indicator D.measurable]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ D.region <;> simp [hx]

def smooth (b φ : Space → ℝ) :=
  convolution (D.region.indicator b) φ (ContinuousLinearMap.mul ℝ ℝ) volume

theorem corr_test (ha : Square a) (hb : Square b)
    (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    (∫ t, φ t * corr a b t) = ∫ x in D.region, a x * smooth b φ x := by
  have hs : MeasurePreserving (fun p : Space × Space => (p.1,p.1 - p.2))
      (volume.prod volume) (volume.prod volume) := by
    have h := ((MeasurePreserving.id (volume : Measure Space)).prod
      (Measure.measurePreserving_neg (volume : Measure Space))).comp
      (measurePreserving_prod_sub volume volume)
    simpa [Function.comp_def, Prod.map, neg_sub] using h
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hφ
  have hi : Integrable (Function.uncurry fun x t =>
      φ t * (D.region.indicator a x * D.region.indicator b (x-t))) (volume.prod volume) :=
    (hs.integrable_comp_of_integrable ((ext_int ha).mul_prod (ext_int hb))).bdd_mul
      (hφ.comp continuous_snd).aestronglyMeasurable (Eventually.of_forall fun _ => hC _)
  simp only [corr, ← integral_const_mul]
  rw [← integral_integral_swap hi, ← integral_indicator D.measurable]
  apply integral_congr_ae
  filter_upwards with x
  rw [indicator_mul_left D.region a (smooth b φ), smooth, convolution_def, ← integral_const_mul,
    ← integral_sub_left_eq_self _ volume x]
  apply integral_congr_ae
  filter_upwards with y
  change φ (x-y) * (D.region.indicator a x * D.region.indicator b (x-(x-y))) =
    D.region.indicator a x * (D.region.indicator b y * φ (x-y))
  rw [sub_sub_cancel]
  ring

theorem smooth_apply (b φ : Space → ℝ) (x : Space) :
    smooth b φ x = ∫ y in D.region, b y * φ (x-y) := by
  rw [smooth, convolution_def, ← integral_indicator D.measurable]
  apply integral_congr_ae
  filter_upwards with y
  exact (indicator_mul_left D.region b (fun z => φ (x-z))).symm

theorem smooth_test (hb : Square b) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ContDiff ℝ ∞ (smooth b φ) ∧ HasCompactSupport (smooth b φ) := by
  have hh : HasCompactSupport (D.region.indicator b) := by
    apply HasCompactSupport.of_support_subset_isCompact (D.bounded.isCompact_closure)
    intro x hx
    apply subset_closure
    by_contra h
    exact hx (indicator_of_notMem (show x ∉ D.region from h) _)
  exact ⟨hk.contDiff_convolution_right _ (ext_int hb).locallyIntegrable hφ, hh.convolution _ hk⟩

theorem square_on_ball (h : Continuous φ) : Square φ := by
  apply (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
  exact (((h.pow 2).continuousOn).integrableOn_compact
    (D.bounded.isCompact_closure)).mono_set subset_closure

def offset (f : Space → ℝ) (c : ℝ) (x : Space) := f x - c

theorem offset_sq (hf : Dirichlet D.region f g c) : Square (offset f c) :=
  hf.1.sub (memLp_const _)

theorem smooth_diff (hf : Dirichlet D.region f g c)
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
  have hi : IntegrableOn (fun y => (f y-c) * fderiv ℝ ψ y (basis i)) D.region :=
    (offset_sq hf).integrable_mul
      (square_on_ball ((hc.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hj : IntegrableOn (fun y => g y i * ψ y) D.region :=
    (hf.2.1 i).integrable_mul (square_on_ball hc.continuous)
  change (∫ y in D.region, (f y - c) * fderiv ℝ ψ y (basis i) + g y i * ψ y) = 0 at h
  rw [integral_add hi hj, add_eq_zero_iff_neg_eq] at h
  change _ = ∫ y in D.region, g y i * ψ y
  rw [← h, ← integral_neg, ← integral_indicator D.measurable]
  apply integral_congr_ae
  filter_upwards with y
  change D.region.indicator (offset f c) y * diff φ i (x-y) = _
  by_cases hy : y ∈ D.region <;> simp [hy, offset, hd]

/-- A linear identity involving two first derivatives extends from test
functions to a zero-extended H¹ function. -/
theorem extend_test {q : Space → ℝ}
    (ha : Square a) (hb : Square b) (hq : Square q) (i j : Fin 3)
    (h : ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x in D.region, a x * ψ x) + (∫ x in D.region, b x * diff ψ i x) =
        (∫ x in D.region, q x * diff ψ j x))
    (hf : Dirichlet D.region f g c) :
    (∫ x in D.region, a x * (f x - c)) + (∫ x in D.region, b x * g x i) =
      (∫ x in D.region, q x * g x j) := by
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

theorem ibp (hf : Dirichlet D.region f g c) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (i : Fin 3) :
    (∫ x in D.region, g x i * φ x) = -(∫ x in D.region, (f x - c) * diff φ i x) := by
  have h : (∫ x in D.region, (f x - c) * diff φ i x + g x i * φ x) = 0 := hf.2.2 φ hφ hk i
  rw [integral_add] at h
  · linarith only [h]
  · exact (offset_sq hf).integrable_mul (square_on_ball (diff_smooth hφ i).continuous)
  · exact (hf.2.1 i).integrable_mul (square_on_ball hφ.continuous)

/-- Mixed gradient pairing. Approximation is needed on only one side. -/
theorem mixed_ibp {k : Space → ℝ} {l : Space → Coord} {b : ℝ}
    (hf : Dirichlet D.region f g c) (hk : Dirichlet D.region k l b) (i j : Fin 3) :
    (∫ x in D.region, g x i * l x j) = (∫ x in D.region, g x j * l x i) := by
  have h := extend_test (a := fun _ => 0) (square_on_ball continuous_const)
    (hf.2.1 i) (hf.2.1 j) j i (by
      intro ψ hψ hs
      simp only [zero_mul, integral_zero, zero_add]
      rw [ibp hf (diff_smooth hψ j) (diff_support hs j) i,
        ibp hf (diff_smooth hψ i) (diff_support hs i) j, diff_comm hψ j i]) hk
  simpa using h

end

/-- The scalar divergence theorem, restricted to constants and ambient test functions. -/
def Constants (B : Body) := ∀ c : ℝ, (Scalar.mk (fun _ => c) (fun _ _ => 0) (fun _ => c)).H1 B

theorem dirichlet {B : Body} {u : Scalar} {v : ℝ} (hf : u.H1 B)
    (hc : (Scalar.mk (fun _ => v) (fun _ _ => 0) (fun _ => v)).H1 B)
    (ht : ∀ᵐ x ∂B.σ, u.tr x = v) :
    Dirichlet B.region u.val u.g v := by
  refine ⟨hf.1,hf.2.2.1,?_⟩
  intro φ hφ hk i
  letI : IsLocallyFiniteMeasure B.μ := by unfold Body.μ; infer_instance
  let p := fun x => fderiv ℝ φ x (basis i)
  have hp : MemLp p 2 B.μ :=
    (diff_smooth hφ i).continuous.memLp_of_hasCompactSupport (diff_support hk i)
  have hm : MemLp φ 2 B.μ := hφ.continuous.memLp_of_hasCompactSupport hk
  have i1 : Integrable (fun x => u.val x*p x + u.g x i * φ x) B.μ :=
    (memLp_one_iff_integrable.mp (hf.1.mul hp)).add
      (memLp_one_iff_integrable.mp ((hf.2.2.1 i).mul hm))
  have i2 : Integrable (fun x => v*p x + 0*φ x) B.μ := by
    simp only [zero_mul,add_zero]
    exact memLp_one_iff_integrable.mp (hc.1.mul hp)
  have h : (∫ x, u.val x*p x + u.g x i*φ x ∂B.μ) - (∫ x, v*p x + 0*φ x ∂B.μ) = 0 := by
    apply sub_eq_zero.mpr
    exact (hf.2.2.2 φ hφ hk i).trans ((integral_congr_ae
      (ht.mono fun _ hx => by simp only [hx])).trans (hc.2.2.2 φ hφ hk i).symm)
  rw [← integral_sub i1 i2] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards with x
  dsimp only [p,basis]
  ring

theorem minor_law (B : Body) (ho : MeasurableSet B.region) (hb : Bornology.IsBounded B.region)
    (hc : Constants B) : Published.ConstantTraceMinors B := by
  letI D : Domain := ⟨B.region,ho,hb⟩
  rintro f g hf hg ⟨a, ha⟩ ⟨b, hb⟩ i j
  exact mixed_ibp (dirichlet hf (hc a) ha) (dirichlet hg (hc b) hb) i j

end Mixed

end Nematic
