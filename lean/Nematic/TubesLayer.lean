-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesInner

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

/-- A smooth positive approximation to segment distance (e.g. convolution
with a nonnegative mollifier supported in the ε/8-ball). -/
structure Distance (L δ : ℝ) where
  d : Space → ℝ
  smooth : ContDiff ℝ ∞ d
  pos : ∀ x, 0 < d x
  approx : ∀ x, |d x - distSeg L x| ≤ δ^2/8
  lip : ∀ x, ∑ i : Fin 3, (fderiv ℝ d x (EuclideanSpace.single i 1))^2 ≤ 1

structure Switch where
  ψ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ ψ
  small : ∀ x, x ≤ 1/8 → ψ x = 0
  large : ∀ x, 7/8 ≤ x → ψ x = 1
  range : ∀ x, ψ x ∈ Icc 0 1
  B : ℝ
  slope : ∀ x, |deriv ψ x| ≤ B

variable {L δ : ℝ} (M : Distance L δ) (U : Switch)

def logCoord (δ r : ℝ) := Real.log (r/δ^2)/width δ
def angle (δ α r : ℝ) := α*U.ψ (logCoord δ r)

lemma log_smooth (δ : ℝ) (hd : 0 < δ) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ ∞ (logCoord δ) r := by
  unfold logCoord
  fun_prop (disch := positivity)

lemma coord_small (hd : 0 < δ) (hu : δ < 1) {r : ℝ} (hr : 0 < r) (hr' : r ≤ δ^2) :
    logCoord δ r < 1/8 := by
  have hw := (radii hd hu).2.2
  have hl := Real.log_nonpos (show 0 ≤ r/δ^2 by positivity)
    ((div_le_one (by positivity)).mpr hr')
  exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hl hw.le) (by norm_num)

lemma coord_large (hd : 0 < δ) (hu : δ < 1) {r : ℝ} (hr : δ ≤ r) :
    7/8 < logCoord δ r := by
  have hw := (radii hd hu).2.2
  have hl := Real.log_le_log (show 0 < δ/δ^2 by positivity)
    (div_le_div_of_nonneg_right hr (sq_nonneg δ))
  rw [width_eq hd] at hl
  exact lt_of_lt_of_le (by norm_num) ((one_le_div hw).mpr hl)

lemma angle_off (hd : 0 < δ) (hu : δ < 1) (α : ℝ) {r : ℝ} (hr : 0 < r)
    (h : r ≤ δ^2 ∨ δ ≤ r) : deriv (angle U δ α) r = 0 := by
  have hc := (log_smooth δ hd hr).continuousAt
  rcases h with h|h
  · have he : angle U δ α =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [hc.eventually (gt_mem_nhds (coord_small hd hu hr h))] with x hx
      rw [angle, U.small _ hx.le, mul_zero]
    rw [he.deriv_eq, deriv_const]
  · have he : angle U δ α =ᶠ[𝓝 r] fun _ => α := by
      filter_upwards [hc.eventually (lt_mem_nhds (coord_large hd hu h))] with x hx
      rw [angle, U.large _ hx.le, mul_one]
    rw [he.deriv_eq, deriv_const]

lemma angle_deriv (hd : 0 < δ) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (angle U δ α) r = α * (deriv U.ψ (logCoord δ r) * (1/r/width δ)) := by
  have h : HasDerivAt (logCoord δ) (1/r/width δ) r := by
    convert ((((hasDerivAt_id' r).div_const (δ^2)).log (by dsimp; positivity)).div_const
      (width δ)) using 1
    <;> first | rfl | field_simp
  exact (((U.smooth.differentiable (by simp) _).hasDerivAt.comp r h).const_mul α).deriv

/-- The adapted jet along a meridian of azimuth b. The scalar angle has
Cartesian gradient v*(g₀,g₁,g₂). -/
def meridian (b θ v g₀ g₁ g₂ : ℝ) : Jet :=
  ⟨v*((g₀*Real.cos b+g₁*Real.sin b)*Real.cos θ-g₂*Real.sin θ),
    v*(-g₀*Real.sin b+g₁*Real.cos b), 0, 0,
    -v*((g₀*Real.cos b+g₁*Real.sin b)*Real.sin θ+g₂*Real.cos θ), 0⟩

lemma meridian_grad (b θ v g₀ g₁ g₂ : ℝ) :
    (meridian b θ v g₀ g₁ g₂).grad = v^2*(g₀^2+g₁^2+g₂^2) := by
  simp only [meridian, Jet.grad]
  linear_combination v^2*((g₀*Real.cos b+g₁*Real.sin b)^2+g₂^2)*Real.sin_sq_add_cos_sq θ +
    v^2*(g₀^2+g₁^2)*Real.sin_sq_add_cos_sq b

def partialD (i : Fin 3) (x : Space) := fderiv ℝ M.d x (EuclideanSpace.single i 1)
def layerJet (α b : ℝ) (x : Space) :=
  meridian b (angle U δ α (M.d x)) (deriv (angle U δ α) (M.d x))
    (partialD M 0 x) (partialD M 1 x) (partialD M 2 x)

def kernel (δ : ℝ) (r : ℝ) := 1/(r^2 * |Real.log (δ^2)|^2)
def shellWeight (L δ : ℝ) (x : Space) :=
  (Icc (lower δ) (upper δ)).indicator (kernel δ) (distSeg L x)

lemma shell_coarea (H : SteinerFormula L) (hd : 0 < δ) (hu : δ < 1) :
    Integrable (shellWeight L δ) ∧ (∫ x, shellWeight L δ x) = shell L δ := by
  obtain ⟨ha,hab,hw⟩ := radii hd hu
  have hn : Real.log (δ^2) ≠ 0 := (Real.log_neg (by positivity) (by nlinarith)).ne
  have hc : ContinuousOn (kernel δ) (Icc (lower δ) (upper δ)) := by
    intro r hr
    have hp := ha.trans_le hr.1
    unfold kernel
    fun_prop (disch := positivity)
  obtain ⟨hi,he⟩ := H _ _ _ ha hab hc
  refine ⟨hi, he.trans ?_⟩
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [kernel]
  ring

lemma shell_weight_nn (L δ : ℝ) (x : Space) : 0 ≤ shellWeight L δ x :=
  indicator_nonneg (fun _ _ => by unfold kernel; positivity) _

lemma layer_grad (hd : 0 < δ) (hu : δ < 1) (α b : ℝ) (x : Space) :
    (layerJet M U α b x).grad ≤ (4*α*U.B)^2 * shellWeight L δ x := by
  have hp := M.pos x
  have hw := (radii hd hu).2.2
  rw [layerJet, meridian_grad]
  have hs : (partialD M 0 x)^2 + (partialD M 1 x)^2 + (partialD M 2 x)^2 ≤ 1 := by
    simpa [partialD, Fin.sum_univ_succ, add_assoc] using M.lip x
  by_cases h : M.d x ≤ δ^2 ∨ δ ≤ M.d x
  · rw [angle_off U hd hu α hp h, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact mul_nonneg (sq_nonneg _) (shell_weight_nn ..)
  push Not at h
  obtain ⟨h1,h2⟩ := abs_le.mp (M.approx x)
  have hm : distSeg L x ∈ Icc (lower δ) (upper δ) := by
    unfold lower upper
    constructor <;> nlinarith [h.1,h.2]
  have hx := (radii hd hu).1.trans_le hm.1
  have hc : distSeg L x ≤ 2*M.d x := by linarith [h.1]
  have hb := U.slope (logCoord δ (M.d x))
  have hv := sq_le_sq.mpr (hb.trans (le_abs_self _))
  rw [angle_deriv U hd α hp, shellWeight, indicator_of_mem hm, kernel, sq_abs,
    Real.log_pow]
  push_cast
  rw [show Real.log δ = -width δ by simp [width]]
  apply (mul_le_of_le_one_right (sq_nonneg _) hs).trans
  have hh := mul_le_mul hv (sq_le_sq₀ hx.le (by positivity) |>.mpr hc)
    (sq_nonneg _) (sq_nonneg _)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg α)]

lemma partial_meas (i : Fin 3) : Measurable (partialD M i) := by
  have hc := M.smooth.continuous_fderiv (by simp)
  exact (hc.clm_apply continuous_const).measurable

def layerEnergy (s t k q α b : ℝ) (x : Space) :=
  (layerJet M U α b x).energy s t k q

lemma layer_meas (s t k q α b : ℝ) : Measurable (layerEnergy M U s t k q α b) := by
  have hm := M.smooth.continuous.measurable
  have hd := measurable_deriv (angle U δ α)
  have hp := partial_meas M
  have ha : Measurable (angle U δ α) := by
    have hs := U.smooth.continuous.measurable
    unfold angle logCoord
    fun_prop
  unfold layerEnergy
  simp only [layerJet, Jet.energy, Jet.det, meridian]
  fun_prop

theorem layer_integral (H : SteinerFormula L) (hd : 0 < δ) (hu : δ < 1)
    (s t k q α b : ℝ) :
    Integrable (layerEnergy M U s t k q α b) ∧
    |∫ x, layerEnergy M U s t k q α b x| ≤
      stiffness s t k q * (4*α*U.B)^2 * shell L δ := by
  obtain ⟨hi,he⟩ := shell_coarea H hd hu
  have ig := hi.const_mul (stiffness s t k q * (4*α*U.B)^2)
  have hb : ∀ x, ‖layerEnergy M U s t k q α b x‖ ≤
      stiffness s t k q * (4*α*U.B)^2 * shellWeight L δ x := by
    intro x
    rw [layerEnergy, Real.norm_eq_abs, mul_assoc (stiffness ..)]
    exact (energy_abs ..).trans (mul_le_mul_of_nonneg_left
      (layer_grad M U hd hu α b x) (stiffness_nonneg ..))
  have ii := ig.mono' (layer_meas M U s t k q α b).aestronglyMeasurable
    (Eventually.of_forall hb)
  refine ⟨ii, ?_⟩
  rw [← Real.norm_eq_abs, ← he, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono ii.norm ig hb)

end Nematic.Tubes
