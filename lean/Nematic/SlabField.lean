-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SharpnessSlab
public import Nematic.Trial

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff Interval

namespace Nematic.Sharpness.Slab

/-! Theorem 3(a), transverse profiles per unit plate area. The field level
is h = χₐ H². Coordinates 0 and 2 are the field and plate-normal directions. -/

/-- The angle t times the centered transverse cosine mode. -/
def tiltMode (d k t z : ℝ) : Coord :=
  ![Real.sin (t * mode d k z), 0, Real.cos (t * mode d k z)]

theorem tiltMode_smoothUnit (d k t : ℝ) : SmoothUnit (tiltMode d k t) := by
  constructor
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [tiltMode, mode] <;> fun_prop
  · intro z
    simp [tiltMode, Real.sin_sq_add_cos_sq]

variable {d k K W h α t : ℝ} {n : ℝ → Coord}

/-- The derivative is that of the director itself. Its squared Euclidean
length is exactly the squared derivative of the angle. -/
theorem tiltMode_elastic (d k t : ℝ) :
    elastic d (tiltMode d k t) = t^2 * cost d (mode d k) := by
  have hm : Differentiable ℝ (mode d k) := by unfold mode; fun_prop
  have he (z : ℝ) :
      (deriv (tiltMode d k t) z 0)^2 + (deriv (tiltMode d k t) z 1)^2 +
        (deriv (tiltMode d k t) z 2)^2 = t^2 * (deriv (mode d k) z)^2 := by
    let θ := t * mode d k z
    let v := t * deriv (mode d k) z
    have hp := (hm z).hasDerivAt.const_mul t
    have hv : HasDerivAt (tiltMode d k t)
        ![Real.cos θ * v, 0, -Real.sin θ * v] z := by
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · exact hp.sin
      · exact hasDerivAt_const z (0 : ℝ)
      · exact hp.cos
    rw [hv.deriv]
    change (Real.cos θ * v)^2 + (0:ℝ)^2 + (-Real.sin θ * v)^2 = _
    rw [← mul_pow t]
    change _ = v^2
    linear_combination v^2 * Real.sin_sq_add_cos_sq θ
  unfold elastic cost
  simp_rw [he, intervalIntegral.integral_const_mul]

/-- The exact wall energy is bounded by its quadratic approximation at
both plates. -/
theorem tiltMode_wall_le (d k t : ℝ) :
    wall d (tiltMode d k t) ≤ t^2 * plates (mode d k) d := by
  have hs (x : ℝ) : 1 - Real.cos (t*x)^2 ≤ t^2 * x^2 := by
    have hb : Real.sin (t*x)^2 ≤ (t*x)^2 := sq_le_sq.mpr Real.abs_sin_le_abs
    rw [mul_pow] at hb
    linarith only [hb, Real.sin_sq_add_cos_sq (t*x)]
  rw [plates, mul_add]
  exact add_le_add (hs _) (hs _)

/-- Even in the weak case the profile varies across the slab. -/
theorem tiltMode_varies (hd : 0 < d) (hk : 0 < k) (hkd : k ≤ π/d)
    (ht : t ∈ Ioo 0 (π/2)) :
    tiltMode d k t 0 0 < tiltMode d k t (d/2) 0 := by
  have hp := (le_div_iff₀ hd).mp hkd
  have hθ : k*d/2 ∈ Icc 0 π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hc : Real.cos (k*d/2) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hθ (by positivity)
  have hl := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (k*d/2)) ht.1.le
  have hu := mul_lt_of_lt_one_right ht.1 hc
  simp only [tiltMode, Matrix.cons_val_zero, mode, sub_self, mul_zero,
    Real.cos_zero, mul_one, show k * (0 - d/2) = -(k*d/2) by ring, Real.cos_neg]
  exact Real.strictMonoOn_sin ⟨by linarith [ht.2], (hu.trans ht.2).le⟩
    ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩ hu

private theorem mode_sine_limit (hd : 0 < d) (k : ℝ) :
    Tendsto (fun t => mass d (fun z => tiltMode d k t z 0) / t^2) (𝓝[>] 0)
      (𝓝 (mass d (mode d k))) := by
  have hc : Continuous (mode d k) := by unfold mode; fun_prop
  have hi : IntegrableOn (fun z => mode d k z ^ 2) (Ioc 0 d) :=
    (hc.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  simp only [mass, intervalIntegral.integral_of_le hd.le]
  exact sine_mass_limit (volume.restrict (Ioc 0 d)) (mode d k) hc.aestronglyMeasurable hi

/-- A strict scalar energy gap gives actual negative director energy
throughout a punctured right neighborhood of zero. -/
theorem tiltMode_negative (hd : 0 < d) (hw : 0 ≤ W)
    (hgap : K * cost d (mode d k) + W * plates (mode d k) d < h * mass d (mode d k)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), excess d K W h (tiltMode d k t) < 0 := by
  filter_upwards [self_mem_nhdsWithin,
    ((mode_sine_limit hd k).const_mul h).eventually (lt_mem_nhds hgap)] with t ht he
  have ht' : 0 < t := ht
  change K * cost d (mode d k) + W * plates (mode d k) d <
    h * (mass d (fun z => tiltMode d k t z 0) / t^2) at he
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)] at he
  rw [excess, tiltMode_elastic]
  have hw' := mul_le_mul_of_nonneg_left (tiltMode_wall_le d k t) hw
  linarith only [hw', he]

private theorem x_H1 (d : ℝ) (hn : SmoothUnit n) : H1 d (fun z => n z 0) := by
  have hx : ContDiff ℝ ∞ (fun z => n z 0) := contDiff_pi.mp hn.1 0
  constructor
  · apply ContDiffOn.absolutelyContinuousOnInterval
    exact (hx.of_le (by simp)).contDiffOn
  · exact ((hx.continuous_deriv (by simp)).pow 2).intervalIntegrable _ _

private theorem x_cost_le (hd : 0 < d) (hn : SmoothUnit n) :
    cost d (fun z => n z 0) ≤ elastic d n := by
  have hc (i : Fin 3) : Continuous (fun z => (deriv n z i)^2) :=
    (continuous_pi_iff.mp (hn.1.continuous_deriv (by simp)) i).pow 2
  have hi := ((hc 0).add (hc 1)).add (hc 2)
  refine intervalIntegral.integral_mono_on hd.le (x_H1 d hn).2 (hi.intervalIntegrable _ _) ?_
  intro z _
  have he := (hasDerivAt_pi.mp ((hn.1.differentiable (by simp)) z).hasDerivAt 0).deriv
  rw [he]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

private theorem x_plates_le (d : ℝ) (hn : SmoothUnit n) :
    plates (fun z => n z 0) d ≤ wall d n := by
  have he (z : ℝ) : n z 0 ^ 2 ≤ 1 - n z 2 ^ 2 := by
    linarith only [hn.2 z, sq_nonneg (n z 1)]
  exact add_le_add (he 0) (he d)

/-- Use a scalar Rayleigh lower bound on the field component. This also
covers directors whose field component has zero mass. -/
private theorem above_of_negative {r : ℝ} (hd : 0 < d) (hK : 0 < K) (hw : 0 ≤ W)
    (hn : SmoothUnit n)
    (hr : r * mass d (fun z => n z 0) ≤
      cost d (fun z => n z 0) + W/K * plates (fun z => n z 0) d)
    (he : excess d K W h n < 0) : K * r < h := by
  have hm : 0 ≤ mass d (fun z => n z 0) :=
    intervalIntegral.integral_nonneg hd.le (fun _ _ => sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_left hr hK.le
  rw [mul_add, ← mul_assoc K (W/K), mul_div_cancel₀ _ hK.ne'] at hb
  have hc := mul_le_mul_of_nonneg_left (x_cost_le hd hn) hK.le
  have hp := mul_le_mul_of_nonneg_left (x_plates_le d hn) hw
  by_contra! hh
  unfold excess at he
  linarith only [mul_le_mul_of_nonneg_right hh hm, hb, hc, hp, he]

/-- Above the Dirichlet threshold, the entire small positive branch of
tilts is clamped, nonconstant and energetically favorable. -/
theorem strong_tilt_instability (hd : 0 < d) (hh : K * π^2 / d^2 < h) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      let n := tiltMode d (π/d) t
      SmoothUnit n ∧ Clamped d n ∧ n 0 0 < n (d/2) 0 ∧ excess d K 0 h n < 0 := by
  have h0 : mode d (π/d) 0 = 0 := by
    rw [mode, show π/d * (0 - d/2) = -(π/2) by field_simp; ring,
      Real.cos_neg, Real.cos_pi_div_two]
  have h1 : mode d (π/d) d = 0 := by
    rw [mode, show π/d * (d - d/2) = π/2 by field_simp; ring, Real.cos_pi_div_two]
  have hf := mode_flux d (π/d)
  rw [h0, h1, mul_zero, mul_zero, sub_zero, sub_eq_zero] at hf
  have hg : K * cost d (mode d (π/d)) + 0 * plates (mode d (π/d)) d <
      h * mass d (mode d (π/d)) := by
    rw [zero_mul, add_zero, hf, ← mul_assoc, div_pow, ← mul_div_assoc]
    exact mul_lt_mul_of_pos_right hh (mode_mass hd _)
  filter_upwards [tiltMode_negative hd le_rfl hg, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos Real.pi_pos))]
    with t ht ht₀ htπ
  refine ⟨tiltMode_smoothUnit _ _ _, ?_,
    tiltMode_varies hd (div_pos Real.pi_pos hd) le_rfl ⟨ht₀, htπ⟩, ht⟩
  simp [Clamped, tiltMode, h0, h1]

private theorem robin_parameters (hd : 0 < d) (ha : α ∈ Ioo 0 (π/2))
    (he : α * Real.tan α = W*d/(2*K)) :
    let k := 2*α/d
    0 < k ∧ k < π/d ∧ k*d/2 = α ∧ k * Real.tan α = W/K := by
  refine ⟨div_pos (mul_pos (by norm_num) ha.1) hd,
    (div_lt_div_iff_of_pos_right hd).mpr (by linarith [ha.2]), by field_simp, ?_⟩
  calc
    2*α/d * Real.tan α = 2 * (α * Real.tan α) / d := by ring
    _ = W/K := by rw [he]; field_simp

private theorem robin_mode_cost (ha : α ∈ Ioo 0 (π/2)) (hka : k*d/2 = α)
    (hb : k * Real.tan α = W/K) :
    cost d (mode d k) + W/K * plates (mode d k) d = k^2 * mass d (mode d k) := by
  have hcos : Real.cos α ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩).ne'
  have hsin : Real.sin α * k = W/K * Real.cos α := by
    rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_eq_iff hcos] at hb
    rwa [mul_comm]
  have hf := mode_flux d k
  have h0 : k * (0 - d/2) = -α := by linarith
  have h1 : k * (d - d/2) = α := by linarith
  simp only [mode_deriv, mode, h0, h1, Real.sin_neg, Real.cos_neg, neg_neg] at hf
  simp only [plates, mode, h0, h1, Real.cos_neg]
  linear_combination hf - 2 * Real.cos α * hsin

/-- Above the Robin threshold, the wall terms in the nonlinear energy
are evaluated at the two actual traces of the tilted profile. -/
theorem weak_tilt_instability (hd : 0 < d) (hK : 0 < K) (hw : 0 < W)
    (ha : α ∈ Ioo 0 (π/2)) (he : α * Real.tan α = W*d/(2*K))
    (hh : K * (4*α^2) / d^2 < h) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      let n := tiltMode d (2*α/d) t
      SmoothUnit n ∧ n 0 0 < n (d/2) 0 ∧ excess d K W h n < 0 := by
  let k := 2*α/d
  obtain ⟨hk, hkd, hka, hb⟩ := robin_parameters hd ha he
  have hg : K * cost d (mode d k) + W * plates (mode d k) d < h * mass d (mode d k) := by
    have hf := congrArg (K * ·) (robin_mode_cost ha hka hb)
    rw [mul_add, ← mul_assoc K (W/K), mul_div_cancel₀ _ hK.ne', ← mul_assoc K (_^2)] at hf
    rw [hf, show K * (2*α/d)^2 = K * (4*α^2) / d^2 by ring]
    exact mul_lt_mul_of_pos_right hh (mode_mass hd _)
  filter_upwards [tiltMode_negative hd hw.le hg, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos Real.pi_pos))]
    with t ht ht₀ htπ
  exact ⟨tiltMode_smoothUnit _ _ _, tiltMode_varies hd hk hkd.le ⟨ht₀, htπ⟩, ht⟩

theorem strong_field_iff (hd : 0 < d) (hK : 0 < K) (h : ℝ) :
    (∃ n : ℝ → Coord, SmoothUnit n ∧ Clamped d n ∧ excess d K 0 h n < 0) ↔
      K * π^2 / d^2 < h := by
  constructor
  · rintro ⟨n, hn, hc, he⟩
    have h0 : n 0 0 = 0 := by rw [hc.1]; rfl
    have h1 : n d 0 = 0 := by rw [hc.2]; rfl
    have hb := dirichlet_bound hd (x_H1 d hn) h0 h1
    rw [mul_div_assoc, ← div_pow]
    exact above_of_negative hd hK le_rfl hn (by simpa using hb) he
  · intro hh
    obtain ⟨t, hn, hc, _, he⟩ := (strong_tilt_instability hd hh).exists
    exact ⟨tiltMode d (π/d) t, hn, hc, he⟩

theorem weak_field_iff (hd : 0 < d) (hK : 0 < K) (hw : 0 < W)
    (ha : α ∈ Ioo 0 (π/2)) (he : α * Real.tan α = W*d/(2*K)) (h : ℝ) :
    (∃ n : ℝ → Coord, SmoothUnit n ∧ excess d K W h n < 0) ↔
      K * (4*α^2) / d^2 < h := by
  constructor
  · rintro ⟨n, hn, hneg⟩
    obtain ⟨hk, hkd, hka, hb⟩ := robin_parameters hd ha he
    have hr := ground_bound hd hk hkd (x_H1 d hn)
    rw [hka, hb] at hr
    rw [show K * (4*α^2) / d^2 = K * (2*α/d)^2 by ring]
    exact above_of_negative hd hK hw.le hn hr hneg
  · intro hh
    obtain ⟨t, hn, _, hneg⟩ := (weak_tilt_instability hd hK hw ha he hh).exists
    exact ⟨tiltMode d (2*α/d) t, hn, hneg⟩

/-- Theorem 3(a) on the transverse interval. For each field level the
thresholds characterize negative excess among all smooth unit directors,
with clamped plates in the first case and two anchoring costs in the second. -/
theorem slab_field_thresholds (hd : 0 < d) (hK : 0 < K) (hw : 0 < W) :
    ∃ α ∈ Ioo 0 (π/2), α * Real.tan α = W*d/(2*K) ∧ ∀ h : ℝ,
      ((∃ n : ℝ → Coord, SmoothUnit n ∧ Clamped d n ∧ excess d K 0 h n < 0) ↔
        K * π^2 / d^2 < h) ∧
      ((∃ n : ℝ → Coord, SmoothUnit n ∧ excess d K W h n < 0) ↔
        K * (4*α^2) / d^2 < h) := by
  obtain ⟨α, ⟨ha, he⟩, _⟩ := robin_root (by positivity : 0 < W*d/(2*K))
  exact ⟨α, ha, he, fun h => ⟨strong_field_iff hd hK h, weak_field_iff hd hK hw ha he h⟩⟩

/-- Explicit witnesses for both thresholds. In each supercritical regime
all sufficiently small positive amplitudes work, and the field component
is strictly larger at the midplane than at the first plate. -/
theorem slab_field_trials (hd : 0 < d) (hK : 0 < K) (hw : 0 < W) :
    ∃ α ∈ Ioo 0 (π/2), α * Real.tan α = W*d/(2*K) ∧ ∀ h : ℝ,
      (K * π^2 / d^2 < h → ∀ᶠ t in 𝓝[>] (0:ℝ),
        let n := tiltMode d (π/d) t
        SmoothUnit n ∧ Clamped d n ∧ n 0 0 < n (d/2) 0 ∧ excess d K 0 h n < 0) ∧
      (K * (4*α^2) / d^2 < h → ∀ᶠ t in 𝓝[>] (0:ℝ),
        let n := tiltMode d (2*α/d) t
        SmoothUnit n ∧ n 0 0 < n (d/2) 0 ∧ excess d K W h n < 0) := by
  obtain ⟨α, ⟨ha, he⟩, _⟩ := robin_root (by positivity : 0 < W*d/(2*K))
  exact ⟨α, ha, he, fun _ =>
    ⟨strong_tilt_instability hd, weak_tilt_instability hd hK hw ha he⟩⟩

end Nematic.Sharpness.Slab
