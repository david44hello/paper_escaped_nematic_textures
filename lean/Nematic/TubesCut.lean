-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesJet

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

/-- Inputs about the ideal ODE solution. The energy identity is supplied separately.
The angular function may be extended smoothly to negative arguments. -/
structure Profile where
  θ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ θ
  atZero : θ 0 = π
  finite : FinitePlane (radialGrad θ)
  A : ℝ
  tail : ∀ r : ℝ, 1 ≤ r → |r * θ r| ≤ A ∧ |r^2 * deriv θ r| ≤ A

structure Cutoff where
  χ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ χ
  small : ∀ x, x ≤ 1/4 → χ x = 1
  large : ∀ x, 1/2 ≤ x → χ x = 0
  bound : ∀ x, |χ x| ≤ 1
  B : ℝ
  slope : ∀ x, |x * deriv χ x| ≤ B

variable (P : Profile) (C : Cutoff) {η r : ℝ}
def cut (η : ℝ) (r : ℝ) := C.χ (η*r) * P.θ r

lemma cut_smooth (η : ℝ) : ContDiff ℝ ∞ (cut P C η) := by
  exact (C.smooth.comp (contDiff_const.mul contDiff_id)).mul P.smooth

lemma cut_zero (η : ℝ) : cut P C η 0 = π := by
  simp [cut, C.small 0 (by norm_num), P.atZero]

lemma cut_large (h : 1/2 ≤ η*r) : cut P C η r = 0 := by
  simp [cut, C.large _ h]

lemma cut_outside (h : 1/2 < η*r) : deriv (cut P C η) r = 0 := by
  have he : cut P C η =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
      (lt_mem_nhds h)] with x hx
    exact cut_large P C hx.le
  rw [he.deriv_eq, deriv_const]

lemma cut_small (h : η*r < 1/4) :
    cut P C η r = P.θ r ∧ deriv (cut P C η) r = deriv P.θ r := by
  have he : cut P C η =ᶠ[𝓝 r] P.θ := by
    filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds h)] with x hx
    change η*x < 1/4 at hx
    simp [cut, C.small _ hx.le]
  exact ⟨he.eq_of_nhds, he.deriv_eq⟩

lemma cut_deriv (η r : ℝ) :
    deriv (cut P C η) r = deriv C.χ (η*r) * η * P.θ r + C.χ (η*r)*deriv P.θ r := by
  have hd : HasDerivAt (fun x => η*x) η r := by simpa using (hasDerivAt_id' r).const_mul η
  exact (((C.smooth.differentiable (by simp) _).hasDerivAt.comp r hd).mul
    (P.smooth.differentiable (by simp) r).hasDerivAt).deriv

lemma weighted_grad {f : ℝ → ℝ} {a b : ℝ} (hr : 0 < r)
    (ha : |r*f r| ≤ a) (hb : |r^2*deriv f r| ≤ b) :
    r^4 * radialGrad f r ≤ b^2+a^2 := by
  have hs : |r * Real.sin (f r)| ≤ a := by
    rw [abs_mul] at ha ⊢
    exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg r)).trans ha
  rw [show r^4 * radialGrad f r = (r^2*deriv f r)^2 + (r*Real.sin (f r))^2 by
    unfold radialGrad; field_simp]
  exact add_le_add (sq_le_sq.mpr (hb.trans (le_abs_self _)))
    (sq_le_sq.mpr (hs.trans (le_abs_self _)))

def tailConst := (C.B*P.A+P.A)^2 + P.A^2 + (P.A^2+P.A^2)

lemma cut_tail (η : ℝ) (hr : 1 ≤ r) :
    r^4 * (radialGrad (cut P C η) r + radialGrad P.θ r) ≤ tailConst P C := by
  obtain ⟨ha,hb⟩ := P.tail r hr
  have hp := lt_of_lt_of_le zero_lt_one hr
  rw [mul_add]
  refine add_le_add (weighted_grad hp ?_ ?_) (weighted_grad hp ha hb)
  · rw [cut, mul_left_comm, abs_mul]
    exact (mul_le_mul_of_nonneg_right (C.bound _) (abs_nonneg _)).trans (by simpa using ha)
  · rw [cut_deriv, show r^2 * (deriv C.χ (η*r) * η * P.θ r + C.χ (η*r)*deriv P.θ r) =
        (η*r * deriv C.χ (η*r)) * (r*P.θ r) + C.χ (η*r) * (r^2*deriv P.θ r) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul (C.χ _)]
    exact add_le_add (mul_le_mul (C.slope _) ha (abs_nonneg _) ((abs_nonneg _).trans (C.slope 0)))
      ((mul_le_mul_of_nonneg_right (C.bound _) (abs_nonneg _)).trans (by simpa using hb))

/-- A polar tail majorant. We start it a little early to avoid any
convention concerning derivatives at the cutoff endpoints. -/
def tailWeight (η D : ℝ) : ℝ → ℝ :=
  (Ioi (1/(8*η))).indicator (fun r => 2*π*D*r^(-3:ℝ))

lemma tail_weight_integral (D : ℝ) (hη : 0 < η) :
    IntegrableOn (tailWeight η D) (Ioi 0) ∧
    (∫ r in Ioi (0:ℝ), tailWeight η D r) = 64*π*D*η^2 := by
  have hp : 0 < 1/(8*η) := by positivity
  have ht := integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) hp
  constructor
  · exact ((integrable_indicator_iff measurableSet_Ioi).mpr (ht.const_mul (2*π*D))).integrableOn
  · unfold tailWeight
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hp.le), integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hp, show (-3:ℝ)+1 = -2 by norm_num,
      Real.rpow_neg hp.le]
    norm_num
    field_simp
    ring

lemma plane_change {f g : ℝ → ℝ} {D : ℝ} (hη : 0 < η) (hη' : η < 1/8)
    (hf : Measurable f) (hg : Measurable g) (hi : FinitePlane g)
    (he : ∀ r, η*r < 1/4 → f r = g r)
    (ht : ∀ r, 1 ≤ r → r^4 * |f r - g r| ≤ D) :
    FinitePlane f ∧ |plane f - plane g| ≤ 64*π*D*η^2 := by
  obtain ⟨hw, hw'⟩ := tail_weight_integral D hη
  let F := fun r => 2*π*r*f r
  let G := fun r => 2*π*r*g r
  have hm : ∀ᵐ r ∂volume.restrict (Ioi 0), ‖F r - G r‖ ≤ tailWeight η D r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have h : 0 < r := hr
    unfold tailWeight F G
    by_cases hmem : r ∈ Ioi (1/(8*η))
    · rw [indicator_of_mem hmem, Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_pos (show 0 < 2*π*r by positivity), Real.rpow_neg h.le]
      have h1 := (div_lt_iff₀ (by positivity : 0 < 8*η)).mp hmem
      have h2 := ht r (by nlinarith)
      norm_num
      field_simp
      nlinarith
    · rw [indicator_of_notMem hmem, he r (by
        have hv := (le_div_iff₀ (by positivity : 0 < 8*η)).mp (not_lt.mp hmem)
        linarith), sub_self, norm_zero]
  have hi' : Integrable G (volume.restrict (Ioi 0)) := hi
  have hd : Integrable (fun r => F r - G r) (volume.restrict (Ioi 0)) :=
    Integrable.mono' hw (by unfold F G; exact (show Measurable _ by fun_prop).aestronglyMeasurable) hm
  have hu : Integrable F (volume.restrict (Ioi 0)) := by
    simpa only [sub_add_cancel, Pi.add_def] using hd.add hi'
  refine ⟨hu, ?_⟩
  change |(∫ r in Ioi (0:ℝ), F r) - ∫ r in Ioi (0:ℝ), G r| ≤ _
  rw [← integral_sub hu hi', ← Real.norm_eq_abs, ← hw']
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hd.norm hw hm)

theorem cut_grad (hη : 0 < η) (hη' : η < 1/8) :
    FinitePlane (radialGrad (cut P C η)) ∧
    |plane (radialGrad (cut P C η)) - plane (radialGrad P.θ)| ≤
      64*π*tailConst P C*η^2 := by
  apply plane_change hη hη' (grad_meas (cut_smooth P C η).continuous.measurable)
    (grad_meas P.smooth.continuous.measurable) P.finite
  · intro r hr
    simp only [radialGrad, (cut_small P C hr).1, (cut_small P C hr).2]
  · intro r hr
    apply le_trans _ (cut_tail P C η hr)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [abs_of_nonneg (radialGrad_nn _ _)] using
      abs_sub (radialGrad (cut P C η) r) (radialGrad P.θ r)

theorem cut_energy (s t k q β : ℝ) (hη : 0 < η) (hη' : η < 1/8) :
    FinitePlane (radialEnergy s t k q β (cut P C η)) ∧
    |plane (radialEnergy s t k q β (cut P C η)) - plane (radialEnergy s t k q β P.θ)| ≤
      64*π*(stiffness s t k q * tailConst P C)*η^2 := by
  have hm := P.smooth.continuous.measurable
  apply plane_change hη hη' (energy_meas _ _ _ _ _ (cut_smooth P C η).continuous.measurable)
    (energy_meas _ _ _ _ _ hm) (energy_finite _ _ _ _ _ hm P.finite)
  · intro r hr
    simp only [radialEnergy, (cut_small P C hr).1, (cut_small P C hr).2]
  · intro r hr
    have hc := mul_le_mul_of_nonneg_left (cut_tail P C η hr) (stiffness_nonneg s t k q)
    rw [mul_left_comm, mul_add (stiffness ..)] at hc
    exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans
      (add_le_add (radial_bound ..) (radial_bound ..))) (by positivity)).trans hc

end Nematic.Tubes
