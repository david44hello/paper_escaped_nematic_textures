-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapePolar

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology

namespace Nematic.Escape

variable {R m b : ℝ} {twist : Bool} {u : ℝ → ℝ}

/-- The density per dr after integrating the angle. -/
def radialDensity (K₁ K₂ b q : ℝ) (twist : Bool) (u : ℝ → ℝ) (R r : ℝ) : ℝ :=
  2 * π * r * (radialJet twist u R r).energy K₁ K₂ b q

theorem radius_image (hR : 0 < R) : radius R '' univ = Ioi 0 := by
  ext r
  constructor
  · rintro ⟨s, _, rfl⟩
    exact radius_pos hR s
  · intro hr
    exact ⟨logRadius R r, mem_univ _, radius_logRadius hR hr⟩

theorem radius_image_half (hR : 0 < R) : radius R '' Iic 0 = Ioc 0 R := by
  ext r
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨radius_pos hR s, mul_le_of_le_one_right hR.le (Real.exp_le_one_iff.mpr hs)⟩
  · intro hr
    exact ⟨logRadius R r, logRadius_nonpos hR hr, radius_logRadius hR hr.1⟩

/-- Change of variables r = R exp s, including absolute integrability. -/
theorem radial_change (K₁ K₂ b q : ℝ) (twist : Bool) (hR : 0 < R)
    {D : Set ℝ} (hD : MeasurableSet D) (hu : ∀ s ∈ D, u s ∈ Ioo (-1:ℝ) 1) :
    (IntegrableOn (radialDensity K₁ K₂ b q twist u R) (radius R '' D) ↔
      IntegrableOn (integrand (if twist then K₂ else K₁) b q twist u) D) ∧
    (∫ r in radius R '' D, radialDensity K₁ K₂ b q twist u R r) =
      ∫ s in D, integrand (if twist then K₂ else K₁) b q twist u s := by
  have hd : ∀ s ∈ D, HasDerivWithinAt (radius R) (radius R s) D s :=
    fun s _ => (radius_deriv R s).hasDerivWithinAt
  have hi : InjOn (radius R) D :=
    (Function.LeftInverse.injective (logRadius_radius hR)).injOn
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul hD hd hi,
    integral_image_eq_integral_abs_deriv_smul hD hd hi]
  have he : EqOn (fun s => |radius R s| • radialDensity K₁ K₂ b q twist u R (radius R s))
      (integrand (if twist then K₂ else K₁) b q twist u) D := by
    intro s hs
    dsimp only
    rw [abs_of_pos (radius_pos hR s), smul_eq_mul, radialDensity, radialJet,
      logRadius_radius hR, integrand,
      ← jet_energy K₁ K₂ b q twist (deriv u s) (radius_pos hR s) (hu s hs)]
    ring
  exact ⟨integrableOn_congr_fun he hD, setIntegral_congr_fun hD he⟩

/-- Even for q at an endpoint, finiteness of the Dirichlet integral follows by
applying coercivity to the same jet with auxiliary constants (m,m,b,m). -/
theorem Full.integrable_dirichlet (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b) :
    Integrable (integrand 1 1 1 twist u) := by
  have hk := kpw_pos m m b m hb hm (by rw [min_self]; linarith)
  have hmeas : Measurable (integrand 1 1 1 twist u) := by
    have hu := h.continuous.measurable
    have hd := measurable_deriv u
    unfold integrand density core
    cases twist <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  refine ((h.integrable hm hb m).const_mul (kpw m m b m)⁻¹).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  have hjet (a c : ℝ) :
      integrand a c a twist u s =
        2 * π * 1^2 * (jet twist 1 (u s) (deriv u s)).energy a a c a := by
    simpa [integrand] using (jet_energy a a c a twist (deriv u s) zero_lt_one (h.mem s)).symm
  let j := jet twist 1 (u s) (deriv u s)
  rw [hjet 1 1, hjet m b, Jet.equal_energy]
  have hgrad := j.grad_nonneg
  rw [Real.norm_of_nonneg (by change 0 ≤ 2 * π * 1^2 * (1/2 * j.grad); positivity),
    le_inv_mul_iff₀ hk]
  have he := mul_le_mul_of_nonneg_left (j.coercive m m b m) Real.pi_pos.le
  change kpw m m b m * (2 * π * 1^2 * (1/2 * j.grad)) ≤ 2 * π * 1^2 * j.energy m m b m
  linarith only [he]

def radialGrad (twist : Bool) (u : ℝ → ℝ) (R r : ℝ) :=
  2 * π * r * (radialJet twist u R r).grad

theorem radial_grad_integrable (twist : Bool) (hR : 0 < R) {D : Set ℝ} (hD : MeasurableSet D)
    (hu : ∀ s ∈ D, u s ∈ Ioo (-1:ℝ) 1) (hi : Integrable (integrand 1 1 1 twist u)) :
    IntegrableOn (radialGrad twist u R) (radius R '' D) := by
  have he : radialGrad twist u R = fun r => 2 * radialDensity 1 1 1 1 twist u R r := by
    ext r
    rw [radialGrad, radialDensity, Jet.equal_energy]
    ring
  rw [he]
  have hj := (radial_change 1 1 1 1 twist hR hD hu).1
  rw [ite_self] at hj
  exact (hj.mpr hi.integrableOn).const_mul 2

theorem Full.finite_grad (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b) (hR : 0 < R) :
    IntegrableOn (radialGrad twist u R) (Ioi 0) ∧
    IntegrableOn (radialGrad twist (fun s => -u s) R) (Ioc 0 R) := by
  have hi := h.integrable_dirichlet hm hb
  rw [← radius_image hR, ← radius_image_half hR]
  refine ⟨radial_grad_integrable twist hR MeasurableSet.univ (fun s _ => h.mem s) hi,
    radial_grad_integrable twist hR measurableSet_Iic (fun _ hs => (h.half hm hb).range hs) ?_⟩
  have he : integrand 1 1 1 twist (fun s => -u s) = integrand 1 1 1 twist u := by
    funext s
    change density 1 1 1 twist (-u s) (deriv (-u) s) = _
    rw [((h.hasDeriv s).neg).deriv, density_neg]
    rfl
  rwa [he]

/-- Per unit length for the complete plane, with arbitrary reference radius. -/
theorem Full.radial_full (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b)
    (K₁ K₂ q : ℝ) (hR : 0 < R) (hchoice : (if twist then K₂ else K₁) = m) :
    IntegrableOn (radialDensity K₁ K₂ b q twist u R) (Ioi 0) ∧
    (∫ r in Ioi (0:ℝ), radialDensity K₁ K₂ b q twist u R r) = 4 * π * keff m b := by
  have hc := radial_change K₁ K₂ b q twist hR MeasurableSet.univ (fun s _ => h.mem s)
  rw [radius_image hR, hchoice, setIntegral_univ] at hc
  exact ⟨hc.1.mpr (h.integrable hm hb q).integrableOn, hc.2.trans (h.full_integral hm hb q)⟩

/-- Per unit length on the physical disk of radius R. -/
theorem Full.radial_half (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b)
    (K₁ K₂ q : ℝ) (hR : 0 < R) (hchoice : (if twist then K₂ else K₁) = m) :
    IntegrableOn (radialDensity K₁ K₂ b q twist (fun s => -u s) R) (Ioc 0 R) ∧
    (∫ r in Ioc (0:ℝ) R, radialDensity K₁ K₂ b q twist (fun s => -u s) R r) =
      2 * π * keff m b + π * (m-q) := by
  have hc := radial_change K₁ K₂ b q twist hR measurableSet_Iic
    (u := fun s => -u s) (fun _ hs => (h.half hm hb).range hs)
  rw [radius_image_half hR, hchoice] at hc
  refine ⟨hc.1.mpr ?_, hc.2.trans (h.half_integral hm hb q)⟩
  rw [h.reflect]
  exact (h.integrable hm hb q).integrableOn

/-- Full Bogomolnyi tube in the softer mode, including finiteness of the
integral of the squared gradient in the physical radius. -/
theorem full_tube (K₁ K₂ b q R : ℝ) (twist : Bool)
    (h₁ : 0 < K₁) (h₂ : 0 < K₂) (hb : 0 < b) (hR : 0 < R)
    (hchoice : (if twist then K₂ else K₁) = min K₁ K₂) :
    ∃ u, Full (min K₁ K₂) b twist u ∧
      IntegrableOn (radialGrad twist u R) (Ioi 0) ∧
      IntegrableOn (radialDensity K₁ K₂ b q twist u R) (Ioi 0) ∧
      (∫ r in Ioi (0:ℝ), radialDensity K₁ K₂ b q twist u R r) =
        4 * π * keff (min K₁ K₂) b := by
  have hm := lt_min h₁ h₂
  obtain ⟨u, h⟩ := full_exists hm hb twist
  exact ⟨u, h, (h.finite_grad hm hb hR).1, h.radial_full hm hb K₁ K₂ q hR hchoice⟩

/-- Equality at the strong capillary bound. For twist = false use min_eq_left
when K₁ ≤ K₂. For twist = true use min_eq_right when K₂ ≤ K₁.
The wall direction is respectively eρ or eφ, and the axis limit is +ez. -/
theorem strong_capillary (K₁ K₂ b q R : ℝ) (twist : Bool)
    (h₁ : 0 < K₁) (h₂ : 0 < K₂) (hb : 0 < b) (hR : 0 < R)
    (hchoice : (if twist then K₂ else K₁) = min K₁ K₂) :
    ∃ u, Half (min K₁ K₂) b twist u ∧
      (∀ φ, polar twist u R R φ = wallDirection twist φ) ∧
      IntegrableOn (radialGrad twist u R) (Ioc 0 R) ∧
      IntegrableOn (radialDensity K₁ K₂ b q twist u R) (Ioc 0 R) ∧
      (∫ r in Ioc (0:ℝ) R, radialDensity K₁ K₂ b q twist u R r) =
        2 * π * keff (min K₁ K₂) b + π * (min K₁ K₂ - q) := by
  have hm := lt_min h₁ h₂
  obtain ⟨u, h⟩ := full_exists hm hb twist
  exact ⟨fun s => -u s, h.half hm hb, (h.half hm hb).wall_trace hR,
    (h.finite_grad hm hb hR).2, h.radial_half hm hb K₁ K₂ q hR hchoice⟩

/-! Area integrals, with the azimuthal factor supplied by polar integration on ℝ². -/

private theorem plane_area {f : ℝ → ℝ}
    (hi : IntegrableOn (fun r => 2 * π * r * f r) (Ioi 0)) :
    Integrable (fun x : Plane => f ‖x‖) ∧
      (∫ x : Plane, f ‖x‖) = ∫ r in Ioi (0:ℝ), 2 * π * r * f r := by
  have hmul : (fun r => 2 * π * r * f r) = (fun r => 2 * π * (r * f r)) := by
    ext
    ring
  rw [hmul] at hi ⊢
  have hj : IntegrableOn (fun r => r * f r) (Ioi 0) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity : 2 * π ≠ 0))
      (fun r => r * f r)).mp hi
  constructor
  · rw [integrable_fun_norm_addHaar (volume : Measure Plane) (f := f)]
    simpa [Plane] using hj
  · rw [integral_fun_norm_addHaar (volume : Measure Plane) f, integral_const_mul]
    simp [Plane, Measure.real, Real.pi_pos.le, ENNReal.toReal_ofReal, nsmul_eq_mul]
    ring

private theorem disk_area {f : ℝ → ℝ}
    (hi : IntegrableOn (fun r => 2 * π * r * f r) (Ioc 0 R)) :
    IntegrableOn (fun x : Plane => f ‖x‖) (Metric.ball 0 R) ∧
      (∫ x : Plane in Metric.ball 0 R, f ‖x‖) = ∫ r in Ioc (0:ℝ) R, 2 * π * r * f r := by
  let g := fun r => 2 * π * r * f r
  have hind : (fun r => 2 * π * r * (Iio R).indicator f r) = (Iio R).indicator g := by
    ext r
    by_cases hr : r < R <;> simp [hr, g]
  have hi' : IntegrableOn (fun r => 2 * π * r * (Iio R).indicator f r) (Ioi 0) := by
    rw [hind, IntegrableOn, integrable_indicator_iff measurableSet_Iio,
      IntegrableOn, Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    exact hi.mono_set Ioo_subset_Ioc_self
  have h := plane_area (f := (Iio R).indicator f) hi'
  have he : (fun x : Plane => (Iio R).indicator f ‖x‖) =
      (Metric.ball 0 R).indicator (fun x : Plane => f ‖x‖) := by
    ext x
    simp [indicator]
  rw [he, integrable_indicator_iff measurableSet_ball, integral_indicator measurableSet_ball,
    hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    inter_comm, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo] at h
  exact h

/-- The full cross section as a Lebesgue integral on the plane. -/
theorem plane_attains (K₁ K₂ b q R : ℝ) (twist : Bool)
    (h₁ : 0 < K₁) (h₂ : 0 < K₂) (hb : 0 < b) (hR : 0 < R)
    (hchoice : (if twist then K₂ else K₁) = min K₁ K₂) :
    ∃ u, Full (min K₁ K₂) b twist u ∧
      Integrable (fun x : Plane => (radialJet twist u R ‖x‖).grad) ∧
      Integrable (fun x : Plane => (radialJet twist u R ‖x‖).energy K₁ K₂ b q) ∧
      (∫ x : Plane, (radialJet twist u R ‖x‖).energy K₁ K₂ b q) =
        4 * π * keff (min K₁ K₂) b := by
  obtain ⟨u, h, hg, hi, he⟩ := full_tube K₁ K₂ b q R twist h₁ h₂ hb hR hchoice
  have hd := plane_area (f := fun r => (radialJet twist u R r).energy K₁ K₂ b q) hi
  exact ⟨u, h, (plane_area (f := fun r => (radialJet twist u R r).grad) hg).1,
    hd.1, hd.2.trans he⟩

/-- Attainment as an area integral on the open disk, including the strong wall trace. -/
theorem disk_attains (K₁ K₂ b q R : ℝ) (twist : Bool)
    (h₁ : 0 < K₁) (h₂ : 0 < K₂) (hb : 0 < b) (hR : 0 < R)
    (hchoice : (if twist then K₂ else K₁) = min K₁ K₂) :
    ∃ u, Half (min K₁ K₂) b twist u ∧
      (∀ φ, polar twist u R R φ = wallDirection twist φ) ∧
      IntegrableOn (fun x : Plane => (radialJet twist u R ‖x‖).grad) (Metric.ball 0 R) ∧
      IntegrableOn (fun x : Plane => (radialJet twist u R ‖x‖).energy K₁ K₂ b q)
        (Metric.ball 0 R) ∧
      (∫ x : Plane in Metric.ball 0 R, (radialJet twist u R ‖x‖).energy K₁ K₂ b q) =
        2 * π * keff (min K₁ K₂) b + π * (min K₁ K₂ - q) := by
  obtain ⟨u, h, hw, hg, hi, he⟩ := strong_capillary K₁ K₂ b q R twist h₁ h₂ hb hR hchoice
  have hd := disk_area (f := fun r => (radialJet twist u R r).energy K₁ K₂ b q) hi
  exact ⟨u, h, hw, (disk_area (f := fun r => (radialJet twist u R r).grad) hg).1,
    hd.1, hd.2.trans he⟩

end Nematic.Escape
