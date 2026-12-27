-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesRecovery

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

lemma profile_decay (P : Profile) : Tendsto P.θ atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (tendsto_id.const_div_atTop P.A)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have hp : 0 < r := by linarith
  rw [sub_zero, Real.norm_eq_abs, id, le_div_iff₀ hp, mul_comm]
  have hh := (P.tail r hr).1
  rwa [abs_mul, abs_of_pos hp] at hh

lemma cylinder_det (β θ u w : ℝ) :
    (cylJet β θ u w 0).det = u*w*Real.cos θ := by
  simp only [Jet.det, cylJet]
  linear_combination u*w*Real.cos θ*Real.sin_sq_add_cos_sq β

/-- The planar input may be given at *any* value of K₂₄. This is the
boundary term cancellation on the ideal profile, including the improper end. -/
theorem plane_null (P : Profile) (s t k q q₀ β : ℝ) :
    plane (radialEnergy s t k q β P.θ) = plane (radialEnergy s t k q₀ β P.θ) := by
  let F := fun r => π*(q₀-q)*Real.sin (P.θ r)^2
  let E := fun p r => 2*π*r*radialEnergy s t k p β P.θ r
  have hi (p : ℝ) : IntegrableOn (E p) (Ioi 0) :=
    energy_finite s t k p β P.smooth.continuous.measurable P.finite
  have hc : Continuous F := by
    have h := P.smooth.continuous
    unfold F; fun_prop
  have hd (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) :
      HasDerivAt F (E q r - E q₀ r) r := by
    have hp : 0 < r := hr
    convert (((P.smooth.differentiable (by simp) r).hasDerivAt.sin.pow 2).const_mul
      (π*(q₀-q))) using 1
    simp only [E, radialEnergy, Jet.energy, cylinder_det]
    field_simp
    ring
  have ht : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (((Real.continuous_sin.continuousAt.tendsto.comp
      (profile_decay P)).pow 2).const_mul (π*(q₀-q)))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd
    ((hi q).sub (hi q₀)) ht
  rw [integral_sub (hi q) (hi q₀), show F 0 = 0 by simp [F, P.atZero], sub_zero] at h
  exact sub_eq_zero.mp h

theorem Ideal.change_null {P : Profile} {s t k q₀ β : ℝ}
    (I : Ideal P s t k q₀ β) (q : ℝ) : Ideal P s t k q β :=
  ⟨I.axis, (plane_null P s t k q q₀ β).trans I.value⟩

/-- At K₂₄ equal to the active soft modulus the two ideal energy densities
reduce to the unmixed ODE integrands in radial variables. -/
lemma neel_density (s t k θ u w : ℝ) :
    (cylJet 0 θ u w 0).energy s t k s =
      ((s*Real.cos θ^2 + k*Real.sin θ^2)*u^2 + s*w^2)/2 := by
  simp [Jet.energy, cylJet, Jet.det]
  ring

lemma bloch_density (s t k β θ u w : ℝ) (h : Real.cos β = 0) :
    (cylJet β θ u w 0).energy s t k t =
      (t*u^2 + (t*Real.cos θ^2 + k*Real.sin θ^2)*w^2)/2 := by
  have hh : Real.sin β^2 = 1 := by simpa [h] using Real.sin_sq_add_cos_sq β
  simp [Jet.energy, cylJet, Jet.det, h]
  linear_combination (t*u^2 + (t*Real.cos θ^2+k*Real.sin θ^2)*w^2)/2 * hh

end Nematic.Tubes
