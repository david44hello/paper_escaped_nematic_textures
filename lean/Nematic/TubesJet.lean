-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Geometry

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

/-- The estimate also covers the null Lagrangian, with arbitrary K₂₄. -/
def stiffness (s t k q : ℝ) := 2 * max (max |s| |t|) |k| + |q|

lemma stiffness_nonneg (s t k q : ℝ) : 0 ≤ stiffness s t k q := by
  unfold stiffness
  positivity

lemma energy_abs (s t k q : ℝ) (j : Jet) :
    |j.energy s t k q| ≤ stiffness s t k q * j.grad := by
  let M := max (max |s| |t|) |k|
  have hs : |s| ≤ M := le_max_of_le_left (le_max_left ..)
  have ht : |t| ≤ M := le_max_of_le_left (le_max_right ..)
  have hk : |k| ≤ M := le_max_right ..
  have hp := (abs_nonneg k).trans hk
  have aux (a b c d : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ |q|) :
      -(2*M + |q|)*2 ≤ kpw a b c d := by
    obtain ⟨ha1,ha2⟩ := abs_le.mp ha
    obtain ⟨hb1,hb2⟩ := abs_le.mp hb
    obtain ⟨hc1,hc2⟩ := abs_le.mp hc
    obtain ⟨hd1,hd2⟩ := abs_le.mp hd
    unfold kpw
    simp only [le_min_iff]
    constructor <;> [skip; constructor <;> [skip; constructor]] <;> linarith [abs_nonneg q]
  have h1 := mul_le_mul_of_nonneg_right (aux s t k q hs ht hk le_rfl) j.grad_nonneg
  have h2 := mul_le_mul_of_nonneg_right
    (aux (-s) (-t) (-k) (-q) (by simpa) (by simpa) (by simpa) (by simp)) j.grad_nonneg
  have hn : j.energy (-s) (-t) (-k) (-q) = -j.energy s t k q := by unfold Jet.energy; ring
  change |j.energy s t k q| ≤ (2*M + |q|)*j.grad
  rw [abs_le]
  constructor
  · linarith only [h1, j.coercive s t k q]
  · linarith only [h2, hn, j.coercive (-s) (-t) (-k) (-q)]

/-- In the oriented director frame (eθ,eφ,n), for azimuth φ+β and
    (u,w,v) = (θρ, sin θ / ρ, θz). β = 0 for Néel, ±π/2 for Bloch. -/
def cylJet (β θ u w v : ℝ) : Jet :=
  ⟨u*Real.cos θ*Real.cos β-v*Real.sin θ, -u*Real.sin β,
    w*Real.cos θ*Real.sin β, w*Real.cos β,
    -(u*Real.sin θ*Real.cos β+v*Real.cos θ), -w*Real.sin θ*Real.sin β⟩

lemma cyl_grad (β θ u w v : ℝ) :
    (cylJet β θ u w v).grad = u^2 + w^2 + v^2 := by
  simp only [Jet.grad, cylJet]
  linear_combination (u^2*Real.cos β^2 + w^2*Real.sin β^2 + v^2) *
    Real.sin_sq_add_cos_sq θ + (u^2 + w^2)*Real.sin_sq_add_cos_sq β

theorem cyl_scale (s t k q β θ u w a : ℝ) (ha : a ≠ 0) :
    a^2 * (cylJet β θ (u/a) (w/a) 0).energy s t k q =
    (cylJet β θ u w 0).energy s t k q := by
  simp only [Jet.energy, Jet.det, cylJet]
  field_simp
  ring

def radialGrad (f : ℝ → ℝ) (r : ℝ) := (deriv f r)^2 + (Real.sin (f r)/r)^2
def radialEnergy (s t k q β : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  (cylJet β (f r) (deriv f r) (Real.sin (f r)/r) 0).energy s t k q

lemma radialGrad_nn (f : ℝ → ℝ) (r : ℝ) : 0 ≤ radialGrad f r := by
  unfold radialGrad
  positivity

lemma radial_bound (s t k q β : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    |radialEnergy s t k q β f r| ≤ stiffness s t k q * radialGrad f r := by
  unfold radialEnergy
  apply (energy_abs _ _ _ _ _).trans
  simp [cyl_grad, radialGrad]

/-- Cross-section integral including the polar Jacobian. -/
def plane (g : ℝ → ℝ) := ∫ r in Ioi (0:ℝ), 2*π*r*g r

def FinitePlane (g : ℝ → ℝ) := IntegrableOn (fun r => 2*π*r*g r) (Ioi (0:ℝ))

lemma grad_meas {f : ℝ → ℝ} (hf : Measurable f) : Measurable (radialGrad f) :=
  ((measurable_deriv f).pow_const 2).add ((hf.sin.div measurable_id).pow_const 2)

lemma energy_meas (s t k q β : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (radialEnergy s t k q β f) := by
  have hd := measurable_deriv f
  unfold radialEnergy
  simp only [Jet.energy, cylJet, Jet.det]
  fun_prop

lemma energy_finite (s t k q β : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hg : FinitePlane (radialGrad f)) : FinitePlane (radialEnergy s t k q β f) := by
  unfold FinitePlane IntegrableOn at *
  apply (hg.const_mul (stiffness s t k q)).mono'
  · exact (Measurable.mul (by fun_prop) (energy_meas s t k q β hf)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have h : 0 < r := hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 2*π*r by positivity), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (radial_bound ..) (by positivity)
end Nematic.Tubes
