-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapeJet

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology

namespace Nematic.Escape

variable {m b R r : ℝ} {twist : Bool} {u : ℝ → ℝ}

/-- The physical radius and its inverse on r > 0. -/
def radius (R s : ℝ) := R * Real.exp s

theorem radius_pos (hR : 0 < R) (s : ℝ) : 0 < radius R s :=
  mul_pos hR (Real.exp_pos _)

theorem radius_deriv (R s : ℝ) : HasDerivAt (radius R) (radius R s) s :=
  (Real.hasDerivAt_exp s).const_mul R

theorem logRadius_radius (hR : 0 < R) (s : ℝ) : logRadius R (radius R s) = s := by
  simp [logRadius, radius, hR.ne']

theorem radius_logRadius (hR : 0 < R) (hr : 0 < r) : radius R (logRadius R r) = r := by
  rw [radius, logRadius, Real.exp_log (div_pos hr hR)]
  field_simp

theorem logRadius_deriv (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (logRadius R) (1/r) r := by
  unfold logRadius
  convert ((hasDerivAt_id' r).div_const R).log (div_pos hr hR).ne' using 1
  field_simp

theorem logRadius_axis (hR : 0 < R) : Tendsto (logRadius R) (𝓝[>] 0) atBot := by
  apply Real.tendsto_log_nhdsGT_zero.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun r : ℝ => r / R) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  · exact Eventually.mono self_mem_nhdsWithin fun _ hr => div_pos hr hR

theorem logRadius_top (hR : 0 < R) : Tendsto (logRadius R) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hR)

theorem logRadius_wall (hR : 0 < R) : logRadius R R = 0 := by
  simp [logRadius, hR.ne']

theorem logRadius_nonpos (hR : 0 < R) (hr : r ∈ Ioc (0:ℝ) R) : logRadius R r ≤ 0 :=
  Real.log_nonpos (div_pos hr.1 hR).le ((div_le_one hR).mpr hr.2)

def angleSpeed (x dx : ℝ) := -dx / Real.sqrt (1-x^2)

theorem angle_deriv {s dx : ℝ} (hx : u s ∈ Ioo (-1 : ℝ) 1) (hd : HasDerivAt u dx s) :
    HasDerivAt (angle u) (angleSpeed (u s) dx) s := by
  rw [angleSpeed, show -dx / Real.sqrt (1-u s^2) = -(1 / Real.sqrt (1-u s^2)) * dx by ring]
  exact (Real.hasDerivAt_arccos hx.1.ne' hx.2.ne).comp s hd

theorem Full.angles (h : Full m b twist u) :
    Tendsto (angle u) atBot (𝓝 π) ∧ Tendsto (angle u) atTop (𝓝 0) ∧
    ∀ s, HasDerivAt (angle u) (angleSpeed (u s) (speed m b twist (u s))) s := by
  refine ⟨?_, ?_, fun s => angle_deriv (h.mem s) (h.ode s)⟩
  · simpa using! Real.continuous_arccos.continuousAt.tendsto.comp h.left
  · simpa using! Real.continuous_arccos.continuousAt.tendsto.comp h.right

theorem Half.range (h : Half m b twist u) {s : ℝ} (hs : s ≤ 0) :
    u s ∈ Ioo (-1 : ℝ) 1 := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [h.wall]
  exact ⟨by linarith [(h.mem s hs).1], (h.mem s hs).2⟩

theorem Half.angles (h : Half m b twist u) :
    Tendsto (angle u) atBot (𝓝 0) ∧ angle u 0 = π / 2 ∧
    ∀ s ≤ 0, HasDerivAt (angle u) (-angleSpeed (u s) (speed m b twist (u s))) s := by
  refine ⟨?_, by simp [angle, h.wall], ?_⟩
  · simpa using! Real.continuous_arccos.continuousAt.tendsto.comp h.axis
  · intro s hs
    simpa [angleSpeed, neg_div] using angle_deriv (h.range hs) (h.ode s hs)

/-- A z-independent texture at physical radius r > 0 and azimuth φ.
The two horizontal components are in fixed Cartesian coordinates. -/
def polar (twist : Bool) (u : ℝ → ℝ) (R r φ : ℝ) : Coord :=
  let θ := angle u (logRadius R r)
  if twist then ![-Real.sin θ * Real.sin φ, Real.sin θ * Real.cos φ, Real.cos θ]
  else ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

def wallDirection (twist : Bool) (φ : ℝ) : Coord :=
  if twist then ![-Real.sin φ, Real.cos φ, 0] else ![Real.cos φ, Real.sin φ, 0]

theorem Half.wall_trace (h : Half m b twist u) (hR : 0 < R) (φ : ℝ) :
    polar twist u R R φ = wallDirection twist φ := by
  simp [polar, wallDirection, logRadius_wall hR, h.angles.2.1]

theorem polar_unit (twist : Bool) (u : ℝ → ℝ) (R r φ : ℝ) :
    (polar twist u R r φ 0)^2 + (polar twist u R r φ 1)^2 + (polar twist u R r φ 2)^2 = 1 := by
  let θ := angle u (logRadius R r)
  cases twist <;> simp [polar, mul_pow] <;>
    linear_combination (Real.sin θ)^2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ

/-- Components of the field in the orthonormal basis at azimuth α.
Thus polar coordinates at any point can be differentiated with relative
azimuth zero, holding the reference basis fixed during differentiation. -/
def inBasis (α : ℝ) (n : Coord) : Coord :=
  ![Real.cos α * n 0 + Real.sin α * n 1, -Real.sin α * n 0 + Real.cos α * n 1, n 2]

theorem polar_rotate (twist : Bool) (u : ℝ → ℝ) (R r α φ : ℝ) :
    inBasis α (polar twist u R r (α + φ)) = polar twist u R r φ := by
  ext i
  cases twist <;> fin_cases i <;> simp [inBasis, polar, Real.sin_add, Real.cos_add] <;>
    have h := Real.sin_sq_add_cos_sq α <;> grind

/-- The two derivative columns of a z-independent field, expressed in
the orthonormal cylindrical basis at azimuth α. -/
def IsPolarGradient (n : ℝ → ℝ → Coord) (r α : ℝ) (A : Mat) : Prop :=
  ∀ i, HasDerivAt (fun ρ => inBasis α (n ρ α) i) (A i 0) r ∧
       HasDerivAt (fun φ => inBasis α (n r (α+φ)) i) (r * A i 1) 0 ∧
       A i 2 = 0

theorem polar_gradient (twist : Bool) (hR : 0 < R) (hr : 0 < r) (α : ℝ)
    {dx : ℝ} (hx : u (logRadius R r) ∈ Ioo (-1:ℝ) 1)
    (hd : HasDerivAt u dx (logRadius R r)) :
    IsPolarGradient (polar twist u R) r α
      (gradient twist r (Real.sqrt (1-u (logRadius R r)^2)) (u (logRadius R r))
        (angleSpeed (u (logRadius R r)) dx)) := by
  let s := logRadius R r
  let d := angleSpeed (u s) dx
  let v := Real.sqrt (1-u s^2)
  have hθ : HasDerivAt (fun ρ => angle u (logRadius R ρ)) (d/r) r := by
    rw [show d/r = d*(1/r) by ring]
    exact (angle_deriv hx hd).comp r (logRadius_deriv hR hr)
  have hsin : Real.sin (angle u s) = v := Real.sin_arccos _
  have hcos : Real.cos (angle u s) = u s := Real.cos_arccos hx.1.le hx.2.le
  have h1 : HasDerivAt (fun ρ => Real.sin (angle u (logRadius R ρ))) (u s*d/r) r := by
    rw [mul_div_assoc, ← hcos]
    exact hθ.sin
  have h2 : HasDerivAt (fun ρ => Real.cos (angle u (logRadius R ρ))) (-v*d/r) r := by
    rw [mul_div_assoc, ← hsin]
    exact hθ.cos
  have hrot (ρ : ℝ) : inBasis α (polar twist u R ρ α) = polar twist u R ρ 0 := by
    simpa using polar_rotate twist u R ρ α 0
  have ha : HasDerivAt (fun φ => v * Real.cos φ) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).const_mul v
  have hb : HasDerivAt (fun φ => v * Real.sin φ) v 0 := by
    simpa using (Real.hasDerivAt_sin 0).const_mul v
  have hc : HasDerivAt (fun φ => -v * Real.sin φ) (-v) 0 := by
    simpa using (Real.hasDerivAt_sin 0).const_mul (-v)
  have hdiv (a : ℝ) : r * (a/r) = a := by field_simp
  simp only [neg_mul] at h2 hc
  intro i
  simp_rw [hrot, polar_rotate]
  change HasDerivAt _ (gradient twist r v (u s) d i 0) r ∧
    HasDerivAt _ (r * gradient twist r v (u s) d i 1) 0 ∧ gradient twist r v (u s) d i 2 = 0
  cases twist <;> fin_cases i <;>
    simp [polar, gradient, show Real.sin (angle u (logRadius R r)) = v from hsin, hdiv] <;>
    exact ⟨by first | exact h1 | exact h2 | exact hasDerivAt_const _ _,
      by first | exact ha | exact hb | exact hc | exact hasDerivAt_const _ _⟩

/-- The jet reconstructs the director and its derivatives in the same frame. -/
theorem polar_jet (twist : Bool) (hR : 0 < R) (hr : 0 < r) (α : ℝ)
    (hx : u (logRadius R r) ∈ Ioo (-1:ℝ) 1) (hd : DifferentiableAt ℝ u (logRadius R r)) :
    ∃ e : Frame, e.axis = inBasis α (polar twist u R r α) ∧
      IsPolarGradient (polar twist u R) r α
        (e.lab (jet twist r (u (logRadius R r)) (deriv u (logRadius R r)))) := by
  let s := logRadius R r
  have h : Real.sqrt (1-u s^2) ^ 2 + u s ^ 2 = 1 := by
    rw [Real.sq_sqrt (sin_sq_pos hx).le]
    ring
  refine ⟨frame twist _ _ h, ?_, ?_⟩
  · have he := polar_rotate twist u R r α 0
    rw [add_zero] at he
    rw [frame_axis, he]
    simp [polar, angle, Real.sin_arccos, Real.cos_arccos hx.1.le hx.2.le, s]
  · rw [jet, lab_axisJet]
    exact polar_gradient twist hR hr α hx hd.hasDerivAt

/-- Convergence to a pole is uniform in the sense that the azimuth can vary
arbitrarily along the approach. No limit of the horizontal unit vector is needed. -/
theorem polar_limit {ι : Type*} {l : Filter ι} {ρ : ι → ℝ} {θ : ℝ}
    (twist : Bool) (φ : ι → ℝ) (ht : Tendsto (fun i => angle u (logRadius R (ρ i))) l (𝓝 θ))
    (hs : Real.sin θ = 0) :
    Tendsto (fun i => polar twist u R (ρ i) (φ i)) l (𝓝 (axial (Real.cos θ))) := by
  let v := fun i => Real.sin (angle u (logRadius R (ρ i)))
  have hv : Tendsto v l (𝓝 0) := by
    rw [← hs]
    exact (Real.continuous_sin.tendsto θ).comp ht
  have mul_zero_limit (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) :
      Tendsto (fun i => v i * f i) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp hv)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using hf i)
  have hsin := mul_zero_limit (fun i => Real.sin (φ i)) (fun _ => Real.abs_sin_le_one _)
  have hcos := mul_zero_limit (fun i => Real.cos (φ i)) (fun _ => Real.abs_cos_le_one _)
  have hneg := hsin.neg
  rw [neg_zero] at hneg
  refine tendsto_pi_nhds.mpr fun i => ?_
  cases twist <;> fin_cases i <;> simp [polar, axial] <;>
    first | exact hsin | exact hcos | exact hneg | exact (Real.continuous_cos.tendsto θ).comp ht

theorem Half.axis_limit (h : Half m b twist u) (hR : 0 < R)
    {ι : Type*} {l : Filter ι} {ρ : ι → ℝ} (hr : Tendsto ρ l (𝓝[>] 0)) (φ : ι → ℝ) :
    Tendsto (fun i => polar twist u R (ρ i) (φ i)) l (𝓝 (axial 1)) := by
  simpa using polar_limit (R := R) (u := u) twist φ
    (h.angles.1.comp ((logRadius_axis hR).comp hr)) Real.sin_zero

theorem Full.axis_limit (h : Full m b twist u) (hR : 0 < R)
    {ι : Type*} {l : Filter ι} {ρ : ι → ℝ} (hr : Tendsto ρ l (𝓝[>] 0)) (φ : ι → ℝ) :
    Tendsto (fun i => polar twist u R (ρ i) (φ i)) l (𝓝 (axial (-1))) := by
  simpa using polar_limit (R := R) (u := u) twist φ
    (h.angles.1.comp ((logRadius_axis hR).comp hr)) Real.sin_pi

theorem Full.far_limit (h : Full m b twist u) (hR : 0 < R)
    {ι : Type*} {l : Filter ι} {ρ : ι → ℝ} (hr : Tendsto ρ l atTop) (φ : ι → ℝ) :
    Tendsto (fun i => polar twist u R (ρ i) (φ i)) l (𝓝 (axial 1)) := by
  simpa using polar_limit (R := R) (u := u) twist φ
    (h.angles.2.1.comp ((logRadius_top hR).comp hr)) Real.sin_zero

/-- Unsigned angular rate in the two Bogomolnyi equations. -/
def angularRate (m b : ℝ) (twist : Bool) (θ : ℝ) : ℝ :=
  if twist then
    Real.sin θ * Real.sqrt (Real.cos θ ^ 2 + (b/m) * Real.sin θ ^ 2)
  else
    Real.sqrt m * Real.sin θ / Real.sqrt (m * Real.cos θ ^ 2 + b * Real.sin θ ^ 2)

theorem speed_to_angle (hm : 0 < m) (hb : 0 < b) (twist : Bool)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    angleSpeed x (speed m b twist x) = -angularRate m b twist (Real.arccos x) := by
  have hc := sin_sq_pos hx
  have hk := pos_of_mul_pos_right (weightW_arg_pos m b x hm hb (sub_pos.mp hc).le) hm.le
  have hw : weightW m b x / m =
      Real.sqrt (x^2 + b/m * (1-x^2)) := by
    rw [show x^2 + b/m * (1-x^2) = (b+(m-b)*x^2)/m by field_simp; ring,
      Real.sqrt_div hk.le, weightW, Real.sqrt_mul hm.le]
    field_simp
    rw [Real.sq_sqrt hm.le]
  have hw' : m / weightW m b x = Real.sqrt m / Real.sqrt (m*x^2 + b*(1-x^2)) := by
    rw [show m*x^2 + b*(1-x^2) = b+(m-b)*x^2 by ring, weightW, Real.sqrt_mul hm.le]
    field_simp
    rw [Real.sq_sqrt hm.le]
  rw [angleSpeed, speed, angularRate, Real.sin_arccos, Real.cos_arccos hx.1.le hx.2.le,
    Real.sq_sqrt hc.le, hw, hw']
  cases twist <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp <;>
    rw [Real.sq_sqrt hc.le]

theorem Full.bogomolnyi (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b) (s : ℝ) :
    HasDerivAt (angle u) (-angularRate m b twist (angle u s)) s := by
  rw [angle, ← speed_to_angle hm hb twist (h.mem s)]
  exact h.angles.2.2 s

theorem Half.bogomolnyi (h : Half m b twist u) (hm : 0 < m) (hb : 0 < b)
    (s : ℝ) (hs : s ≤ 0) :
    HasDerivAt (angle u) (angularRate m b twist (angle u s)) s := by
  have ha := h.angles.2.2 s hs
  rw [speed_to_angle hm hb twist (h.range hs), neg_neg] at ha
  exact ha

/-- The angle-variable integral from the first step of the tube calculation.
The same formula applies with an arbitrary terminal latitude, including π/2. -/
theorem angular_integral (hm : 0 < m) (b a : ℝ) :
    Real.sqrt m * (∫ θ in (0:ℝ)..a,
      Real.sin θ * Real.sqrt (m*Real.cos θ^2 + b*Real.sin θ^2)) = cap m b (Real.cos a) := by
  let F := fun θ => cap m b (Real.cos θ)
  let f := fun θ => Real.sqrt m *
    (Real.sin θ * Real.sqrt (m*Real.cos θ^2 + b*Real.sin θ^2))
  have hd (θ : ℝ) : HasDerivAt F (f θ) θ := by
    have hk : b + (m-b)*Real.cos θ^2 = m*Real.cos θ^2 + b*Real.sin θ^2 := by
      linear_combination -b * Real.sin_sq_add_cos_sq θ
    have he : f θ = -weightW m b (Real.cos θ) * -Real.sin θ := by
      rw [weightW, Real.sqrt_mul hm.le, hk]
      unfold f
      ring
    rw [he]
    exact (cap_deriv m b (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  have hc : Continuous f := by unfold f; fun_prop
  rw [← intervalIntegral.integral_const_mul]
  change (∫ θ in (0:ℝ)..a, f θ) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) (hc.intervalIntegrable _ _)]
  simp [F, cap]

theorem angular_full (hm : 0 < m) (b : ℝ) :
    2 * π * Real.sqrt m * (∫ θ in (0:ℝ)..π,
      Real.sin θ * Real.sqrt (m*Real.cos θ^2 + b*Real.sin θ^2)) =
      4 * π * keff m b := by
  rw [mul_assoc (2*π), angular_integral hm, Real.cos_pi, cap, keff_half]
  ring

theorem angular_half (hm : 0 < m) (b q : ℝ) :
    2 * π * Real.sqrt m * (∫ θ in (0:ℝ)..π/2,
      Real.sin θ * Real.sqrt (m*Real.cos θ^2 + b*Real.sin θ^2)) + π * m - π * q =
      2 * π * keff m b + π * (m-q) := by
  rw [mul_assoc (2*π), angular_integral hm, Real.cos_pi_div_two, cap, keff]
  ring

end Nematic.Escape
