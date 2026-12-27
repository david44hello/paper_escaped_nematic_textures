-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapeProfile

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.AxisSmooth

/-! Smoothness of the two full escaped profiles in Step 1.5.
Subtract the logarithmic singularities from the separated equation before integrating.
The resulting primitive is smooth past both poles. The squared radius is then a smooth
coordinate at the south pole, and the same primitive controls the north-pole tail. -/

variable {m b : ℝ} {twist : Bool} {u : ℝ → ℝ}

/-- The multiplier of the sine in the angular equation. -/
def factor (m b : ℝ) (twist : Bool) (x : ℝ) : ℝ :=
  if twist then weightW m b x / m else m / weightW m b x

/-- Rationalized difference of the reciprocal speeds, regular at both poles. -/
def correction (m b : ℝ) (twist : Bool) (x : ℝ) : ℝ :=
  if twist then m * (m-b) / (weightW m b x * (m + weightW m b x))
  else (b-m) / (m + weightW m b x)

def J (m b : ℝ) (twist : Bool) (x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..x, correction m b twist t

private def region (m b : ℝ) := {x : ℝ | 0 < m * (b + (m-b) * x^2)}

private lemma in_region (hm : 0 < m) (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    x ∈ region m b :=
  weightW_arg_pos m b x hm hb (by nlinarith [hx.1, hx.2])

private lemma smooth_weight {x : ℝ} (hx : x ∈ region m b) :
    ContDiffAt ℝ ∞ (weightW m b) x := by
  change 0 < m * (b + (m-b) * x^2) at hx
  unfold weightW
  fun_prop (disch := positivity)

private lemma smooth_correction (hm : 0 < m) (twist : Bool) {x : ℝ} (hx : x ∈ region m b) :
    ContDiffAt ℝ ∞ (correction m b twist) x := by
  have hw := smooth_weight hx
  have hp : 0 < weightW m b x := Real.sqrt_pos.mpr hx
  unfold correction
  cases twist <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    fun_prop (disch := positivity)

private lemma segment_mem (hm : 0 < m) (hb : 0 < b) {x : ℝ} (hx : x ∈ region m b) :
    uIcc 0 x ⊆ region m b := by
  intro t ht
  have ht' : t^2 ≤ x^2 := by
    rcases mem_uIcc.mp ht with ht | ht <;> nlinarith [ht.1, ht.2]
  change 0 < m * (b + (m-b) * x^2) at hx
  apply mul_pos hm
  rcases le_total b m with h|h
  · exact add_pos_of_pos_of_nonneg hb (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg t))
  · exact (pos_of_mul_pos_right hx hm.le).trans_le
      (add_le_add_right (mul_le_mul_of_nonpos_left ht' (sub_nonpos.mpr h)) _)

private lemma deriv_J_region (hm : 0 < m) (hb : 0 < b) (twist : Bool)
    {x : ℝ} (hx : x ∈ region m b) :
    HasDerivAt (J m b twist) (correction m b twist x) x := by
  have hc : ContinuousOn (correction m b twist) (region m b) :=
    fun _ ht => (smooth_correction hm twist ht).continuousAt.continuousWithinAt
  have hmeas : Measurable (correction m b twist) := by
    unfold correction weightW
    cases twist <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono (segment_mem hm hb hx)).intervalIntegrable
    hmeas.aestronglyMeasurable.stronglyMeasurableAtFilter
    (smooth_correction hm twist hx).continuousAt

lemma smooth_J (hm : 0 < m) (hb : 0 < b) (twist : Bool)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : ContDiffAt ℝ ∞ (J m b twist) x := by
  have ho : IsOpen (region m b) := isOpen_lt continuous_const (by fun_prop)
  have h : ContDiffOn ℝ ∞ (J m b twist) (region m b) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen ho]
    refine ⟨fun t ht => (deriv_J_region hm hb twist ht).differentiableAt.differentiableWithinAt,
      ContDiffOn.congr (f := correction m b twist) ?_ ?_⟩
    · exact fun t ht => (smooth_correction hm twist ht).contDiffWithinAt
    · exact fun t ht => (deriv_J_region hm hb twist ht).deriv
  exact h.contDiffAt (ho.mem_nhds (in_region hm hb hx))

lemma factor_pos (hm : 0 < m) (hb : 0 < b) (twist : Bool)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : 0 < factor m b twist x := by
  have hw : 0 < weightW m b x := Real.sqrt_pos.mpr (in_region hm hb hx)
  unfold factor
  split <;> positivity

lemma correction_eq (hm : 0 < m) (hb : 0 < b) (twist : Bool)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (1 + (1-x^2) * correction m b twist x) * factor m b twist x = 1 := by
  have hw : 0 < weightW m b x := Real.sqrt_pos.mpr (in_region hm hb hx)
  have hs : weightW m b x ^ 2 = m * (b + (m-b) * x^2) :=
    Real.sq_sqrt (le_of_lt (in_region hm hb hx))
  cases twist <;> simp only [correction, factor, Bool.false_eq_true, ↓reduceIte] <;>
    field_simp
  · linear_combination -hs
  · linear_combination hs

/-- Squared radius as a function of the axial component. -/
def radiusSq (m b : ℝ) (twist : Bool) (x : ℝ) : ℝ :=
  (1+x) / (1-x) * Real.exp (2 * J m b twist x)

lemma deriv_radiusSq (hm : 0 < m) (hb : 0 < b) (twist : Bool)
    {x : ℝ} (hx : x ∈ Ico (-1 : ℝ) 1) :
    HasDerivAt (radiusSq m b twist)
      (2 * Real.exp (2 * J m b twist x) / ((1-x)^2 * factor m b twist x)) x := by
  have hx' : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
  have hd : 0 < 1-x := sub_pos.mpr hx.2
  have hf := factor_pos hm hb twist hx'
  have hJ := deriv_J_region hm hb twist (in_region hm hb hx')
  have hid := hasDerivAt_id' x
  have hq := ((hid.const_add 1).div (hid.const_sub 1) hd.ne').mul ((hJ.const_mul 2).exp)
  convert hq using 1 <;> try rfl
  simp only [Pi.div_apply]
  field_simp
  linear_combination -2 * (correction_eq hm hb twist hx')

lemma smooth_radiusSq (hm : 0 < m) (hb : 0 < b) (twist : Bool)
    {x : ℝ} (hx : x ∈ Ico (-1 : ℝ) 1) : ContDiffAt ℝ ∞ (radiusSq m b twist) x := by
  have hd : 0 < 1-x := sub_pos.mpr hx.2
  have hJ := smooth_J hm hb twist (x := x) ⟨hx.1, hx.2.le⟩
  unfold radiusSq
  fun_prop (disch := positivity)

private lemma along_ode (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) (s : ℝ) :
    HasDerivAt (fun t => radiusSq m b twist (u t)) (2 * radiusSq m b twist (u s)) s := by
  have hx := h.mem s
  have hd : 0 < 1-u s := sub_pos.mpr hx.2
  have hf := factor_pos hm hb twist (Ioo_subset_Icc_self hx)
  convert (deriv_radiusSq hm hb twist (x := u s) ⟨hx.1.le, hx.2⟩).comp s (h.ode s) using 1 <;> try rfl
  change 2 * ((1+u s) / (1-u s) * Real.exp (2 * J m b twist (u s))) =
    _ * ((1-u s ^ 2) * factor m b twist (u s))
  field_simp
  ring

/-- First integral with the integration constant fixed by the equator at s = 0. -/
theorem first_integral (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) (s : ℝ) :
    radiusSq m b twist (u s) = Real.exp (2 * s) := by
  let g := fun t => radiusSq m b twist (u t) * Real.exp (-(2*t))
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    convert (along_ode hm hb h t).mul (((hasDerivAt_id' t).const_mul 2).neg.exp) using 1
    ring
  have he := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) s 0
  have h0 : g 0 = 1 := by simp [g, h.zero, radiusSq, J]
  rw [h0] at he
  change radiusSq m b twist (u s) * Real.exp (-(2*s)) = 1 at he
  rw [Real.exp_neg, ← div_eq_mul_inv, div_eq_iff (Real.exp_pos _).ne', one_mul] at he
  exact he

/-- Axial component as a function of squared radius. Only nonnegative inputs
are used for the texture. -/
def axial (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then -1 else u (Real.log t / 2)

@[simp] lemma axial_zero (u : ℝ → ℝ) : axial u 0 = -1 := by simp [axial]

lemma axial_sq {r : ℝ} (hr : 0 < r) (u : ℝ → ℝ) : axial u (r^2) = u (Real.log r) := by
  simp [axial, hr.ne', Real.log_pow]

lemma axial_mem (h : Escape.Full m b twist u) (t : ℝ) : axial u t ∈ Ico (-1 : ℝ) 1 := by
  unfold axial
  split
  · exact ⟨le_rfl, by norm_num⟩
  · exact Ioo_subset_Ico_self (h.mem _)

lemma axial_continuous (h : Escape.Full m b twist u) : Continuous (axial u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    rw [continuousAt_iff_punctured_nhds, axial_zero]
    refine (h.left.comp (Real.tendsto_log_nhdsNE_zero.atBot_div_const
      (by norm_num : (0:ℝ) < 2))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [axial, show x ≠ 0 from hx]
  · have hc : ContinuousAt (fun x => u (Real.log x / 2)) t := by
      have := h.continuous
      fun_prop (disch := assumption)
    apply hc.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ht] with x hx
    simp [axial, hx]

lemma radiusSq_axial (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u)
    {t : ℝ} (ht : 0 ≤ t) : radiusSq m b twist (axial u t) = t := by
  rcases ht.eq_or_lt with e|e
  · subst t
    simp [radiusSq]
  · rw [axial, ite_eq_right e.ne', first_integral hm hb h, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.exp_log e]

/-- Inverting the squared radius works even at -1. We state smoothness after
composition so the argument can be any nonnegative smooth function, in particular
the squared planar norm or the square of a signed radius. -/
theorem smooth_axial_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hn : ∀ x, 0 ≤ g x) :
    ContDiff ℝ ∞ (fun x => axial u (g x)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hx := axial_mem h (g x)
  have hs := smooth_radiusSq hm hb twist hx
  have hd := (deriv_radiusSq hm hb twist hx).hasFDerivAt_equiv (by
    have hd : 0 < 1-axial u (g x) := sub_pos.mpr hx.2
    have hp := factor_pos hm hb twist (x := axial u (g x)) ⟨hx.1, hx.2.le⟩
    positivity)
  have hi := hs.to_localInverse hd (by simp)
  have he := (hs.hasStrictFDerivAt hd (by simp)).eventually_left_inverse
  rw [radiusSq_axial hm hb h (hn x)] at hi
  apply (hi.comp x hg.contDiffAt).congr_of_eventuallyEq
  have hc := ((axial_continuous h).comp hg.continuous).continuousAt (x := x)
  filter_upwards [hc.eventually he] with y hy
  simp only [Function.comp_apply, radiusSq_axial hm hb h (hn y)] at hy
  exact hy.symm

/-- The scale in the half-angle formula. -/
def poleScale (m b : ℝ) (twist : Bool) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (J m b twist (axial u t))

lemma poleScale_pos (m b : ℝ) (twist : Bool) (u : ℝ → ℝ) (t : ℝ) :
    0 < poleScale m b twist u t := Real.exp_pos _

lemma smooth_poleScale_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hn : ∀ x, 0 ≤ g x) :
    ContDiff ℝ ∞ (fun x => poleScale m b twist u (g x)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hx := axial_mem h (g x)
  exact ((smooth_J hm hb twist (x := axial u (g x)) ⟨hx.1, hx.2.le⟩).comp x
    (smooth_axial_comp hm hb h hg hn).contDiffAt).exp

lemma radius_sq_eq (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) (r : ℝ) :
    r^2 = (1 + axial u (r^2)) / (1 - axial u (r^2)) * poleScale m b twist u (r^2)^2 := by
  have he := radiusSq_axial hm hb h (sq_nonneg r)
  unfold radiusSq at he
  rw [two_mul, Real.exp_add, ← sq] at he
  exact he.symm

private lemma half_angle_denom (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) (r : ℝ) :
    1 + (r / poleScale m b twist u (r^2))^2 = 2 / (1 - axial u (r^2)) := by
  have hp := poleScale_pos m b twist u (r^2)
  have hd := sub_pos.mpr (axial_mem h (r^2)).2
  rw [div_pow]
  -- Use the first integral only in the numerator.
  nth_rw 1 [radius_sq_eq hm hb h r]
  field_simp
  ring

/-- The signed extension is smooth, with θ(-r) = 2π - θ(r). -/
def theta (m b : ℝ) (twist : Bool) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  π - 2 * Real.arctan (r / poleScale m b twist u (r^2))

@[simp] theorem theta_zero (m b : ℝ) (twist : Bool) (u : ℝ → ℝ) :
    theta m b twist u 0 = π := by simp [theta]

theorem theta_neg (m b : ℝ) (twist : Bool) (u : ℝ → ℝ) (r : ℝ) :
    theta m b twist u (-r) = 2 * π - theta m b twist u r := by
  rw [theta, theta, neg_sq, neg_div, Real.arctan_neg]
  ring

theorem smooth_theta (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) :
    ContDiff ℝ ∞ (theta m b twist u) := by
  have hs := smooth_poleScale_comp hm hb h (contDiff_id.pow 2) sq_nonneg
  exact contDiff_const.sub (contDiff_const.mul
    (contDiff_id.div hs (fun r => (poleScale_pos m b twist u _).ne')).arctan)

theorem cos_theta (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) (r : ℝ) :
    Real.cos (theta m b twist u r) = axial u (r^2) := by
  have hd := sub_pos.mpr (axial_mem h (r^2)).2
  rw [theta, Real.cos_pi_sub, Real.cos_two_mul, Real.cos_sq_arctan, half_angle_denom hm hb h]
  field_simp
  ring

theorem sin_theta (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) (r : ℝ) :
    Real.sin (theta m b twist u r) =
      (1 - axial u (r^2)) * (r / poleScale m b twist u (r^2)) := by
  have hd := sub_pos.mpr (axial_mem h (r^2)).2
  have hp := poleScale_pos m b twist u (r^2)
  rw [theta, Real.sin_pi_sub, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan,
    mul_assoc, div_mul_div_comm, ← sq, Real.sq_sqrt (by positivity), half_angle_denom hm hb h]
  field_simp

theorem theta_eq_arccos (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u)
    {r : ℝ} (hr : 0 < r) :
    theta m b twist u r = Real.arccos (u (Real.log r)) := by
  symm
  apply Real.arccos_eq_of_eq_cos
  · unfold theta
    linarith [Real.arctan_lt_pi_div_two (r / poleScale m b twist u (r^2))]
  · have hp := poleScale_pos m b twist u (r^2)
    exact sub_le_self _ (by positivity)
  · rw [cos_theta hm hb h, axial_sq hr]

theorem theta_tendsto (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) :
    Tendsto (theta m b twist u) atTop (𝓝 0) := by
  have ht := Real.continuous_arccos.continuousAt.tendsto.comp
    (h.right.comp Real.tendsto_log_atTop)
  rw [Real.arccos_one] at ht
  exact ht.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr =>
    (theta_eq_arccos hm hb h hr).symm)

/-- The radial angular ODE on the positive half-line. -/
theorem hasDerivAt_theta (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (theta m b twist u)
      (-Real.sin (theta m b twist u r) * factor m b twist (u (Real.log r)) / r) r := by
  have hx := h.mem (Real.log r)
  have hs := Escape.sin_sq_pos hx
  have hp := Real.sqrt_pos.mpr hs
  have hd := (Real.hasDerivAt_arccos hx.1.ne' hx.2.ne).comp r
    ((h.ode (Real.log r)).comp r (Real.hasDerivAt_log hr.ne'))
  have he : (theta m b twist u) =ᶠ[𝓝 r] Real.arccos ∘ (u ∘ Real.log) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact theta_eq_arccos hm hb h ht
  convert hd.congr_of_eventuallyEq he using 1
  rw [theta_eq_arccos hm hb h hr, Real.sin_arccos, speed, factor]
  field_simp
  rw [Real.sq_sqrt hs.le]

lemma mul_sin_theta (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) (r : ℝ) :
    r * Real.sin (theta m b twist u r) =
      (1 + axial u (r^2)) * poleScale m b twist u (r^2) := by
  have hd := sub_pos.mpr (axial_mem h (r^2)).2
  have hp := poleScale_pos m b twist u (r^2)
  rw [sin_theta hm hb h]
  field_simp
  have he := radius_sq_eq hm hb h r
  field_simp at he
  linear_combination he

lemma theta_reciprocal (m b : ℝ) (twist : Bool) (u : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    theta m b twist u r = 2 * Real.arctan (poleScale m b twist u (r^2) / r) := by
  have hp := poleScale_pos m b twist u (r^2)
  rw [theta, ← inv_div, Real.arctan_inv_of_pos (div_pos hp hr)]
  ring

private lemma smooth_factor (hm : 0 < m) (hb : 0 < b) (twist : Bool)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : ContDiffAt ℝ ∞ (factor m b twist) x := by
  have hw := smooth_weight (in_region hm hb hx)
  have hp : 0 < weightW m b x := Real.sqrt_pos.mpr (in_region hm hb hx)
  unfold factor
  cases twist <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop (disch := positivity)

/-- Both weighted bounds hold on the entire positive half-line with a common constant. -/
theorem tail_bound (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) :
    ∃ A > 0, ∀ r : ℝ, 0 < r →
      |r * theta m b twist u r| + |r^2 * deriv (theta m b twist u) r| ≤ A := by
  let B := fun x : ℝ =>
    2 * Real.exp (J m b twist x) + |(1+x) * Real.exp (J m b twist x) * factor m b twist x|
  have hc : ContinuousOn B (Icc (-1 : ℝ) 1) := by
    intro x hx
    have hj := (smooth_J hm hb twist hx).continuousAt
    have hf := (smooth_factor hm hb twist hx).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold B
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun r hr => ?_⟩
  have hx := axial_mem h (r^2)
  have hp := poleScale_pos m b twist u (r^2)
  have hθ : |r * theta m b twist u r| ≤ 2 * poleScale m b twist u (r^2) := by
    rw [theta_reciprocal m b twist u hr, abs_of_nonneg (by positivity)]
    calc
      _ ≤ r * (2 * (poleScale m b twist u (r^2) / r)) := by
        gcongr
        apply Real.arctan_le_self
        positivity
      _ = _ := by field_simp
  have hd : r^2 * deriv (theta m b twist u) r =
      -((1 + axial u (r^2)) * poleScale m b twist u (r^2) * factor m b twist (axial u (r^2))) := by
    rw [(hasDerivAt_theta hm hb h hr).deriv, ← mul_sin_theta hm hb h, axial_sq hr]
    field_simp
  rw [hd, abs_neg]
  refine (add_le_add_left hθ _).trans ?_
  exact (le_abs_self (B (axial u (r^2)))).trans
    ((hC _ ⟨hx.1, hx.2.le⟩).trans (le_max_right _ _))

/-- Separate inequalities in the form used by the tube cutoff. -/
theorem tail (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) :
    ∃ A : ℝ, ∀ r : ℝ, 1 ≤ r →
      |r * theta m b twist u r| ≤ A ∧ |r^2 * deriv (theta m b twist u) r| ≤ A := by
  obtain ⟨A, _, hA⟩ := tail_bound hm hb h
  refine ⟨A, fun r hr => ?_⟩
  have hsum := hA r (zero_lt_one.trans_le hr)
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hsum,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hsum⟩

/-- Horizontal radius, with the axial coordinate ignored. -/
def radius (x : Space) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

/-- Polar disk map, definitionally the map in the tube axis condition. -/
def polarMap (θ : ℝ → ℝ) (β : ℝ) (x : Space) : Fin 3 → ℝ :=
  ![Real.sin (θ (radius x)) * ((x 0 * Real.cos β - x 1 * Real.sin β) / radius x),
    Real.sin (θ (radius x)) * ((x 0 * Real.sin β + x 1 * Real.cos β) / radius x),
    Real.cos (θ (radius x))]

private lemma radius_sq (x : Space) : radius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Polar factors cancel against the linear transverse coordinates. This identity
includes the axis itself, where both transverse coordinates vanish. -/
lemma polarMap_eq (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) (β : ℝ) (x : Space) :
    polarMap (theta m b twist u) β x =
      let z := axial u (x 0 ^ 2 + x 1 ^ 2)
      let a := (1 - z) / poleScale m b twist u (x 0 ^ 2 + x 1 ^ 2)
      ![a * (x 0 * Real.cos β - x 1 * Real.sin β),
        a * (x 0 * Real.sin β + x 1 * Real.cos β), z] := by
  unfold polarMap
  rw [sin_theta hm hb h, cos_theta hm hb h, radius_sq]
  by_cases hr : radius x = 0
  · have hh := radius_sq x
    rw [hr] at hh
    have hx : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have hy : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    simp [hx, hy, hr]
  · have hp := poleScale_pos m b twist u (x 0 ^ 2 + x 1 ^ 2)
    funext i
    fin_cases i <;> simp <;> field_simp

/-- Smoothness through the whole axis for every fixed azimuthal offset. -/
theorem axis_regular (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) (β : ℝ) :
    ContDiff ℝ ∞ (polarMap (theta m b twist u) β) := by
  let g : Space → ℝ := fun x => x 0 ^ 2 + x 1 ^ 2
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hn : ∀ x, 0 ≤ g x := fun x => by unfold g; positivity
  have hz := smooth_axial_comp hm hb h hg hn
  have ha : ContDiff ℝ ∞ (fun x => (1 - axial u (g x)) / poleScale m b twist u (g x)) :=
    (contDiff_const.sub hz).div (smooth_poleScale_comp hm hb h hg hn)
      (fun x => (poleScale_pos m b twist u _).ne')
  rw [funext (polarMap_eq hm hb h β)]
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp
  · exact ha.mul (by fun_prop)
  · exact ha.mul (by fun_prop)
  · exact hz

/-- Full-profile regularity and decay needed for the two tube constructions. -/
theorem exists_theta (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ θ 0 = π ∧
      (∀ r : ℝ, 0 < r → θ r = Real.arccos (u (Real.log r))) ∧
      (∃ A > 0, ∀ r : ℝ, 1 ≤ r → |r * θ r| + |r^2 * deriv θ r| ≤ A) ∧
      (∀ β : ℝ, ContDiff ℝ ∞ (polarMap θ β)) := by
  obtain ⟨A, hA, htail⟩ := tail_bound hm hb h
  exact ⟨theta m b twist u, smooth_theta hm hb h, theta_zero ..,
    fun _ hr => theta_eq_arccos hm hb h hr,
    ⟨A, hA, fun r hr => htail r (zero_lt_one.trans_le hr)⟩, axis_regular hm hb h⟩

theorem deriv_theta_zero (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) :
    deriv (theta m b twist u) 0 = -(2 / poleScale m b twist u 0) := by
  have hs : ContDiff ℝ ∞ (fun r : ℝ => poleScale m b twist u (r^2)) :=
    smooth_poleScale_comp hm hb h (contDiff_id.pow 2) sq_nonneg
  have hd := (hs.differentiable (by simp) 0).hasDerivAt
  have hp := poleScale_pos m b twist u 0
  have hq := ((hasDerivAt_id' (0:ℝ)).div hd (by simpa using hp.ne')).arctan
  rw [show deriv (theta m b twist u) 0 = _ from ((hq.const_mul 2).const_sub π).deriv]
  simp
  field_simp

/-- The center expansion from Step 1.5, with strictly positive linear coefficient. -/
theorem theta_expansion (hm : 0 < m) (hb : 0 < b) (h : Escape.Full m b twist u) :
    ∃ c > 0, (fun r => theta m b twist u r - (π - c * r)) =O[𝓝 (0 : ℝ)] fun r => r^3 := by
  refine ⟨2 / poleScale m b twist u 0, div_pos (by norm_num) (poleScale_pos ..), ?_⟩
  have hz : iteratedDeriv 2 (theta m b twist u) 0 = 0 := by
    have he := iteratedDeriv_comp_neg 2 (theta m b twist u) 0
    rw [funext (theta_neg m b twist u), iteratedDeriv_const_sub (by norm_num),
      iteratedDeriv_neg, neg_zero, neg_one_sq, one_smul] at he
    linarith
  have ht := (taylor_isLittleO_univ (n := 3) (x₀ := 0)
    ((smooth_theta hm hb h).of_le (by simp))).isBigO
  simp only [sub_zero] at ht
  have hc := (Asymptotics.isBigO_refl (fun r : ℝ => r^3) (𝓝 0)).const_mul_left
    (iteratedDeriv 3 (theta m b twist u) 0 / 6)
  apply (ht.add hc).congr_left
  intro r
  rw [taylorWithinEval_succ _ 2, taylorWithinEval_succ _ 1, taylorWithinEval_succ _ 0,
    taylor_within_zero_eval]
  norm_num [Nat.factorial, iteratedDerivWithin_univ, hz, iteratedDeriv_one,
    deriv_theta_zero hm hb h]
  ring

end Nematic.AxisSmooth
