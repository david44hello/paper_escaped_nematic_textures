-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesLayer

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

def polar (b θ : ℝ) : Coord :=
  ![Real.sin θ * Real.cos b, Real.sin θ * Real.sin b, Real.cos θ]

lemma polar_unit (b θ : ℝ) : UnitVec (polar b θ) := by
  simp [UnitVec, polar]
  linear_combination Real.sin θ^2 * Real.sin_sq_add_cos_sq b + Real.sin_sq_add_cos_sq θ

@[simp] lemma polar_zero (b : ℝ) : polar b 0 = axial 1 := by simp [polar, axial]

/-- A meridian reaches every target, including the antipode. -/
theorem far_angles {v : Coord} (hv : UnitVec v) :
    ∃ α b : ℝ, α ∈ Icc 0 π ∧ polar b α = v := by
  let z : ℂ := ⟨v 0,v 1⟩
  let α := Real.arccos (v 2)
  have ht : (v 2)^2 ≤ 1 := by unfold UnitVec at hv; nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  have hc : Real.cos α = v 2 := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hs : Real.sin α = ‖z‖ := by
    rw [show α = Real.arccos (v 2) from rfl, Real.sin_arccos, Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply, z, sq]
    unfold UnitVec at hv
    linarith
  refine ⟨α,z.arg,⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩,?_⟩
  funext i
  fin_cases i <;> simp [polar, hc, hs, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, z]

def disk (β θ : ℝ) (x : Space) : Coord :=
  ![Real.sin θ * ((x 0 * Real.cos β - x 1 * Real.sin β) / radius x),
    Real.sin θ * ((x 0 * Real.sin β + x 1 * Real.cos β) / radius x), Real.cos θ]

@[simp] lemma disk_zero (β : ℝ) (x : Space) : disk β 0 x = axial 1 := by
  simp [disk, axial]

lemma disk_unit (β θ : ℝ) (x : Space) (h : radius x = 0 → θ = π) :
    UnitVec (disk β θ x) := by
  by_cases hr : radius x = 0
  · simp [UnitVec, disk, h hr]
  have hn : ((x 0 * Real.cos β - x 1 * Real.sin β) / radius x)^2 +
      ((x 0 * Real.sin β + x 1 * Real.cos β) / radius x)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_iff (by positivity), one_mul,
      radius, Real.sq_sqrt (by positivity)]
    linear_combination (x 0^2+x 1^2)*Real.sin_sq_add_cos_sq β
  simp [UnitVec, disk]
  linear_combination Real.sin θ^2 * hn + Real.sin_sq_add_cos_sq θ

/-- Smoothness of the *ideal* planar profile through its polar origin,
a separate ODE input (the third coordinate is ignored). -/
def AxisRegular (P : Profile) (β : ℝ) :=
  ContDiff ℝ ∞ (fun x : Space => disk β (P.θ (radius x)) x)

lemma radius_smooth {x : Space} (h : 0 < radius x) : ContDiffAt ℝ ∞ radius x := by
  have hp := Real.sqrt_pos.mp h
  unfold radius
  fun_prop (disch := positivity)

lemma disk_smooth (β : ℝ) {x : Space} {θ : Space → ℝ} (hr : 0 < radius x)
    (hθ : ContDiffAt ℝ ∞ θ x) :
    ContDiffAt ℝ ∞ (fun y => disk β (θ y) y) x := by
  have hh := radius_smooth hr
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [disk] <;> fun_prop (disch := positivity)

lemma cut_smooth_disk (P : Profile) (C : Cutoff) (β η : ℝ) (hp : AxisRegular P β) :
    ContDiff ℝ ∞ (fun x : Space => disk β (cut P C η (radius x)) x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases (radius_nn x).eq_or_lt with hr|hr
  · apply hp.contDiffAt.congr_of_eventuallyEq
    have h : η*radius x < 1/4 := by rw [← hr]; norm_num
    filter_upwards [(continuous_const.mul radius_cont).continuousAt.eventually
      (gt_mem_nhds h)] with y hy
    rw [(cut_small P C hy).1]
  · exact disk_smooth β hr ((cut_smooth P C η).contDiffAt.comp x (radius_smooth hr))

variable {L δ η : ℝ} (S : Taper L δ) (M : Distance L δ) (P : Profile) (C : Cutoff)
  (U : Switch)

def innerMap (β η : ℝ) (x : Space) : Coord :=
  if height x ∈ Ioo 0 L then disk β (cut P C η (radius x / scale S η (height x))) x
  else axial 1

def outerMap (α b : ℝ) (x : Space) : Coord := polar b (angle U δ α (M.d x))

def texture (β η α b : ℝ) (x : Space) : Coord :=
  innerMap S P C β η x + outerMap M U α b x - axial 1

lemma inner_off (β : ℝ) (hd : 0 < δ) (he : 0 < η) {x : Space}
    (h : δ^2/2 ≤ distSeg L x) : innerMap S P C β η x = axial 1 := by
  unfold innerMap
  split
  next hz =>
    rw [dist_eq (Ioo_subset_Icc_self hz)] at h
    have hw := scale_pos S hd he hz
    have hc : 1/2 ≤ η * (radius x / scale S η (height x)) := by
      rw [← mul_div_assoc, le_div_iff₀ hw, scale]
      have hh := mul_le_mul_of_nonneg_left (S.range _ hz).2 (show 0 ≤ η*δ^2 by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h he.le]
    rw [cut_large P C hc, disk_zero]
  rfl

lemma outer_smooth (α b : ℝ) (hd : 0 < δ) : ContDiff ℝ ∞ (outerMap M U α b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hl := (log_smooth δ hd (M.pos x)).comp x M.smooth.contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun y => angle U δ α (M.d y)) x :=
    contDiffAt_const.mul (U.smooth.contDiffAt.comp x hl)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [outerMap,polar] <;> fun_prop

lemma outer_off (α b : ℝ) (hd : 0 < δ) (hu : δ < 1) {x : Space}
    (h : distSeg L x ≤ 7/8*δ^2) : outerMap M U α b x = axial 1 := by
  have hc := coord_small hd hu (M.pos x) (by linarith [(abs_le.mp (M.approx x)).2])
  rw [outerMap, angle, U.small _ hc.le, mul_zero, polar_zero]

lemma far (β α b : ℝ) (hd : 0 < δ) (hu : δ < 1) (he : 0 < η) {x : Space}
    (h : upper δ ≤ distSeg L x) : texture S M P C U β η α b x = polar b α := by
  unfold upper at h
  have hc := coord_large hd hu (show δ ≤ M.d x by nlinarith [(abs_le.mp (M.approx x)).1])
  rw [texture, inner_off S P C β hd he (by nlinarith : δ^2/2 ≤ distSeg L x),
    outerMap, angle, U.large _ hc.le, mul_one, add_comm, add_sub_cancel_right]

def regular (L : ℝ) (x : Space) := radius x ≠ 0 ∨ (height x ≠ 0 ∧ height x ≠ L)

lemma inside_eventually (β : ℝ) (hd : 0 < δ) (he : 0 < η) {x : Space}
    (h : δ^2*S.s (height x)/2 < radius x) :
    innerMap S P C β η =ᶠ[𝓝 x] fun _ => axial 1 := by
  have hc : Continuous (fun y => δ^2*S.s (height y)/2) := by
    have hs := S.smooth.continuous
    fun_prop
  filter_upwards [isOpen_lt hc radius_cont |>.mem_nhds h] with y hy
  change δ^2*S.s (height y)/2 < radius y at hy
  unfold innerMap
  split
  next hz =>
    have hw := scale_pos S hd he hz
    have hh : 1/2 ≤ η * (radius y / scale S η (height y)) := by
      rw [← mul_div_assoc, le_div_iff₀ hw, scale]
      nlinarith [mul_le_mul_of_nonneg_left hy.le he.le]
    rw [cut_large P C hh, disk_zero]
  rfl

lemma disk_scale (a β : ℝ) (ha : 0 < a) (x : Space) (f : ℝ → ℝ) :
    disk β (f (radius (a⁻¹ • x))) (a⁻¹ • x) = disk β (f (radius x / a)) x := by
  have hr : radius (a⁻¹ • x) = radius x / a := by
    simp only [radius, PiLp.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  unfold disk
  rw [hr]
  simp only [PiLp.smul_apply, smul_eq_mul]
  by_cases hz : radius x = 0
  · simp [hz]
  funext i
  fin_cases i <;> simp <;> field_simp <;> ring_nf <;> simp

lemma inner_smooth (β : ℝ) (hd : 0 < δ) (he : 0 < η) (hp : AxisRegular P β)
    {x : Space} (hx : regular L x) :
    ContDiffAt ℝ ∞ (innerMap S P C β η) x := by
  by_cases hz : height x ∈ Ioo 0 L
  · have hw : ContDiffAt ℝ ∞ (fun y => (scale S η (height y))⁻¹ • y) x := by
      have h := (scale_smooth S η).contDiffAt.comp x (show ContDiffAt ℝ ∞ height x by
        unfold height; fun_prop)
      exact (h.inv (scale_pos S hd he hz).ne').smul contDiffAt_id
    apply ((cut_smooth_disk P C β η hp).contDiffAt.comp x hw).congr_of_eventuallyEq
    filter_upwards [height_cont.continuousAt.eventually (isOpen_Ioo.mem_nhds hz)] with y hy
    exact (ite_eq_left hy : innerMap S P C β η y = _).trans
      (disk_scale _ β (scale_pos S hd he hy) y (cut P C η)).symm
  have hh : δ^2*S.s (height x)/2 < radius x := by
    have hn := radius_nn x
    have ha : height x ≤ 0 ∨ L ≤ height x := by simp only [mem_Ioo] at hz; grind
    rcases ha with ha|ha
    · rw [S.left _ (by linarith)]
      rcases ha.eq_or_lt with e|e
      · rw [e, zero_div, mul_zero, zero_div]
        exact hn.lt_of_ne (Ne.symm (hx.resolve_right (fun h => h.1 e)))
      · exact lt_of_lt_of_le (div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos e hd)) (by norm_num)) hn
    · rw [S.right _ (by linarith)]
      rcases ha.eq_or_lt with e|e
      · rw [e, sub_self, zero_div, mul_zero, zero_div]
        exact hn.lt_of_ne (Ne.symm (hx.resolve_right (fun h => h.2 e.symm)))
      · exact lt_of_lt_of_le (div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by linarith) hd))
          (by norm_num)) hn
  exact contDiffAt_const.congr_of_eventuallyEq (inside_eventually S P C β hd he hh)

theorem smooth (β α b : ℝ) (hd : 0 < δ) (he : 0 < η) (hp : AxisRegular P β)
    (x : Space) (hx : regular L x) :
    ContDiffAt ℝ ∞ (texture S M P C U β η α b) x :=
  ((inner_smooth S P C β hd he hp hx).add (outer_smooth M U α b hd).contDiffAt).sub
    contDiffAt_const

theorem unit (β α b : ℝ) (hd : 0 < δ) (hu : δ < 1) (he : 0 < η) (x : Space) :
    UnitVec (texture S M P C U β η α b x) := by
  unfold texture
  rcases le_total (δ^2/2) (distSeg L x) with h|h
  · rw [inner_off S P C β hd he h, add_comm, add_sub_cancel_right]
    exact polar_unit .. 
  rw [outer_off M U α b hd hu (by nlinarith : distSeg L x ≤ 7/8*δ^2), add_sub_cancel_right]
  unfold innerMap
  split
  · exact disk_unit _ _ _ (by intro hr; rw [hr, zero_div, cut_zero])
  · simp [UnitVec, axial]
end Nematic.Tubes
