-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.ColloidCurrent
public import Nematic.ColloidPolar

@[expose] public section

noncomputable section
open Filter Set MeasureTheory Metric Matrix
open scoped Real Topology ContDiff
namespace Nematic
namespace Colloid

/-! On an open spherical shell the radial hedgehog realizes the full flux
and the length bound exactly, independently of any degree or trace input.
We also use its flux to derive the degree normalization. This local
witness makes no far-field claim. -/

theorem scaled_derivative {f : Space → ℝ} {x : Space} (hf : DifferentiableAt ℝ f x)
    (i j : Fin 3) : derivativeMatrix (scaledPosition f) x i j =
      f x * (if i = j then 1 else 0) +
      x i * fderiv ℝ f x (EuclideanSpace.single j 1) := by
  have hp : HasFDerivAt (fun y : Space => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  change fderiv ℝ (f * (fun y : Space => y i)) x (EuclideanSpace.single j 1) = _
  rw [(hf.hasFDerivAt.mul hp).fderiv]
  change f x * (EuclideanSpace.single j (1 : ℝ)) i + x i * _ = _
  rw [PiLp.single_apply]
  rfl

/-- The terms involving derivatives of f disappear from all three
scalar triple products because they are parallel to the position vector. -/
theorem scaled_current {f : Space → ℝ} {x : Space} (hf : DifferentiableAt ℝ f x) :
    bcl (scaledPosition f) x = f x ^ 3 • x := by
  ext i
  fin_cases i <;>
    simp [bcl, topVector, cross_apply, dotProduct, Fin.sum_univ_succ,
      scaled_derivative hf, scaledPosition] <;> ring

theorem hedgehog_unit {x : Space} (hx : x ≠ 0) :
    ‖(WithLp.toLp 2 (hedgehog x) : Space)‖ = 1 := by
  change ‖‖x‖⁻¹ • x‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem hedgehog_current {x : Space} (hx : x ≠ 0) :
    bcl hedgehog x = (‖x‖⁻¹)^3 • x := by
  apply scaled_current
  exact ((differentiableAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx))

theorem hedgehog_mass {x : Space} (hx : x ≠ 0) :
    ‖bcl hedgehog x‖ = 1 / ‖x‖^2 := by
  rw [hedgehog_current hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

theorem unit_area : area.real univ = 4 * π := by
  rw [Measure.toSphere_real_apply_univ, Measure.real, EuclideanSpace.volume_ball_fin_three]
  norm_num [Space, ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
  ring

theorem hedgehog_flux {r : ℝ} (hr : 0 < r) :
    r^2 * (∫ u : Direction, inner ℝ (bcl hedgehog (ray 0 r u)) (u : Space) ∂area) =
      4 * π := by
  have h (u : Direction) : inner ℝ (bcl hedgehog (ray 0 r u)) (u : Space) = 1 / r^2 := by
    have hnorm : ‖ray 0 r u‖ = r := by simpa using ray_dist 0 hr u
    rw [hedgehog_current (norm_ne_zero_iff.mp (hnorm.symm ▸ hr.ne' : ‖ray 0 r u‖ ≠ 0)), hnorm,
      real_inner_smul_left, ray, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, direction_norm]
    field_simp
  simp_rw [h]
  rw [integral_const, unit_area, smul_eq_mul]
  field_simp

/-- Both sides of the shell length estimate are strictly positive and
equal, computed from the actual derivatives of x / ‖x‖. -/
theorem shell_witness {R D : ℝ} (hR : 0 < R) (hD : R < D) :
    (∫ x in {x : Space | ‖x‖ ∈ Ioo R D}, ‖bcl hedgehog x‖) / (4 * π) = D - R ∧
    0 < D - R := by
  refine ⟨?_, sub_pos.mpr hD⟩
  let f := (Ioo R D).indicator (fun r : ℝ => 1 / r^2)
  have he : (∫ x in {x : Space | ‖x‖ ∈ Ioo R D}, ‖bcl hedgehog x‖) =
      ∫ x : Space, f ‖x‖ := by
    have hm : MeasurableSet {x : Space | ‖x‖ ∈ Ioo R D} :=
      measurableSet_Ioo.preimage continuous_norm.measurable
    rw [← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : ‖x‖ ∈ Ioo R D
    · have hx : x ≠ 0 := norm_pos_iff.mp (hR.trans h.1)
      rw [indicator_of_mem (show x ∈ {x : Space | ‖x‖ ∈ Ioo R D} from h), hedgehog_mass hx]
      simp only [f, indicator_of_mem h]
    · rw [indicator_of_notMem (show x ∉ {x : Space | ‖x‖ ∈ Ioo R D} from h)]
      simp only [f, indicator_of_notMem h]
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
  have hw : (∫ r in Ioi (0 : ℝ), r^2 • f r) = D - R := by
    have hw : EqOn (fun r : ℝ => r^2 • f r) ((Ioo R D).indicator (fun _ => 1 : ℝ → ℝ))
        (Ioi 0) := by
      intro r hr
      have hr' : 0 < r := hr
      by_cases h : r ∈ Ioo R D
      · simp only [f, indicator_of_mem h, smul_eq_mul]
        field_simp
      · simp [f, indicator_of_notMem h]
    rw [setIntegral_congr_fun measurableSet_Ioi hw, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (show Ioo R D ⊆ Ioi 0 from fun _ hx => hR.trans hx.1),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hD.le, mul_one]
  have harea := unit_area
  rw [Measure.toSphere_real_apply_univ, hdim] at harea
  rw [he, integral_fun_norm_addHaar, hdim, show 3 - 1 = (2 : ℕ) from rfl, hw,
    ← smul_assoc, nsmul_eq_mul, harea, smul_eq_mul]
  field_simp

theorem translate_current (f : Space → Coord) (c x : Space) :
    bcl (fun y => f (y - c)) x = bcl f (x - c) := by
  have h : derivativeMatrix (fun y => f (y - c)) x = derivativeMatrix f (x - c) := by
    ext i j
    simp only [derivativeMatrix, Matrix.of_apply, fderiv_comp_sub (f := fun z => f z i)]
  rw [bcl, h]
  rfl

theorem radial_degree {deg : Degree} (hdeg : DegreeFormula deg) (c : Space) {r : ℝ}
    (hr : 0 < r) : deg.val (ball c r) (radial c r) = 1 := by
  let f := fun y => hedgehog (y - c)
  have hn {x : Space} (hx : x ∈ sphere c r) : ‖x - c‖ = r := by
    rwa [mem_sphere, dist_eq_norm] at hx
  have hne {x : Space} (hx : x ∈ sphere c r) : x - c ≠ 0 :=
    norm_pos_iff.mp ((hn hx).symm ▸ hr : 0 < ‖x - c‖)
  have he : EqOn (radial c r) f (frontier (ball c r)) := by
    rw [frontier_ball c hr.ne']
    intro x hx
    funext i
    simp [f, hedgehog, scaledPosition, radial, hn hx, div_eq_mul_inv, mul_comm]
  have hsm : ∀ x ∈ sphere c r, ContDiffAt ℝ ∞ f x := by
    intro x hx
    have hdiff : ContDiffAt ℝ ∞ (fun y : Space => y - c) x :=
      contDiffAt_id.sub contDiffAt_const
    apply contDiffAt_pi.mpr
    intro i
    exact ((hdiff.norm ℝ (hne hx)).inv (norm_ne_zero_iff.mpr (hne hx))).mul
      ((contDiffAt_piLp 2).mp hdiff i)
  have h := hdeg f c r hr (fun _ hx => hedgehog_unit (hne hx)) hsm
  have htrans (u : Direction) : bcl f (ray c r u) = bcl hedgehog (ray 0 r u) := by
    rw [show f = (fun y => hedgehog (y - c)) from rfl, translate_current]
    simp [ray]
  simp_rw [htrans] at h
  rw [hedgehog_flux hr] at h
  rw [deg.congr he]
  have hd : (deg.val (ball c r) f : ℝ) = 1 := by
    apply mul_left_cancel₀ (show 4 * π ≠ 0 by positivity)
    rw [← h, mul_one]
  exact_mod_cast hd

end Colloid
end Nematic
