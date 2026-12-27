-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.RadialWitnessField

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Real
open scoped Topology Matrix ContDiff
namespace Nematic.RadialWitness

open Global PhysicalScale

/-- Dirichlet integral of the polar angle. -/
def D (θ : Space → ℝ) := ∫ x, ‖fderiv ℝ θ x‖ ^ 2

/-- Total transverse mass, independent of frequency. -/
def I (θ : Space → ℝ) := ∫ x, sin (θ x) ^ 2

variable {θ : Space → ℝ}

/-- The squared Frobenius norm is the sum of the squares of the nine
Cartesian derivatives by `classical_gradient`. -/
theorem integral_frob (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (w : ℝ) :
    (∫ x, frob ((field θ w).G x)) = D θ + w ^ 2 * I θ := by
  simp only [frob_eq]
  rw [integral_add (grad_integrable hs hc) ((sin_integrable hs hc).const_mul _),
    integral_const_mul]
  rfl

/-- Integration by parts in a transverse direction. No support condition
is needed on the phase factor, since the angle is compactly supported. -/
private theorem lateral (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (j : Fin 3) {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    (hz : ∀ x, fderiv ℝ g x (axisVector j) = 0) :
    Integrable (fun x => slope θ x j * g x) ∧ (∫ x, slope θ x j * g x) = 0 := by
  have h₁ : Integrable (fun x => fderiv ℝ θ x (axisVector j) * g x) :=
    Continuous.integrable_of_hasCompactSupport
      (((hs.continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.continuous)
      (hc.fderiv_apply ℝ (axisVector j)).mul_right
  have h₂ : Integrable (fun x => θ x * fderiv ℝ g x (axisVector j)) := by simp [hz]
  have h₃ : Integrable (fun x => θ x * g x) :=
    (hs.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
    (fun x _ => hs.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  refine ⟨h₁, ?_⟩
  simpa [slope, hz, eq_comm] using hi

theorem twist_integrable (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (w : ℝ) :
    Integrable (twist (field θ w)) := by
  have he : chiral (field θ w) 1 1 = twist (field θ w) := by
    funext x
    simp [chiral]
  rw [← he]
  exact (decay hs hc w 1 1 1 1).chiral_int

/-- The integral of the genuine laboratory expression n · curl n. -/
theorem integral_twist (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (w : ℝ) :
    (∫ x, twist (field θ w) x) = -w * I θ := by
  have hp : ContDiff ℝ ∞ (fun x : Space => w * x 2) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  obtain ⟨h₀, he₀⟩ := lateral hs hc 0 hp.sin (by
    intro x
    rw [(phase_deriv w x).sin.fderiv]
    simp [EuclideanSpace.proj, axisVector])
  obtain ⟨h₁, he₁⟩ := lateral hs hc 1 hp.cos (by
    intro x
    rw [(phase_deriv w x).cos.fderiv]
    simp [EuclideanSpace.proj, axisVector])
  have hsub : Integrable (fun x => slope θ x 0 * sin (w * x 2) -
      slope θ x 1 * cos (w * x 2)) := h₀.sub h₁
  simp only [twist_density]
  rw [integral_sub hsub ((sin_integrable hs hc).const_mul _),
    integral_sub h₀ h₁, he₀, he₁, integral_const_mul]
  simp [I]

theorem integral_axial (θ : Space → ℝ) (w : ℝ) :
    (∫ x, 1 - ((field θ w).n x 2) ^ 2) = I θ := by
  unfold I
  apply integral_congr_ae
  filter_upwards with x
  rw [field_n]
  change 1 - cos (θ x) ^ 2 = sin (θ x) ^ 2
  linarith [sin_sq_add_cos_sq (θ x)]

/-- At K₁ = K₂ = K₃ = K₂₄ = 1 the elastic density is half the
Dirichlet density. Null cancellation then gives the unshifted E₂. -/
theorem elastic_eq (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (w : ℝ) :
    E₂ (field θ w) 1 1 1 = (D θ + w ^ 2 * I θ) / 2 := by
  have hz := (decay hs hc w 1 1 1 1).null_zero
  rw [← (homogeneous hs hc w).energy_eq hz 1 1 1 1, Global.energy]
  simp only [energy_lab, sub_self, zero_div, zero_mul, add_zero]
  rw [integral_const_mul, integral_frob hs hc]
  ring

theorem chiral_eq (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (w q : ℝ) :
    E₁ (field θ w) 1 q = -q * w * I θ := by
  unfold E₁ chiral
  rw [integral_const_mul, integral_twist hs hc]
  ring

theorem aligning_eq (θ : Space → ℝ) (w H : ℝ) :
    E₀ (field θ w) 1 H = H ^ 2 / 2 * I θ := by
  unfold E₀ aligning
  rw [one_mul, integral_const_mul, integral_axial]

/-- All three terms are the physical energies at fixed material parameters. -/
theorem frequency_energy (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (w q H : ℝ) :
    delta (field θ w) 1 1 1 q 1 H =
      (D θ + w ^ 2 * I θ) / 2 - q * w * I θ + H ^ 2 / 2 * I θ := by
  rw [delta, elastic_eq hs hc, chiral_eq hs hc, aligning_eq]
  ring

/-- No symmetry, normalization, or integral conditions are imposed. -/
structure Angle (θ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  compact : HasCompactSupport θ
  nonzero : θ ≠ 0
  range : ∀ x, θ x ∈ Ico 0 (π / 2)

theorem D_pos (h : Angle θ) : 0 < D θ := by
  have hex : ∃ x, fderiv ℝ θ x ≠ 0 := by
    by_contra! he
    obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr h.compact.isCompact.ne_univ
    apply h.nonzero
    ext x
    exact (is_const_of_fderiv_eq_zero (h.smooth.differentiable (by simp)) he x y).trans
      (image_eq_zero_of_notMem_tsupport hy)
  obtain ⟨x, hx⟩ := hex
  have hd : Continuous (fun x => ‖fderiv ℝ θ x‖ ^ 2) :=
    (h.smooth.continuous_fderiv (by simp)).norm.pow 2
  apply hd.integral_pos_of_hasCompactSupport_nonneg_ne_zero _ (fun _ => sq_nonneg _)
    (x := x) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  exact (h.compact.fderiv ℝ).comp_left (g := fun f : Space →L[ℝ] ℝ => ‖f‖ ^ 2) (by simp)

theorem I_pos (h : Angle θ) : 0 < I θ := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h.nonzero
  have ht := sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (h.range x).1 (Ne.symm hx))
    (by linarith [(h.range x).2, pi_pos])
  have hd : Continuous (fun x => sin (θ x) ^ 2) := h.smooth.sin.continuous.pow 2
  apply hd.integral_pos_of_hasCompactSupport_nonneg_ne_zero _ (fun _ => sq_nonneg _)
    (x := x) (pow_ne_zero 2 ht.ne')
  exact h.compact.comp_left (g := fun t => sin t ^ 2) (by simp)

/-- A concrete choice, equal to one on the unit ball and zero outside radius two. -/
def bump : ContDiffBump (0 : Space) := ⟨1, 2, zero_lt_one, by norm_num⟩

theorem bump_angle : Angle bump := by
  refine ⟨bump.contDiff, bump.hasCompactSupport, ?_, fun x => ⟨bump.nonneg, ?_⟩⟩
  · have h : bump 0 = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
    exact fun he => one_ne_zero (h.symm.trans (congrFun he 0))
  · exact lt_of_le_of_lt bump.le_one (by linarith [pi_gt_three])

end Nematic.RadialWitness
