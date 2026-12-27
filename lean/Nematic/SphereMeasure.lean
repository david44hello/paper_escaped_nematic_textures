-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Square

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology Pointwise RealInnerProductSpace

namespace Nematic.Sphere

/-! The spherical area used here is obtained from three-dimensional volume by
Mathlib's cone construction. Rotation invariance gives both the 45° symmetry
for `square_ratio` and, by differentiation, a recurrence for the moments of the
first coordinate. Polynomial approximation then gives its integration formula. -/

def coord (i : Fin 3) (p : Point) : ℝ := p.val i

@[fun_prop] theorem continuous_coord (i : Fin 3) : Continuous (coord i) :=
  (PiLp.continuous_apply _ _ i).comp continuous_subtypeVal

theorem integrable {f : Point → ℝ} (hf : Continuous f) : Integrable f area :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem norm_one (p : Point) : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property

theorem sq_sum (p : Point) :
    coord 0 p ^ 2 + coord 1 p ^ 2 + coord 2 p ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq p.val
  rw [norm_one, one_pow] at h
  simpa [coord, Fin.sum_univ_succ, add_assoc] using h.symm

/-- Restrict an orthogonal transformation to the unit sphere. -/
def act (e : Space ≃ₗᵢ[ℝ] Space) (p : Point) : Point :=
  ⟨e p.val, mem_sphere_zero_iff_norm.mpr ((e.norm_map _).trans (norm_one p))⟩

/-- The cone defining spherical area commutes with every orthogonal transformation. -/
theorem act_preserving (e : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (act e) area area := by
  have hc : Continuous (act e) :=
    (e.continuous.comp continuous_subtypeVal).subtype_mk _
  refine ⟨hc.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hc.measurable hs, Measure.toSphere_apply' _ (hc.measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  rw [← e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding
    (Ioo (0 : ℝ) 1 • (Subtype.val '' s))]
  congr 1
  ext v
  constructor
  · rintro ⟨r, hr, _, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨act e p, hp, rfl⟩, (map_smul e r p.val).symm⟩
  · intro h
    change e v ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' s) at h
    rcases h with ⟨r, hr, _, ⟨p, hp, rfl⟩, he⟩
    have hinv : act e (act e.symm p) = p := Subtype.ext (e.apply_symm_apply _)
    refine ⟨r, hr, _, ⟨act e.symm p, show act e (act e.symm p) ∈ s by rwa [hinv], rfl⟩, ?_⟩
    apply e.injective
    change e (r • e.symm p.val) = e v
    rw [map_smul, e.apply_symm_apply]
    exact he

/-- Clockwise planar rotation, fixing the third coordinate. -/
def rotation (c s : ℝ) (h : c^2 + s^2 = 1) : Space ≃ₗᵢ[ℝ] Space :=
  let R : Space →ₗᵢ[ℝ] Space :=
    { toFun := fun v => !₂[c * v 0 + s * v 1, c * v 1 - s * v 0, v 2]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro r x
        ext i
        fin_cases i <;> simp <;> ring
      norm_map' := by
        intro v
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simp [Fin.sum_univ_succ]
        linear_combination (v 0 ^ 2 + v 1 ^ 2) * h }
  R.toLinearIsometryEquiv rfl

def rot45 := act (rotation (√2)⁻¹ (√2)⁻¹ (by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num))

theorem rot45_preserving : MeasurePreserving rot45 area area := act_preserving _

theorem rot45_x (p : Point) :
    coord 0 (rot45 p) = (coord 0 p + coord 1 p) / √2 := by
  change (√2)⁻¹ * coord 0 p + (√2)⁻¹ * coord 1 p = _
  ring

theorem rot45_y (p : Point) :
    coord 1 (rot45 p) = (coord 1 p - coord 0 p) / √2 := by
  change (√2)⁻¹ * coord 1 p - (√2)⁻¹ * coord 0 p = _
  ring

theorem integral_abs_pos : 0 < ∫ p, |coord 0 p| ∂area := by
  let p : Point := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  exact (continuous_coord 0).abs.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun q => abs_nonneg _) (x := p) (by simp [coord, p])

/-- The limiting ratio in Section 8 on the actual unit sphere in three dimensions. -/
theorem abs_ratio :
    (∫ p, min |coord 0 p| |coord 1 p| ∂area) / (∫ p, |coord 0 p| ∂area) = 2 - √2 :=
  square_ratio area (coord 0) (coord 1) (integrable (continuous_coord 0))
    (integrable (continuous_coord 1)) rot45 rot45_preserving rot45_x rot45_y integral_abs_pos

theorem area_univ : area.real univ = 4 * π := by
  rw [Measure.toSphere_real_apply_univ, measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp [Space, ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  ring

theorem integral_act (e : Space ≃ₗᵢ[ℝ] Space) {f : Point → ℝ} (hf : Continuous f) :
    (∫ p, f (act e p) ∂area) = ∫ p, f p ∂area := by
  rw [← integral_map (act_preserving e).measurable.aemeasurable hf.aestronglyMeasurable,
    (act_preserving e).map_eq]

/-- Differentiate the integral of y f(x) along the planar rotation.
On a compact parameter interval the continuous derivative is uniformly bounded. -/
private theorem rotation_deriv {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ u, HasDerivAt f (g u) u) :
    (∫ p, coord 1 p ^ 2 * g (coord 0 p) - coord 0 p * f (coord 0 p) ∂area) = 0 := by
  let X (t : ℝ) (p : Point) := Real.cos t * coord 0 p + Real.sin t * coord 1 p
  let Y (t : ℝ) (p : Point) := Real.cos t * coord 1 p - Real.sin t * coord 0 p
  let F (t : ℝ) (p : Point) := Y t p * f (X t p)
  let D (t : ℝ) (p : Point) := Y t p ^ 2 * g (X t p) - X t p * f (X t p)
  have hc (t : ℝ) : Continuous (F t) := by unfold F X Y; fun_prop
  have hD : Continuous D.uncurry := by unfold Function.uncurry D X Y; fun_prop
  have hdiff (p : Point) (t : ℝ) : HasDerivAt (fun u => F u p) (D t p) t := by
    have dx : HasDerivAt (fun u => X u p) (Y t p) t := by
      convert ((Real.hasDerivAt_cos t).mul_const (coord 0 p)).add
        ((Real.hasDerivAt_sin t).mul_const (coord 1 p)) using 1
      unfold Y
      ring
    have dy : HasDerivAt (fun u => Y u p) (-X t p) t := by
      convert ((Real.hasDerivAt_cos t).mul_const (coord 1 p)).sub
        ((Real.hasDerivAt_sin t).mul_const (coord 0 p)) using 1
      unfold X
      ring
    convert dy.mul ((hd (X t p)).comp t dx) using 1
    · rfl
    · simp only [D, Function.comp_apply]
      ring
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod
    (isCompact_univ (X := Point))).bddAbove_image hD.norm.continuousOn
  have hbound : ∀ᵐ p ∂area, ∀ t ∈ Icc (-1 : ℝ) 1, ‖D t p‖ ≤ M :=
    ae_of_all _ fun p t ht => hM ⟨(t, p), ⟨ht, mem_univ _⟩, rfl⟩
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (x₀ := 0) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t => (hc t).aestronglyMeasurable) (integrable (hc 0))
    (by apply Continuous.aestronglyMeasurable; unfold D X Y; fun_prop)
    hbound (integrable_const M) (ae_of_all _ fun p t _ => hdiff p t)).2
  have hinv : (fun t => ∫ p, F t p ∂area) =
      fun _ : ℝ => ∫ p, coord 1 p * f (coord 0 p) ∂area := by
    funext t
    exact integral_act (rotation (Real.cos t) (Real.sin t) (Real.cos_sq_add_sin_sq t))
      (f := fun p => coord 1 p * f (coord 0 p)) (by fun_prop)
  rw [hinv] at hder
  simpa [D, X, Y] using hder.unique (hasDerivAt_const (0 : ℝ) _)

/-- Spherical integration by parts in the first coordinate. -/
theorem integrate_deriv {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ u, HasDerivAt f (g u) u) :
    (∫ p, (1 - coord 0 p ^ 2) * g (coord 0 p) - 2 * coord 0 p * f (coord 0 p) ∂area) = 0 := by
  let H (i : Fin 3) (p : Point) :=
    coord i p ^ 2 * g (coord 0 p) - coord 0 p * f (coord 0 p)
  have hc (i : Fin 3) : Continuous (H i) := by unfold H; fun_prop
  have h₁ : (∫ p, H 1 p ∂area) = 0 := rotation_deriv hf hg hd
  have h₂ : (∫ p, H 2 p ∂area) = 0 :=
    (integral_act (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.swap (1 : Fin 3) 2)) (hc 1)).trans h₁
  have heq (p : Point) : (1 - coord 0 p ^ 2) * g (coord 0 p) -
      2 * coord 0 p * f (coord 0 p) = H 1 p + H 2 p := by
    unfold H
    linear_combination -g (coord 0 p) * sq_sum p
  simp_rw [heq]
  rw [integral_add (integrable (hc 1)) (integrable (hc 2)), h₁, h₂, add_zero]

private theorem moment_step (n : ℕ) :
    ((n : ℝ) + 1) * (∫ p, coord 0 p ^ n ∂area) -
      ((n : ℝ) + 3) * (∫ p, coord 0 p ^ (n+2) ∂area) = 0 := by
  have h := integrate_deriv (f := fun u => u ^ (n+1))
    (g := fun u => ((n : ℝ) + 1) * u ^ n) (by fun_prop) (by fun_prop)
    (fun u => by simpa using hasDerivAt_pow (n+1) u)
  have heq (x : ℝ) : (1 - x^2) * (((n : ℝ) + 1) * x^n) - 2*x*x^(n+1) =
      ((n : ℝ) + 1) * x^n - ((n : ℝ) + 3) * x^(n+2) := by ring
  simp_rw [heq] at h
  rw [integral_sub (integrable (by fun_prop)) (integrable (by fun_prop)),
    integral_const_mul, integral_const_mul] at h
  exact h

private theorem moment (n : ℕ) :
    (∫ p, coord 0 p ^ n ∂area) = 2 * π * ∫ u in (-1:ℝ)..1, u ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [pow_zero, integral_const, area_univ, smul_eq_mul, intervalIntegral.integral_const]
    ring
  | one =>
    have h := integrate_deriv (f := fun _ => 1) (g := fun _ => 0)
      continuous_const continuous_const (fun u => hasDerivAt_const u 1)
    simp only [mul_zero, mul_one, zero_sub, integral_neg, integral_const_mul] at h
    rw [integral_pow]
    norm_num
    linarith
  | more n ih _ =>
    have h := moment_step n
    rw [ih, integral_pow] at h
    rw [integral_pow]
    have heq : (-1:ℝ) ^ (n + 2 + 1) = (-1:ℝ) ^ (n + 1) := by
      rw [show n + 2 + 1 = n + 1 + 2 by omega, pow_add]
      norm_num
    rw [heq, one_pow, Nat.cast_add, Nat.cast_ofNat]
    rw [one_pow, ← mul_assoc, mul_comm ((n : ℝ) + 1), mul_assoc,
      mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)] at h
    rw [show (n : ℝ) + 2 + 1 = (n : ℝ) + 3 by ring, ← mul_div_assoc,
      eq_div_iff (by positivity : (n : ℝ) + 3 ≠ 0)]
    linarith

private theorem polynomial_integral (P : Polynomial ℝ) :
    (∫ p, P.eval (coord 0 p) ∂area) = 2 * π * ∫ u in (-1:ℝ)..1, P.eval u := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp_rw [Polynomial.eval_add]
    rw [integral_add (integrable (by fun_prop)) (integrable (by fun_prop)),
      intervalIntegral.integral_add (P.continuous.intervalIntegrable _ _)
        (Q.continuous.intervalIntegrable _ _), hP, hQ, mul_add]
  | monomial n a =>
    simp_rw [Polynomial.eval_monomial]
    rw [integral_const_mul, intervalIntegral.integral_const_mul, moment]
    ring

theorem coord_mem (i : Fin 3) (p : Point) : coord i p ∈ Icc (-1 : ℝ) 1 := by
  have h := PiLp.norm_apply_le p.val i
  rw [norm_one, Real.norm_eq_abs] at h
  exact abs_le.mp h

/-- The area measure pushed forward by the first coordinate integrates
continuous functions as 2π times Lebesgue measure on [-1,1]. -/
theorem integral_coord {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ p, f (coord 0 p) ∂area) = 2 * π * ∫ u in (-1:ℝ)..1, f u := by
  apply eq_of_forall_dist_le
  intro ε hε
  let δ := ε / (8 * π)
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn δ
    (by unfold δ; positivity)
  have hs : ‖∫ p, P.eval (coord 0 p) - f (coord 0 p) ∂area‖ ≤ δ * area.real univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun p =>
      (Real.norm_eq_abs _).trans_le (hP _ (coord_mem 0 p)).le)
  have hi : ‖∫ u in (-1:ℝ)..1, P.eval u - f u‖ ≤ δ * |(1:ℝ) - (-1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
    exact (Real.norm_eq_abs _).trans_le (hP u (Ioc_subset_Icc_self hu)).le
  rw [integral_sub (integrable (by fun_prop)) (integrable (by fun_prop)),
    area_univ, Real.norm_eq_abs] at hs
  rw [intervalIntegral.integral_sub (P.continuous.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 - -1)] at hi
  refine (dist_triangle _ (∫ p, P.eval (coord 0 p) ∂area) _).trans ?_
  rw [dist_comm, Real.dist_eq, Real.dist_eq]
  refine (add_le_add hs ?_).trans (show δ * (4 * π) + 2 * π * (δ * (1 - -1)) ≤ ε by
    unfold δ
    field_simp
    linarith)
  rw [polynomial_integral, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

end Nematic.Sphere
