-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Cylinder
public import Nematic.ColloidCurrent

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology ContDiff Matrix InnerProductSpace

namespace Nematic.Extension

open Cylinder Flux RelativeDegree

theorem horizontal_embed (z : ℝ) (y : Plane) : horizontal (embed (z,y)) = y :=
  congrArg Prod.snd (split_embed (z,y))

theorem radius_sq (x : Space) : radius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [radius, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

theorem radius_wall {R : ℝ} (hr : 0 < R) (z : ℝ) (p : RelativeDegree.Circle) :
    radius (wallPoint R z p) = R := by
  rw [radius, wallPoint, horizontal_embed, rim_norm hr]

theorem radial_wall {R : ℝ} (hr : 0 < R) (w c s z : ℝ) (p : RelativeDegree.Circle) :
    radial w c s (wallPoint R z p) = latitude w c s p := by
  funext i
  rw [radial, radius_wall hr]
  fin_cases i <;> simp [latitude, wallPoint, rim, embed] <;> left <;> field_simp

theorem radial_trace {R L w c s : ℝ} {d : Director} (hr : 0 < R)
    (ht : WallTrace R L w c s d) :
    ∀ᵐ z ∂dz L, ∀ᵐ p ∂arc,
      d.tr (wallPoint R z p) = radial w c s (wallPoint R z p) := by
  filter_upwards [ht] with z hz
  filter_upwards [hz] with p hp
  exact hp.trans (radial_wall hr w c s z p).symm

theorem radial_unit {w c s : ℝ} (hw : w ^ 2 ≤ 1) (hcs : c ^ 2 + s ^ 2 = 1)
    {x : Space} (hx : 0 < radius x) :
    radial w c s x ⬝ᵥ radial w c s x = 1 := by
  rw [dotProduct, Fin.sum_univ_three, ← sq, ← sq, ← sq]
  simp [radial, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hw)]
  have h : (c * x 0 - s * x 1) ^ 2 + (s * x 0 + c * x 1) ^ 2 = radius x ^ 2 := by
    rw [radius_sq]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * hcs
  field_simp
  linear_combination (1 - w ^ 2) * h

/-- The angular covector, before division by the squared radius. -/
def angular (x : Space) : Coord := ![-x 1, x 0, 0]

/-- The tangent to the rotated latitude, rescaled by the radius. -/
def tangent (w c s : ℝ) (x : Space) : Coord :=
  ![√(1-w^2) * (-(c * x 1 + s * x 0)),
    √(1-w^2) * (c * x 0 - s * x 1), 0]

private theorem inv_radius_deriv {x : Space} (hx : 0 < radius x) :
    HasFDerivAt (fun y => (radius y)⁻¹)
      ((-(radius x ^ 2)⁻¹) •
        ((1 / (2 * radius x)) • (2 • (innerSL ℝ (horizontal x)).comp horizontal))) x := by
  have h : HasFDerivAt radius
      ((1 / (2 * radius x)) • (2 • (innerSL ℝ (horizontal x)).comp horizontal)) x := by
    have hne : ‖horizontal x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
    have hh := (horizontal.hasFDerivAt (x := x)).norm_sq.sqrt hne
    simp only [Real.sqrt_sq (norm_nonneg _)] at hh
    exact hh
  exact (hasDerivAt_inv hx.ne').comp_hasFDerivAt x h

private theorem inv_radius_apply {x : Space} (hx : 0 < radius x) (v : Space) :
    fderiv ℝ (fun y => (radius y)⁻¹) x v =
      -(x 0 * v 0 + x 1 * v 1) / radius x ^ 3 := by
  have hinner : ⟪horizontal x, horizontal v⟫_ℝ = x 0 * v 0 + x 1 * v 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two]
    change v 0 * x 0 + v 1 * x 1 = _
    ring
  rw [(inv_radius_deriv hx).fderiv]
  change -(radius x ^ 2)⁻¹ * (1 / (2 * radius x) *
    (2 • ⟪horizontal x, horizontal v⟫_ℝ)) = _
  rw [hinner, two_smul]
  ring

private theorem rotated_deriv {x : Space} (hx : 0 < radius x) (a b k : ℝ) (v : Space) :
    fderiv ℝ (fun y : Space => k * ((a * y 0 + b * y 1) * (radius y)⁻¹)) x v =
      k * (b * x 0 - a * x 1) * (-x 1 * v 0 + x 0 * v 1) / radius x ^ 3 := by
  have h (i : Fin 3) : HasFDerivAt (fun y : Space => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hi := (inv_radius_deriv hx).differentiableAt.hasFDerivAt
  have hd := ((((h 0).const_mul a).add ((h 1).const_mul b)).mul hi).const_mul k
  simp only [Pi.mul_apply, Pi.add_apply] at hd
  rw [hd.fderiv]
  change k * ((a * x 0 + b * x 1) * fderiv ℝ (fun y => (radius y)⁻¹) x v +
    (radius x)⁻¹ * (a * v 0 + b * v 1)) = _
  rw [inv_radius_apply hx]
  field_simp
  linear_combination k * (a * v 0 + b * v 1) * radius_sq x

theorem radial_deriv (w c s : ℝ) {x : Space} (hx : 0 < radius x) (i : Fin 3) (v : Space) :
    fderiv ℝ (fun y => radial w c s y i) x v =
      tangent w c s x i * (-x 1 * v 0 + x 0 * v 1) / radius x ^ 3 := by
  fin_cases i
  · have h := rotated_deriv hx c (-s) (√(1-w^2)) v
    simp only [neg_mul, ← sub_eq_add_neg] at h
    rw [show -(s * x 0) - c * x 1 = -(c * x 1 + s * x 0) by ring] at h
    rw [neg_mul (x 1)]
    exact h
  · exact rotated_deriv hx s c (√(1-w^2)) v
  · simp [radial, tangent]

/-- An explicit outer product for the classical gradient off the axis.
At the poles the rank drops from one to zero. -/
theorem radial_gradient (w c s : ℝ) {x : Space} (hx : 0 < radius x) (i j : Fin 3) :
    Colloid.derivativeMatrix (radial w c s) x i j =
      tangent w c s x i * angular x j / radius x ^ 3 := by
  change fderiv ℝ (fun y => radial w c s y i) x (EuclideanSpace.single j 1) = _
  rw [radial_deriv w c s hx]
  fin_cases j <;> simp [angular]

/-- The topological current of the actual radial map vanishes off the axis. -/
theorem radial_current (w c s : ℝ) {x : Space} (hx : 0 < radius x) :
    Colloid.bcl (radial w c s) x = 0 := by
  have h (i j : Fin 3) :
      (Colloid.derivativeMatrix (radial w c s) x)ᵀ i ⨯₃
      (Colloid.derivativeMatrix (radial w c s) x)ᵀ j = 0 := by
    funext k
    fin_cases k <;> simp [cross_apply, radial_gradient w c s hx] <;> ring
  ext i
  fin_cases i <;> simp [Colloid.bcl, Colloid.topVector, h]

/-- At every exterior point the continuation has exactly the value
at its radial projection to the wall at the same height. -/
theorem radial_projection (w c s : ℝ) {x : Space} (hx : 0 < radius x) :
    ∃ a : RelativeDegree.Circle, radial w c s x = latitude w c s a := by
  have hn : ‖(radius x)⁻¹ • horizontal x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)]
    exact inv_mul_cancel₀ hx.ne'
  refine ⟨⟨_,mem_sphere_zero_iff_norm.mpr hn⟩,?_⟩
  funext i
  have h₀ : horizontal x 0 = x 0 := rfl
  have h₁ : horizontal x 1 = x 1 := rfl
  fin_cases i <;> simp [radial, latitude, h₀, h₁] <;> left <;> ring

theorem radial_rank_le (w c s : ℝ) {x : Space} (hx : 0 < radius x) :
    (Colloid.derivativeMatrix (radial w c s) x).rank ≤ 1 := by
  have eq : Colloid.derivativeMatrix (radial w c s) x =
      Matrix.vecMulVec (tangent w c s x) (fun j => angular x j / radius x ^ 3) := by
    ext i j
    rw [radial_gradient w c s hx, Matrix.vecMulVec_apply, mul_div_assoc]
  rw [eq]
  exact Matrix.rank_vecMulVec_le _ _

/-- Off the axis the derivative has rank exactly one at every nonpolar
latitude, for every fixed rotation. -/
theorem radial_rank {w c s : ℝ} (hw : w ^ 2 < 1) (hcs : c ^ 2 + s ^ 2 = 1)
    {x : Space} (hx : 0 < radius x) :
    (Colloid.derivativeMatrix (radial w c s) x).rank = 1 := by
  have ht : ∃ i, tangent w c s x i ≠ 0 := by
    by_contra! h
    have hsq : tangent w c s x 0 ^ 2 + tangent w c s x 1 ^ 2 =
        (1 - w ^ 2) * radius x ^ 2 := by
      simp [tangent, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hw.le), radius_sq]
      linear_combination (1 - w ^ 2) * (x 0 ^ 2 + x 1 ^ 2) * hcs
    rw [h 0, h 1, zero_pow (by decide : 2 ≠ 0), add_zero] at hsq
    exact (mul_pos (sub_pos.mpr hw) (sq_pos_of_pos hx)).ne hsq
  have ha : ∃ j, angular x j ≠ 0 := by
    by_contra! h
    have h₀ : -x 1 = 0 := h 0
    have h₁ : x 0 = 0 := h 1
    have hsq := radius_sq x
    rw [neg_eq_zero.mp h₀, h₁] at hsq
    nlinarith
  obtain ⟨i,hi⟩ := ht
  obtain ⟨j,hj⟩ := ha
  let A := Colloid.derivativeMatrix (radial w c s) x
  have hn : A i j ≠ 0 := by
    rw [show A i j = _ from radial_gradient w c s hx i j]
    exact div_ne_zero (mul_ne_zero hi hj) (pow_ne_zero _ hx.ne')
  refine le_antisymm (radial_rank_le w c s hx) ?_
  change 0 < A.rank
  rw [← Matrix.finrank_span_range_col, Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨A.col j, Submodule.subset_span (mem_range_self j)⟩, fun he => hn ?_⟩
  exact congrArg (fun v : Submodule.span ℝ (range A.col) => v.val i) he

theorem radial_pole {w : ℝ} (hw : w ^ 2 = 1) (c s : ℝ) {x : Space} (hx : 0 < radius x) :
    Colloid.derivativeMatrix (radial w c s) x = 0 := by
  ext i j
  rw [radial_gradient w c s hx]
  fin_cases i <;> simp [tangent, hw]

end Nematic.Extension
