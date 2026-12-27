-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapeProfile
public import Nematic.Geometry

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology

namespace Nematic.Escape

/-! The spatial orthonormal basis here is (eρ,eφ,ez) at the evaluation point.
Write v = sin θ, x = cos θ, d = dθ/ds, r = ρ. Allowing v and d to be signed
also covers the opposite Bloch handedness. -/

theorem frame_axis (twist : Bool) (v x : ℝ) (h : v^2 + x^2 = 1) :
    (frame twist v x h).axis = if twist then ![0,v,x] else ![v,0,x] := by
  ext i
  cases twist <;> fin_cases i <;> rfl

/-- Columns are ∂ρ n, (1/ρ) ∂φ n, ∂z n in the spatial basis. -/
def gradient (twist : Bool) (r v x d : ℝ) : Mat :=
  if twist then !![0, -v/r, 0; x*d/r, 0, 0; -v*d/r, 0, 0]
  else !![x*d/r, 0, 0; 0, v/r, 0; -v*d/r, 0, 0]

theorem lab_axisJet (twist : Bool) (r v x d : ℝ) (h : v^2 + x^2 = 1) :
    (frame twist v x h).lab (axisJet twist r v x d) = gradient twist r v x d := by
  ext i j
  cases twist <;> fin_cases i <;> fin_cases j <;>
    simp [frame, rotation, Frame.lab, Jet.matrix, axisJet, gradient,
      Matrix.mul_apply, Fin.sum_univ_succ] <;>
    simp only [div_eq_mul_inv] <;> grind

theorem axisJet_det (twist : Bool) (r v x d : ℝ) :
    (axisJet twist r v x d).det = x*v*d / r^2 := by
  cases twist <;> simp [axisJet, Jet.det] <;> ring

/-- The saddle-splay is the same for both textures. -/
theorem gradient_null (twist : Bool) (r v x d : ℝ) (h : v^2 + x^2 = 1) :
    nullTerm (gradient twist r v x d) = -2 * (x*v*d / r^2) := by
  rw [← lab_axisJet twist r v x d h, Frame.lab_null, axisJet_det]

/-- The full angular factor and the area Jacobian are 2πρ² in ds.
The selected modulus is K₂ in the circular and K₁ in the radial texture. -/
theorem axisJet_energy (K₁ K₂ b q : ℝ) (twist : Bool) {r v x : ℝ} (d : ℝ)
    (hr : 0 < r) (hv : v ≠ 0) (h : v^2 + x^2 = 1) :
    2 * π * r^2 * (axisJet twist r v x d).energy K₁ K₂ b q =
      density (if twist then K₂ else K₁) b q twist x (-v*d) := by
  have hs (m : ℝ) : b+(m-b)*x^2 = m*x^2 + b*v^2 := by
    linear_combination -b * h
  have hc : 1 - x^2 = v^2 := by linarith
  rw [density, core, hs, hc]
  cases twist <;> simp [axisJet, Jet.energy, Jet.det] <;> field_simp <;> ring

theorem jet_energy (K₁ K₂ b q : ℝ) (twist : Bool) {r x : ℝ} (dx : ℝ)
    (hr : 0 < r) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    2 * π * r^2 * (jet twist r x dx).energy K₁ K₂ b q =
      density (if twist then K₂ else K₁) b q twist x dx := by
  have hp := sin_sq_pos hx
  have hv := (Real.sqrt_pos.mpr hp).ne'
  have hc : Real.sqrt (1-x^2) ^ 2 + x ^ 2 = 1 := by rw [Real.sq_sqrt hp.le]; ring
  rw [jet, axisJet_energy K₁ K₂ b q twist _ hr hv hc,
    show -Real.sqrt (1-x^2) * (-dx / Real.sqrt (1-x^2)) = dx by field_simp]

/-- Reversing the horizontal direction changes the sign of θ together with
its derivative. In particular the two Bloch handednesses have identical energy. -/
theorem opposite_energy (K₁ K₂ b q : ℝ) (twist : Bool) (r v x d : ℝ) :
    (axisJet twist r (-v) x (-d)).energy K₁ K₂ b q =
      (axisJet twist r v x d).energy K₁ K₂ b q := by
  cases twist <;> simp [axisJet, Jet.energy, Jet.det] <;> ring

/-- Splay, twist and bend magnitude for the negative circular direction of Step 1.5. -/
theorem bloch_invariants {r : ℝ} (hr : 0 < r) (v x d : ℝ) :
    let j := axisJet true r (-v) x (-d)
    j.a + j.d = 0 ∧ j.c - j.b = -(d + v*x)/r ∧ Real.sqrt (j.x^2 + j.y^2) = v^2/r := by
  simp [axisJet, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ v^2/r)]
  ring

/-- Splay, twist and bend magnitude for the radial direction. -/
theorem neel_invariants (r v x d : ℝ) :
    let j := axisJet false r v x d
    j.a + j.d = (x*d+v)/r ∧ j.c - j.b = 0 ∧ Real.sqrt (j.x^2 + j.y^2) = |v*d/r| := by
  simp [axisJet, Real.sqrt_sq_eq_abs, neg_div]
  ring

end Nematic.Escape
