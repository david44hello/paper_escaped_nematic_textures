-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Bulk

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic
namespace Spectral

/-! Theorem 2(c), Step 2.3. Freeze the orthonormal frame at the base
point. A direction H is a symmetric perturbation in this fixed frame.
Neither of the other two eigenvalues needs to be simple. -/

def path (d : Coord) (H : Mat) (t : ℝ) : Mat := Matrix.diagonal d + t • H

/-- The undifferentiated local data supplied by simple-eigenvalue
perturbation theory. Only first derivatives at the base point are used. -/
structure Curve (d : Coord) (H : Mat) (e : ℝ → Coord) (r : ℝ → ℝ) : Prop where
  base : ∀ a, e 0 a = if a = 0 then 1 else 0
  value : r 0 = d 0
  vector : ∀ a, DifferentiableAt ℝ (fun t => e t a) 0
  scalar : DifferentiableAt ℝ r 0
  unit : ∀ᶠ t in 𝓝 (0 : ℝ), ∑ a, e t a * e t a = 1
  relation : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a, ∑ b, path d H t a b * e t b = r t * e t a

def velocity (e : ℝ → Coord) : Coord := fun a => deriv (fun t => e t a) 0

def variation (e : ℝ → Coord) : Mat :=
  Matrix.of fun a b => deriv (fun t => projector (e t) a b) 0

variable {d : Coord} {H : Mat} {e : ℝ → Coord} {r : ℝ → ℝ}

theorem path_derivative (d : Coord) (H : Mat) (a b : Fin 3) :
    HasDerivAt (fun t => path d H t a b) (H a b) 0 := by
  simpa [path] using (((hasDerivAt_id' (0 : ℝ)).mul_const (H a b)).const_add
    (Matrix.diagonal d a b))

theorem Curve.product (h : Curve d H e r) (a b : Fin 3) :
    HasDerivAt (fun t => projector (e t) a b)
      (velocity e a * e 0 b + e 0 a * velocity e b) 0 :=
  (h.vector a).hasDerivAt.mul (h.vector b).hasDerivAt

theorem Curve.projection (h : Curve d H e r) (a b : Fin 3) :
    variation e a b =
      velocity e a * (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) * velocity e b := by
  simpa only [variation, Matrix.of_apply, h.base] using (h.product a b).deriv

theorem Curve.normal (h : Curve d H e r) : velocity e 0 = 0 := by
  have hd : HasDerivAt (fun t => ∑ a, projector (e t) a a)
      (∑ a, (velocity e a * e 0 a + e 0 a * velocity e a)) 0 :=
    HasDerivAt.fun_sum fun a _ => h.product a a
  have hu := (hd.congr_of_eventuallyEq (f₁ := fun _ => (1 : ℝ))
    (EventuallyEq.symm h.unit)).unique (hasDerivAt_const _ _)
  simp [h.base, Finset.sum_add_distrib] at hu
  linarith only [hu]

/-- Differentiate the entire vector equation, including the eigenvalue
derivative. The first component also gives the eigenvalue variation. -/
theorem Curve.row (h : Curve d H e r) (a : Fin 3) :
    H a 0 + d a * velocity e a =
      deriv r 0 * (if a = 0 then 1 else 0) + d 0 * velocity e a := by
  have hl : HasDerivAt (fun t => ∑ b, path d H t a b * e t b)
      (∑ b, (H a b * e 0 b + path d H 0 a b * velocity e b)) 0 :=
    HasDerivAt.fun_sum fun b _ => (path_derivative d H a b).mul (h.vector b).hasDerivAt
  have hr : HasDerivAt (fun t => r t * e t a)
      (deriv r 0 * e 0 a + r 0 * velocity e a) 0 :=
    h.scalar.hasDerivAt.mul (h.vector a).hasDerivAt
  have hi := hl.unique (hr.congr_of_eventuallyEq (h.relation.mono fun _ ht => ht a))
  simpa [Finset.sum_add_distrib, h.base, h.value, path, Matrix.diagonal_apply] using hi

theorem Curve.eigen (h : Curve d H e r) (a : Fin 3) (ha : a ≠ 0) :
    H a 0 = (d 0 - d a) * velocity e a := by
  have he := h.row a
  simp only [ha, ↓reduceIte] at he
  linarith only [he]

/-- The two derivative slots of a jet record ordinary derivatives of
the normalized eigenvector and its rank-one projector in each direction. -/
def Realized (J : CoreJet) : Prop :=
  ∀ k, ∃ e r, Curve J.eig (J.q k) e r ∧ J.v k = velocity e ∧ J.p k = variation e

theorem differential {J : CoreJet} (h : Realized J) : J.Differential := by
  constructor
  · intro k
    obtain ⟨e, r, he, hv, _⟩ := h k
    rw [hv, he.normal]
  · intro k a ha
    obtain ⟨e, r, he, hv, _⟩ := h k
    rw [hv, he.eigen a ha]
  · intro k a b
    obtain ⟨e, r, he, hv, hp⟩ := h k
    rw [hv, hp, he.projection]

theorem pointwise {J : CoreJet} (h : Realized J) :
    J.gradP = 2 * J.gradE ∧ J.gap^2 * J.gradP ≤ J.gradQ :=
  J.pointwise (differential h)

end Spectral
end Nematic
