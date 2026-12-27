-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Freedericksz

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

def tiltFrame (u : ℝ) : Frame where
  O := !![Real.cos u, 0, Real.sin u; 0, 1, 0; -Real.sin u, 0, Real.cos u]
  ortho := by
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
      nlinarith [Real.sin_sq_add_cos_sq u]
  orient := by
    simp [Matrix.det_fin_three]
    <;> nlinarith [Real.sin_sq_add_cos_sq u]

def tiltJet (u a : ℝ) (g : Coord) : Jet :=
  ⟨Real.cos u * (a*g 0) - Real.sin u * (a*g 2), a*g 1, 0, 0,
    -(Real.sin u * (a*g 0) + Real.cos u * (a*g 2)), 0⟩

def tilted (f : Scalar) (a : ℝ) : Director :=
  ⟨fun x => tiltFrame (a*f.val x), fun x => tiltJet (a*f.val x) a (f.g x),
   fun x => ![Real.sin (a*f.tr x), 0, Real.cos (a*f.tr x)]⟩

theorem tilt_gradient (u a : ℝ) (g : Coord) :
    (tiltFrame u).lab (tiltJet u a g) =
      Matrix.of (fun i l => (![Real.cos u, 0, -Real.sin u] : Coord) i * (a*g l)) := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [Frame.lab, tiltFrame, tiltJet, Jet.matrix, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first | ring1 | (have := Real.sin_sq_add_cos_sq u; grind)

theorem tilt_norm (u a : ℝ) (g : Coord) :
    (tiltJet u a g).grad = a^2 * ∑ i, (g i)^2 := by
  simp [tiltJet, Jet.grad, Fin.sum_univ_succ]
  linear_combination (a^2*(g 0 ^ 2 + g 2 ^ 2)) * Real.sin_sq_add_cos_sq u

theorem tilt_components (f : Scalar) (a : ℝ) :
    (tilted f a).component 0 = f.sine a ∧
    (tilted f a).component 1 = ⟨fun _ => 0, fun _ _ => 0, fun _ => 0⟩ ∧
    (tilted f a).component 2 = f.cosine a := by
  simp only [Director.component, Director.G, tilted, tilt_gradient, Matrix.of_apply,
    Director.n, Frame.axis, Scalar.sine, Scalar.cosine]
  simp [tiltFrame]

theorem zero_scalar (D : Body) :
    Scalar.H1 ⟨fun _ => 0, fun _ _ => 0, fun _ => 0⟩ D := by
  refine ⟨MemLp.zero', MemLp.zero', fun _ => MemLp.zero', ?_⟩
  intro φ _ _ i
  simp

variable {D : Body} {f : Scalar}

theorem tilt_H1 (hf : f.H1 D) (hc : Published.Chain D) (a : ℝ) :
    (tilted f a).H1 D := by
  obtain ⟨h0, h1, h2⟩ := tilt_components f a
  constructor
  · intro i
    fin_cases i
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, h0]
      exact (hc _ hf _).1
    · change ((tilted f a).component 1).H1 D
      rw [h1]
      exact zero_scalar D
    · change ((tilted f a).component 2).H1 D
      rw [h2]
      exact (hc _ hf _).2
  · filter_upwards with x
    simp [tilted]

theorem tilt_finite (hf : f.H1 D) (hc : Published.Chain D) (a : ℝ) :
    FiniteJet D.μ (tilted f a).jet := by
  obtain ⟨hs, hc'⟩ := hc _ hf a
  have hx := hs.2.2.1
  have hy := hc'.2.2.1
  constructor
  · convert (hx 0).add (hy 2) using 1
    funext x
    simp [tilted, tiltJet, Scalar.sine, Scalar.cosine, sub_eq_add_neg]
  · exact (hf.2.2.1 1).const_mul a
  · exact MemLp.zero'
  · exact MemLp.zero'
  · convert (hy 0).sub (hx 2) using 1
    funext x
    simp [tilted, tiltJet, Scalar.sine, Scalar.cosine, sub_eq_add_neg, neg_add_rev, add_comm]
  · exact MemLp.zero'

theorem tilt_strong (hf : ∀ᵐ x ∂D.σ, f.tr x = 0) (a : ℝ) : (tilted f a).strong D := by
  filter_upwards [hf] with x hx
  simp [tilted, hx, axial]

theorem tilt_total (f : Scalar) (D : Body) (a K W H : ℝ) :
    (tilted f a).total D K K K K W H =
    K/2*(a^2*f.cost D) + W/2 * (∫ x, Real.sin (a*f.tr x)^2 ∂D.σ) -
    H/2 * (∫ x, Real.sin (a*f.val x)^2 ∂D.μ) := by
  have hw : (tilted f a).wall D = ∫ x, Real.sin (a*f.tr x)^2 ∂D.σ := by
    apply integral_congr_ae
    filter_upwards with x
    simp [tilted, Real.sin_sq]
  unfold Director.total Director.elastic
  rw [hw, (tilt_components f a).1]
  simp only [tilted, Jet.equal_energy, tilt_norm, Scalar.mass, Scalar.sine, Scalar.cost,
    Scalar.grad, integral_const_mul]

end Nematic
