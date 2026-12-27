-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Frank
public import Nematic.Anchoring

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

/-- Axial component of the topological current when the axial unit vector
has local components (−v,0,u). -/
def Jet.axialFlux (j : Jet) (u v : ℝ) := u*j.det - v*j.dx

/-- Contraction of transverse director components with transverse current. -/
def Jet.transverse (j : Jet) (u v : ℝ) := j.det - u*j.axialFlux u v

def transverseCoeff (m k q u : ℝ) := m-q + m*(m-k)*u / weightW m k u
def axialCoeff (m k q u : ℝ) := weightW m k u + (m-q)*u

theorem weight_even (m k u : ℝ) : weightW m k (-u) = weightW m k u := by
  simp [weightW]

theorem transverse_identity (m k q u : ℝ) :
    transverseCoeff m k q u = pStar m k u - q - u*rStar m k u/2 := by
  unfold transverseCoeff pStar rStar
  ring

theorem axial_identity (m k q u : ℝ) (hm : 0 < m) (hk : 0 < k) (hu : u^2 ≤ 1) :
    axialCoeff m k q u = u*(pStar m k u-q) + (1-u^2)*rStar m k u/2 := by
  unfold axialCoeff
  linarith only [optimal_calibration_integrand_identity m k u hm hk hu]

/-- The optimized pointwise inequality written in transverse and axial components.
This form needs only a transverse boundary term when integrated on a cylinder. -/
theorem calibration (s t k q u v : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (huv : u^2 + v^2 = 1) (j : Jet) :
    transverseCoeff (min s t) k q u * j.transverse u v +
      axialCoeff (min s t) k q u * j.axialFlux u v ≤ j.energy s t k q := by
  have hu : u^2 ≤ 1 := by nlinarith
  have hm : 0 < min s t := lt_min hs ht
  obtain ⟨h1,h2,h3⟩ := optimal_calibration_saturates_schur _ _ _ hm hk hu
  rw [show 1-u^2 = v^2 by linarith] at h3
  have h := schur_block_nonneg_of_feasible s t k _ _ v j.a j.d j.x j.b j.c j.y
    hs ht hk h1 h2 h3.le
  rw [transverse_identity, axial_identity _ _ _ _ hm hk hu]
  unfold Jet.transverse Jet.axialFlux Jet.energy Jet.det Jet.dx
  linarith only [h]

theorem calibration_both (s t k q u v ε : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (huv : u^2 + v^2 = 1) (he : ε = 1 ∨ ε = -1) (j : Jet) :
    transverseCoeff (min s t) k q (ε*u) * j.transverse u v +
      (ε*weightW (min s t) k u + (min s t-q)*u) * j.axialFlux u v ≤ j.energy s t k q := by
  rcases he with rfl|rfl
  · simpa [axialCoeff] using calibration s t k q u v hs ht hk huv j
  · have h := calibration s t k q (-u) (-v) hs ht hk (by simpa using huv) j
    simp only [neg_one_mul, axialCoeff, weight_even, Jet.transverse, Jet.axialFlux] at h ⊢
    linarith only [h]

theorem calibration_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (j : X → Jet) (u v : X → ℝ) (s t k q ε : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (he : ε = 1 ∨ ε = -1)
    (hj : FiniteJet μ j) (huv : ∀ᵐ x ∂μ, u x ^2 + v x ^2 = 1)
    (it : Integrable (fun x => transverseCoeff (min s t) k q (ε*u x) *
      (j x).transverse (u x) (v x)) μ)
    (ia : Integrable (fun x => (ε*weightW (min s t) k (u x)+(min s t-q)*u x) *
      (j x).axialFlux (u x) (v x)) μ)
    (boundary : (∫ x, transverseCoeff (min s t) k q (ε*u x) *
      (j x).transverse (u x) (v x) ∂μ) = 0) :
    (∫ x, (ε*weightW (min s t) k (u x)+(min s t-q)*u x) *
      (j x).axialFlux (u x) (v x) ∂μ) ≤ (∫ x, (j x).energy s t k q ∂μ) := by
  have h := integral_mono_ae (it.add ia) (hj.energy s t k q)
    (huv.mono fun x hx => calibration_both s t k q (u x) (v x) ε hs ht hk hx he (j x))
  simp only [Pi.add_apply] at h
  rwa [integral_add it ia, boundary, zero_add] at h

/-- A nonzero rank-two jet saturating the pointwise bound in the equal case. -/
theorem calibration_witness :
    let j := Jet.mk 1 0 0 1 0 0
    j.mass = 1 ∧ j.energy 1 2 1 1 = 1 ∧
    transverseCoeff 1 1 1 1 * j.transverse 1 0 +
      axialCoeff 1 1 1 1 * j.axialFlux 1 0 = 1 := by
  norm_num [Jet.energy, Jet.mass, Jet.det, Jet.dx, Jet.dy, Jet.transverse, Jet.axialFlux,
    transverseCoeff, axialCoeff, weightW]

end Nematic
