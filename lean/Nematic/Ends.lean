-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Cofactor
public import Nematic.FacePrimitive

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder

def EndTrace.div (t : EndTrace) (y : Plane) := t.g y 0 0 + t.g y 1 1
def EndTrace.normal (t : EndTrace) (y : Plane) :=
  t.n y 0*t.g y 2 0 + t.n y 1*t.g y 2 1
def EndTrace.boundary (t : EndTrace) (F : ℝ → ℝ) (y : Plane) :=
  F (t.n y 2) * t.div y
def EndTrace.product (t : EndTrace) (P h : ℝ → ℝ) (y : Plane) :=
  P (t.n y 2) * t.div y + h (t.n y 2) * t.normal y

/-- Scalar C¹ chain rule data restricted to the range of the director. -/
def Chain (F f : ℝ → ℝ) :=
  ContinuousOn f (Icc (-1:ℝ) 1) ∧ ∀ u ∈ Icc (-1:ℝ) 1, HasDerivAt F (f u) u

def sumMinors (d : Director) (f : ℝ → ℝ) (x : Space) :=
  f (d.n x 2) * (mixed (d.G x) 0 + mixed (d.G x) 1)

/-- The mixed-derivative integration by parts formula on the cylinder with
z-independent lateral trace. The two cross terms at the wall have zero axial
tangential derivative. The periodic case has no boundary in the axial direction. -/
def PeriodicGreen (R L : ℝ) (d : Director) :=
  ∀ F f, Chain F f →
    Integrable (sumMinors d f) (cyl R L) ∧ (∫ x, sumMinors d f x ∂cyl R L) = 0

/-- Scalar Green formulas with traces at both ends. The second is the ordinary
planar product rule integrated on both disks, which have the same boundary trace. -/
structure EndGreen (R L : ℝ) (d : Director) (lo hi : EndTrace) : Prop where
  mixed : ∀ F f, Chain F f →
    Integrable (sumMinors d f) (cyl R L) ∧
    Integrable (hi.boundary F) (area R) ∧ Integrable (lo.boundary F) (area R) ∧
    (∫ x, sumMinors d f x ∂cyl R L) =
      (∫ y, hi.boundary F y ∂area R) - (∫ y, lo.boundary F y ∂area R)
  planar : ∀ P h, Chain P h →
    Integrable (hi.product P h) (area R) ∧ Integrable (lo.product P h) (area R) ∧
    (∫ y, hi.product P h y ∂area R) = ∫ y, lo.product P h y ∂area R

theorem density_chain (m k q ε : ℝ) (hm : 0 < m) (hk : 0 < k) (he : ε=1 ∨ ε= -1) :
    Chain (density m k q ε) (fun u => transverseCoeff m k q (ε*u)) := by
  constructor
  · apply (coeff_cont hm hk q).comp (show ContinuousOn (fun u : ℝ => ε*u) (Icc (-1) 1) by fun_prop)
    intro u hu
    rcases he with rfl|rfl <;> simp [Set.mem_Icc] at hu ⊢ <;> constructor <;> linarith
  · exact fun u hu => density_deriv _ _ _ _ _ hm hk he (by nlinarith [hu.1, hu.2])

theorem face_chain (m k q ε : ℝ) (hm : 0 < m) (hk : 0 < k) (he : ε=1 ∨ ε= -1) :
    Chain (facePotential m k q ε) (boundaryCoeff m k q ε) := by
  exact ⟨continuousOn_const.add (continuousOn_const.mul (shift_cont m k hm hk)),
    fun u hu => face_deriv _ _ _ _ _ hm hk he (by nlinarith [hu.1, hu.2])⟩

theorem end_identity (t : EndTrace) (R m k q ε : ℝ) (he : ε=1 ∨ ε= -1)
    (hb : Integrable (t.boundary (density m k q ε)) (area R))
    (hp : Integrable (t.product (facePotential m k q ε) (boundaryCoeff m k q ε)) (area R)) :
    t.flux R (fun u => q - (m + shift m k (ε*u))) =
    2*(∫ y, t.boundary (density m k q ε) y ∂area R) -
      (∫ y, t.product (facePotential m k q ε) (boundaryCoeff m k q ε) y ∂area R) := by
  rw [← integral_const_mul, ← integral_sub (hb.const_mul 2) hp]
  apply integral_congr_ae
  filter_upwards with y
  unfold EndTrace.product EndTrace.boundary EndTrace.div EndTrace.normal facePotential boundaryCoeff
  rcases he with rfl|rfl <;> simp only [one_mul, neg_one_mul, shift_odd] <;> ring

theorem transverse_zero {R L m k q ε : ℝ} {d : Director}
    (hm : 0 < m) (hk : 0 < k) (he : ε=1 ∨ ε= -1)
    (hg : PeriodicGreen R L d ∨ ∃ lo hi, EndGreen R L d lo hi ∧ matchEnds R m k q lo hi) :
    let v := fun x => transverseCoeff m k q (ε*d.u zAxis x)*d.trans zAxis x
    Integrable v (cyl R L) ∧ (∫ x, v x ∂cyl R L) = 0 := by
  intro v
  have hEq : v = sumMinors d (fun u => transverseCoeff m k q (ε*u)) := by
    ext x
    simp only [v, sumMinors, vertical_u, transverse_eq]
  rw [hEq]
  have h1 := density_chain m k q ε hm hk he
  rcases hg with h|⟨lo,hi,h,ha⟩
  · exact h _ _ h1
  obtain ⟨hint,hh,hl,heq⟩ := h.mixed _ _ h1
  obtain ⟨ph,pl,hp⟩ := h.planar _ _ (face_chain m k q ε hm hk he)
  have hmatch := ha ε he
  rw [end_identity hi R m k q ε he hh ph, end_identity lo R m k q ε he hl pl] at hmatch
  exact ⟨hint, by linarith only [heq, hmatch, hp]⟩

end Cylinder

end Nematic
