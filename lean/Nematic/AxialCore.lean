-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Periodic
public import Nematic.Cofactor

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Real Topology Matrix

namespace Nematic.Axial
open Cylinder Flux

/-- In laboratory coordinates each current component is recovered by contracting
the corresponding row of the adjugate with the unit director. -/
theorem current_eq (d : Director) (x : Space) (i : Fin 3) :
    current d x i = d.n x ⬝ᵥ (d.G x).adjugate i := by
  have hu : d.n x 0 ^ 2 + d.n x 1 ^ 2 + d.n x 2 ^ 2 = 1 := (d.frame x).unit
  simp only [dotProduct, current_cofactor, Fin.sum_univ_three]
  linear_combination -current d x i * hu

/-- When the last column vanishes, the first two rows of the adjugate vanish. -/
theorem planarCurrent_zero {d : Director} {x : Space}
    (hz : ∀ i, d.G x i 2 = 0) : planarCurrent d x = 0 := by
  ext i
  fin_cases i <;>
    simp [planarCurrent, current_eq, dotProduct, Fin.sum_univ_three,
      Matrix.adjugate_fin_three, hz]

theorem integral_deriv_zero {L : ℝ} (hL : 0 < L) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (ht : tsupport η ⊆ Ioo 0 L) :
    (∫ z, deriv η z ∂dz L) = 0 := by
  have h₀ : η 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (ht h).1.false)
  have h₁ : η L = 0 := image_eq_zero_of_notMem_tsupport (fun h => (ht h).2.false)
  rw [dz, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hη.differentiable (by simp) x)
      ((hη.continuous_deriv (by simp)).intervalIntegrable 0 L), h₀, h₁, sub_zero]

/-- The separated test for absence of charge. The data N and A represent
the director and laboratory gradient on a common cross section, up to null
sets. No regularity of a chosen representative on a particular face is needed. -/
theorem noCharge {R L : ℝ} {d : Director} (hL : 0 < L)
    (N : Plane → Coord) (A : Plane → Mat)
    (hinv : ∀ᵐ z ∂dz L, ∀ᵐ y ∂area R,
      d.n (embed (z,y)) = N y ∧ d.G (embed (z,y)) = A y ∧
      ∀ i, d.G (embed (z,y)) i 2 = 0) :
    NoCharge R L d := by
  intro η hη _ ht χ _ _
  let J := fun y => N y ⬝ᵥ (A y).adjugate 2
  calc
    _ = ∫ z, deriv η z * (∫ y, χ y * J y ∂area R) ∂dz L := by
      apply integral_congr_ae
      filter_upwards [hinv] with z hz
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hz] with y hy
      rw [planarCurrent_zero hy.2.2, map_zero, mul_zero, add_zero, vertical_ax,
        current_eq, hy.1, hy.2.1, mul_assoc]
    _ = 0 := by rw [integral_mul_const, integral_deriv_zero hL hη ht, zero_mul]

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {j : X → Jet}

private theorem component_memLp (hg : Integrable (fun x => (j x).grad) μ)
    (f : Jet → ℝ) (hf : AEStronglyMeasurable (fun x => f (j x)) μ)
    (hle : ∀ v, (f v)^2 ≤ v.grad) : MemLp (fun x => f (j x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq hf).mpr
  refine hg.mono' (hf.pow 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hle _

/-- Componentwise measurability and the physical Dirichlet integral give all
six L² estimates, including the two bend components. -/
theorem finiteJet (hg : Integrable (fun x => (j x).grad) μ)
    (ha : AEStronglyMeasurable (fun x => (j x).a) μ)
    (hb : AEStronglyMeasurable (fun x => (j x).b) μ)
    (hc : AEStronglyMeasurable (fun x => (j x).c) μ)
    (hd : AEStronglyMeasurable (fun x => (j x).d) μ)
    (hx : AEStronglyMeasurable (fun x => (j x).x) μ)
    (hy : AEStronglyMeasurable (fun x => (j x).y) μ) : FiniteJet μ j := by
  refine ⟨component_memLp hg Jet.a ha ?_, component_memLp hg Jet.b hb ?_,
    component_memLp hg Jet.c hc ?_, component_memLp hg Jet.d hd ?_,
    component_memLp hg Jet.x hx ?_, component_memLp hg Jet.y hy ?_⟩
  all_goals
    intro v
    unfold Jet.grad
    linarith only [sq_nonneg v.a, sq_nonneg v.b, sq_nonneg v.c, sq_nonneg v.d,
      sq_nonneg v.x, sq_nonneg v.y]

end

end Nematic.Axial
