-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.PullbackTarget

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic
namespace Pullback
open Flux

open Polynomial

def basis (i : Fin 3) : Coord := Pi.single i 1

theorem axis_dot_self {e : Space} (he : ‖e‖ = 1) : e.ofLp ⬝ᵥ e.ofLp = 1 := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, he, one_pow] using real_inner_self_eq_norm_sq e

/-- Pair a latitude primitive with a transverse linear coordinate. -/
theorem transverse_form (a y : Coord) (ha : a ⬝ᵥ a = 1) (p : ℝ[X]) (i : Fin 3) :
    y ⬝ᵥ ((p.eval (cov a y) • a) ⨯₃ (basis i ⨯₃ a)) =
      p.eval (y ⬝ᵥ a) * (y i - (y ⬝ᵥ a) * a i) := by
  rw [map_smul, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul', ha,
    dotProduct_smul, dotProduct_sub, one_smul, dotProduct_smul, cov_apply, dotProduct_comm a y]
  simp [basis, mul_comm]

/-- The three potentials p(a·y) yᵢ paired with the coordinates (a × bᵢ)·y,
where bᵢ are the three standard basis vectors. -/
theorem axial_term (a y : Coord) (ha : a ⬝ᵥ a = 1) (p : ℝ[X]) (i : Fin 3) :
    y ⬝ᵥ (productGrad a (basis i) p y ⨯₃ (a ⨯₃ basis i)) =
      p.eval (y ⬝ᵥ a) * ((y ⬝ᵥ a) - a i * y i) +
        y i * (p.derivative.eval (y ⬝ᵥ a) * (a i * (y ⬝ᵥ a) - y i)) := by
  have h : basis i ⬝ᵥ basis i = 1 := by simp [basis]
  simp only [productGrad, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    cross_cross_eq_smul_sub_smul', ha, h, dotProduct_add, dotProduct_smul,
    dotProduct_sub, one_smul, smul_eq_mul, cov_apply, dotProduct_comm a y]
  simp [basis]

theorem axial_form (a y : Coord) (ha : a ⬝ᵥ a = 1) (hy : y ⬝ᵥ y = 1) (p : ℝ[X]) :
    (∑ i, y ⬝ᵥ (productGrad a (basis i) p y ⨯₃ (a ⨯₃ basis i))) =
      2 * (y ⬝ᵥ a) * p.eval (y ⬝ᵥ a) + ((y ⬝ᵥ a)^2-1)*p.derivative.eval (y ⬝ᵥ a) := by
  simp_rw [axial_term a y ha p]
  generalize hu : y ⬝ᵥ a = u
  simp only [dotProduct, Fin.sum_univ_succ] at hu hy ⊢
  linear_combination (u * p.derivative.eval u - p.eval u)*hu - p.derivative.eval u*hy

variable {D : Body} {d : Director} {c : Coord}

theorem transverse_polynomial (hd : d.H1 D) (ht : ∀ᵐ x ∂D.σ, d.tr x = c)
    (hg : Published.ConstantTraceMinors D) (hc : ChainRule D)
    (e : Space) (he : ‖e‖ = 1) (p : ℝ[X]) :
    Vanishes D (fun x => p.eval (d.u e x) * d.trans e x) := by
  have hv (i : Fin 3) : Vanishes D (fun x =>
      p.eval (d.u e x) * (d.n x i - d.u e x * e i) * current d x i) := by
    apply (exact_pair hd ht hg hc (gradient_latitude e.ofLp p)
      (gradient_const (basis i ⨯₃ e.ofLp)) i).congr
    intro x
    rw [transverse_form _ _ (axis_dot_self he), dot_axis]
  apply (Vanishes.sum _ hv).congr
  intro x
  unfold Director.trans
  rw [← dot_det, ← dot_ax, dotProduct_comm (current d x).ofLp]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem axial_coordinate (hd : d.H1 D) (ht : ∀ᵐ x ∂D.σ, d.tr x = c)
    (hg : Published.ConstantTraceMinors D) (hc : ChainRule D)
    (e : Space) (he : ‖e‖ = 1) (p : ℝ[X]) (hp : (∫ u in (-1:ℝ)..1, p.eval u) = 0)
    (j : Fin 3) : Vanishes D (fun x => p.eval (d.u e x) * current d x j) := by
  obtain ⟨q, hq⟩ := factor_primitive p hp
  have hv := fun i => exact_pair hd ht hg hc (gradient_product e.ofLp (basis i) q)
    (gradient_const (e.ofLp ⨯₃ basis i)) j
  apply (Vanishes.sum _ hv).congr
  intro x
  rw [← Finset.sum_mul, axial_form _ _ (axis_dot_self he) (unit_dot d x), dot_axis, hq]

theorem axial_polynomial (hd : d.H1 D) (ht : ∀ᵐ x ∂D.σ, d.tr x = c)
    (hg : Published.ConstantTraceMinors D) (hc : ChainRule D)
    (e : Space) (he : ‖e‖ = 1) (p : ℝ[X]) (hp : (∫ u in (-1:ℝ)..1, p.eval u) = 0) :
    Vanishes D (fun x => p.eval (d.u e x) * d.ax e x) := by
  have hv := fun i => (axial_coordinate hd ht hg hc e he p hp i).mul (e i)
  apply (Vanishes.sum _ hv).congr
  intro x
  rw [← dot_ax, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Pullback
end Nematic
