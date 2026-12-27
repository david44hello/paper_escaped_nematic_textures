-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.PullbackChain

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic
namespace Pullback
open Flux

open Polynomial

theorem primitive (p : ℝ[X]) : ∃ q : ℝ[X], derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1 : ℝ)), ?_⟩
    rw [derivative_monomial_succ, div_mul_cancel₀ _ (by positivity)]

/-- The primitive of a zero-mean polynomial, normalized to vanish at
the south pole, also vanishes at the north pole. Remove both roots. -/
theorem factor_primitive (p : ℝ[X]) (hp : (∫ u in (-1:ℝ)..1, p.eval u) = 0) :
    ∃ q : ℝ[X], ∀ u : ℝ,
      p.eval u = 2*u*q.eval u + (u^2-1)*q.derivative.eval u := by
  obtain ⟨r, hr⟩ := primitive p
  have hs : r.eval 1 = r.eval (-1) := by
    rw [← hr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => r.hasDerivAt x) (r.derivative.continuous.intervalIntegrable _ _)] at hp
    exact sub_eq_zero.mp hp
  have h₁ : X - C (-1) ∣ r - C (r.eval (-1)) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨a, ha⟩ := h₁
  have h₂ : X - C 1 ∣ a := by
    apply dvd_iff_isRoot.mpr
    have h := congrArg (eval (1:ℝ)) ha
    simp only [eval_sub, eval_C, eval_mul, eval_X, hs] at h
    unfold IsRoot
    linarith
  obtain ⟨q, rfl⟩ := h₂
  refine ⟨q, fun u => ?_⟩
  have h := congrArg (fun b : ℝ[X] => b.derivative.eval u) ha
  simp only [map_sub, derivative_C, sub_zero, hr, derivative_mul, derivative_X,
    eval_add, eval_sub, eval_C, eval_mul, eval_one, eval_X] at h
  rw [h]
  ring

/-- Differential of a primitive along a linear coordinate. -/
theorem gradient_latitude (a : Coord) (p : ℝ[X]) :
    Gradient (fun y => p.eval (cov a y) • a) := by
  obtain ⟨q, hq⟩ := primitive p
  refine ⟨(p.continuous.comp (cov a).continuous).smul continuous_const,
    fun y => q.eval (cov a y) - q.eval 0, by simp, ?_⟩
  intro y
  have h := ((q.hasDerivAt (cov a y)).comp_hasFDerivAt y (cov a).hasFDerivAt).sub_const
    (q.eval 0)
  rw [hq] at h
  rw [show cov (p.eval (cov a y) • a) = p.eval (cov a y) • cov a by
    ext w
    simp [cov_apply, smul_dotProduct]]
  exact h

/-- Differential of a weighted linear coordinate. -/
def productGrad (a b : Coord) (p : ℝ[X]) (y : Coord) : Coord :=
  p.eval (cov a y) • b + cov b y • (p.derivative.eval (cov a y) • a)

theorem gradient_product (a b : Coord) (p : ℝ[X]) : Gradient (productGrad a b p) := by
  refine ⟨((p.continuous.comp (cov a).continuous).smul continuous_const).add
    ((cov b).continuous.smul ((p.derivative.continuous.comp (cov a).continuous).smul
      continuous_const)), fun y => p.eval (cov a y) * cov b y, by simp, ?_⟩
  intro y
  have h := ((p.hasDerivAt (cov a y)).comp_hasFDerivAt y (cov a).hasFDerivAt).mul
    (cov b).hasFDerivAt
  rw [show cov (productGrad a b p y) =
      p.eval (cov a y) • cov b + cov b y • (p.derivative.eval (cov a y) • cov a) by
    ext w
    simp [productGrad, cov_apply, add_dotProduct, smul_dotProduct]]
  exact h

end Pullback
end Nematic
