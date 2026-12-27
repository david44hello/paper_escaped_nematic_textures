-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.PullbackMinors

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic
namespace Pullback
open Flux

open Polynomial

/-- Weierstrass approximation with the integral on the interval fixed.
Subtracting the mean error costs at most one further copy of that error. -/
theorem approx_integral {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℝ[X], (∫ u in (-1:ℝ)..1, p.eval u) = (∫ u in (-1:ℝ)..1, f u) ∧
      ∀ u ∈ Icc (-1:ℝ) 1, ‖p.eval u - f u‖ ≤ ε := by
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn _ _ _ hf (ε/2) (by positivity)
  let a := (∫ u in (-1:ℝ)..1, q.eval u - f u) / 2
  have ha : |a| ≤ ε / 2 := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (-1:ℝ)) (b := 1) (f := fun u => q.eval u - f u) (C := ε / 2) (by
        intro u hu
        rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
        rw [Real.norm_eq_abs]
        exact (hq u (Ioc_subset_Icc_self hu)).le)
    rw [Real.norm_eq_abs] at hi
    unfold a
    rw [abs_div]
    norm_num at hi ⊢
    linarith
  refine ⟨q - C a, ?_, ?_⟩
  · simp only [eval_sub, eval_C]
    have hqi := q.continuous.intervalIntegrable (-1) 1 (μ := volume)
    rw [intervalIntegral.integral_sub hqi intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    unfold a
    rw [intervalIntegral.integral_sub hqi (hf.intervalIntegrable_of_Icc (by norm_num))]
    ring
  · intro u hu
    rw [eval_sub, eval_C, sub_right_comm, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hq u hu])

variable {D : Body}

/-- Pass a zero integral to the limit. Measurability is inherited from
the approximating products, even if no measurability of w was supplied. -/
theorem vanishes_limit {F : ℕ → Space → ℝ} {w b : Space → ℝ}
    (hF : ∀ n, Vanishes D (F n)) (hb : Integrable b D.μ)
    (hbound : ∀ n x, ‖F n x‖ ≤ b x) (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (w x))) :
    Vanishes D w := by
  have hm := fun n => (hF n).1.aestronglyMeasurable
  have hl := Eventually.of_forall (f := ae D.μ) hlim
  constructor
  · apply hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl)
    exact Eventually.of_forall fun x =>
      le_of_tendsto (hlim x).norm (Eventually.of_forall fun n => hbound n x)
  · have ht := tendsto_integral_of_dominated_convergence b hm hb
      (fun n => Eventually.of_forall (hbound n)) hl
    simp_rw [fun n => (hF n).2] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Continuous latitude tests follow from polynomial tests with the
same mean. Only an integrable upper bound on the unweighted factor is needed. -/
theorem continuous_tests {u v b : Space → ℝ} (hu : ∀ x, u x ∈ Icc (-1:ℝ) 1)
    (hb : Integrable b D.μ) (hv : ∀ x, ‖v x‖ ≤ b x)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (-1) 1))
    (hp : ∀ p : ℝ[X], (∫ t in (-1:ℝ)..1, p.eval t) = (∫ t in (-1:ℝ)..1, f t) →
      Vanishes D (fun x => p.eval (u x) * v x)) :
    Vanishes D (fun x => f (u x) * v x) := by
  choose p hm he using fun n : ℕ => approx_integral hf (1 / (n + 1 : ℝ)) (by positivity)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply vanishes_limit (fun n => hp (p n) (hm n)) (hb.const_mul (1 + M))
  · intro n x
    rw [norm_mul]
    have hq : ‖(p n).eval (u x)‖ ≤ 1 + M := by
      apply (norm_le_norm_sub_add _ (f (u x))).trans
      exact add_le_add ((he n _ (hu x)).trans
        (div_le_self zero_le_one (by simp))) (hM _ (hu x))
    exact mul_le_mul hq (hv x) (norm_nonneg _) ((norm_nonneg _).trans hq)
  · intro x
    apply Tendsto.mul_const
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => norm_nonneg _) (fun n => he n _ (hu x))

end Pullback
end Nematic
