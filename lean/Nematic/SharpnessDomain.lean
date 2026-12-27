-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Rigidity

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff NNReal ENNReal

namespace Nematic.Sharpness

variable {D B : Body}

theorem cost_eq (D : Body) (f : Scalar) :
    (∫ x in D.region, ‖(WithLp.toLp 2 (f.g x) : Space)‖ ^ 2) = f.cost D := by
  simp [Scalar.cost, Scalar.grad, Body.μ, EuclideanSpace.real_norm_sq_eq]

theorem Genuine.robin_eq (hD : Genuine D) (β : ℝ) :
    robinLambda D.region D.ν β = firstRobin D β := by
  unfold robinLambda robinValues firstRobin
  simp only [← hD.sobolev, cost_eq, ← hD.area, Scalar.mass, Scalar.wall, Body.μ]

theorem Genuine.dirichlet_values (hD : Genuine D) :
    dirichletValues D.region D.ν =
      {r | ∃ f : Scalar, f.H1 D ∧ 0 < f.mass D ∧ (∀ᵐ x ∂D.σ, f.tr x = 0) ∧
        r = f.cost D / f.mass D} := by
  unfold dirichletValues
  simp only [← hD.sobolev, cost_eq, ← hD.area, Scalar.mass, Body.μ]

/-- Agreement of the zero-trace Rayleigh infimum with the compact-test
min-max eigenvalue. Only the zero-trace lower bound is a scalar input. -/
theorem Genuine.dirichlet_eq (hD : Genuine D) (hd : Published.DirichletBound D) :
    dirichletLambda D.region D.ν = firstDirichlet D.region := by
  have trials := @dirichlet_test D hD.isOpen hD.connected.nonempty
  unfold dirichletLambda
  rw [hD.dirichlet_values]
  have lower (f : Scalar) (hf : f.H1 D) (hm : 0 < f.mass D)
      (ht : ∀ᵐ x ∂D.σ, f.tr x = 0) :
      firstDirichlet D.region ≤ f.cost D / f.mass D := (le_div_iff₀ hm).mpr (hd f hf ht)
  apply le_antisymm
  · by_contra! h
    obtain ⟨f, hf, hm, ht, he⟩ := trials h
    refine (not_le_of_gt ((div_lt_iff₀ hm).mpr he)) (csInf_le
      ⟨firstDirichlet D.region, ?_⟩ ⟨f, hf, hm, ht, rfl⟩)
    rintro _ ⟨g, hg, hgm, hgt, rfl⟩
    exact lower g hg hgm hgt
  · obtain ⟨f, hf, hm, ht, _⟩ := trials (lt_add_one (firstDirichlet D.region))
    refine le_csInf ⟨_, f, hf, hm, ht, rfl⟩ ?_
    rintro _ ⟨g, hg, hgm, hgt, rfl⟩
    exact lower g hg hgm hgt

/-- Specialization of the published input to the particular genuine pair. -/
theorem daners_for_pair (hD : Genuine D) (hB : Genuine B) (h : BosselDaners) :
    Published.BosselDaners D B := by
  intro r hr hb hv β hβ
  rw [← hB.robin_eq, ← hD.robin_eq]
  exact h D B hD hB r hr hb hv β hβ

theorem Genuine.minors (hD : Genuine D) : Published.ConstantTraceMinors D := by
  letI : IsFiniteMeasure D.μ := isFiniteMeasure_restrict.mpr hD.bounded.measure_lt_top.ne
  letI : IsFiniteMeasure D.σ := hD.finite
  apply Mixed.minor_law D hD.isOpen.measurableSet hD.bounded
  intro c
  refine ⟨memLp_const _, memLp_const _, fun _ => MemLp.zero', ?_⟩
  intro φ hφ _ i
  simp only [zero_mul, add_zero, Body.μ, mul_assoc]
  rw [integral_const_mul, hD.outward φ (hφ.of_le (by simp)) i, integral_const_mul]

theorem physical_minimizers (hD : Genuine D) (a : ScalarInputs D)
    (s t k q W h : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hq : 0 < q) (hqt : q < 2*min s t) (hW : 0 < W) :
    (h < kmin s t k * dirichletLambda D.region D.ν →
      IsLeast (fieldValues D (strongClass D) s t k q 0 h) 0 ∧
      ∀ d ∈ strongClass D, d.total D s t k q 0 h = 0 ↔ d.uniform D 1) ∧
    (h < kpw s t k q * robinLambda D.region D.ν (W/kpw s t k q) →
      IsLeast (fieldValues D (weakClass D) s t k q W h) 0 ∧
      ∀ d ∈ weakClass D, d.total D s t k q W h = 0 ↔ d.uniform D 1 ∨ d.uniform D (-1)) := by
  have := hD.area_ne_zero
  rw [hD.dirichlet_eq a.dirichlet, hD.robin_eq]
  exact field_minimizers D a.chain hD.rigidity hD.minors a.dirichlet s t k q W h
    hs ht hk hq hqt hW

theorem ball_bounds (hD : Genuine D) (hB : Genuine B) (hd : Published.DirichletBound D)
    (hb : Published.DirichletBound B) (h : BosselDaners)
    {r : ℝ} (hr : 0 < r) (hball : B.region = Metric.ball (0 : Space) r)
    (hv : volume B.region = volume D.region)
    {k p W : ℝ} (hk : 0 < k) (hp : 0 < p) (hW : 0 < W) :
    k * dirichletLambda B.region B.ν ≤ k * dirichletLambda D.region D.ν ∧
    p * robinLambda B.region B.ν (W/p) ≤ p * robinLambda D.region D.ν (W/p) := by
  rw [hB.dirichlet_eq hb, hD.dirichlet_eq hd, hB.robin_eq, hD.robin_eq]
  exact ball_comparison D B r hr hD.isOpen hD.bounded hball hv (daners_for_pair hD hB h)
    k p W hk hp hW

end Nematic.Sharpness
