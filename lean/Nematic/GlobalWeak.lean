-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Pullback

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic.Global

open Flux

/-! Whole-space Sobolev data for compact perturbations.
For a constant far field v we test the weak derivative of n − v. Both
n − v and its derivative belong to L² on the whole space. -/

def axisVector (i : Fin 3) : Space := EuclideanSpace.single i 1

def WeakPartial (f g : Space → ℝ) (j : Fin 3) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, f x * fderiv ℝ φ x (axisVector j) + g x * φ x) = 0

/-- This formulation is independent of the trace field stored in d. -/
structure Sobolev (d : Director) (v : Coord) : Prop where
  value : ∀ i, MemLp (fun x => d.n x i - v i) 2
  grad : ∀ i j, MemLp (fun x => d.G x i j) 2
  weak : ∀ i j, WeakPartial (fun x => d.n x i - v i) (fun x => d.G x i j) j

variable {d : Director} {v : Coord} {K : Set Space} {D : Body}

/-- Locality on an open set where the scalar function is zero. -/
theorem WeakPartial.zero {f g : Space → ℝ} {j : Fin 3} {U : Set Space}
    (hw : WeakPartial f g j) (hg : LocallyIntegrable g) (ho : IsOpen U)
    (hf : ∀ᵐ x, x ∈ U → f x = 0) : ∀ᵐ x, x ∈ U → g x = 0 := by
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hg.locallyIntegrableOn _)
  intro φ hφ hs ht
  refine Eq.trans (integral_congr_ae ?_) (hw φ hφ hs)
  filter_upwards [hf] with x hx
  change φ x * g x = f x * fderiv ℝ φ x (axisVector j) + g x * φ x
  by_cases h : x ∈ U
  · rw [hx h, zero_mul, zero_add, mul_comm]
  · rw [fderiv_of_notMem_tsupport ℝ (fun he => h (ht he))]
    simp [mul_comm]

theorem Sobolev.gradient_zero (hd : Sobolev d v) (hK : IsCompact K)
    (hv : ∀ᵐ x, x ∉ K → d.n x = v) : ∀ᵐ x, x ∉ K → d.G x = 0 := by
  have h (i j : Fin 3) : ∀ᵐ x, x ∈ Kᶜ → d.G x i j = 0 :=
    (hd.weak i j).zero ((hd.grad i j).locallyIntegrable (by norm_num)) hK.isClosed.isOpen_compl
      (hv.mono fun x hx h => sub_eq_zero.mpr (congrFun (hx h) i))
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx hnot
  exact Matrix.ext fun i j => hx i j hnot

theorem WeakPartial.sub_const {f g : Space → ℝ} {j : Fin 3} (hw : WeakPartial f g j)
    (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) (a : ℝ) :
    WeakPartial (fun x => f x - a) g j := by
  intro φ hφ hs
  let δ := fun x => fderiv ℝ φ x (axisVector j)
  have hδ : Continuous δ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsδ : HasCompactSupport δ := hs.fderiv_apply ℝ _
  have hi : Integrable (fun x => a * δ x) :=
    (hδ.integrable_of_hasCompactSupport hsδ).const_mul a
  have h0 : (∫ x, a * δ x) = 0 := by
    have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ => a) (g := φ) (v := axisVector j)
      (by simp) hi ((hφ.continuous.integrable_of_hasCompactSupport hs).const_mul a)
      (fun _ _ => differentiableAt_const _) (fun x _ => hφ.differentiable (by simp) x)
    simpa [δ] using he
  have h1 : Integrable (fun x => f x * δ x + g x * φ x) :=
    (hf.integrable_smul_right_of_hasCompactSupport hδ hsδ).add
      (hg.integrable_smul_right_of_hasCompactSupport hφ.continuous hs)
  calc
    _ = ∫ x, f x * δ x + g x * φ x - a * δ x := by
      apply integral_congr_ae
      filter_upwards with x
      unfold δ
      ring
    _ = 0 := by rw [integral_sub h1 hi, h0, sub_zero]; exact hw _ hφ hs

end Nematic.Global
