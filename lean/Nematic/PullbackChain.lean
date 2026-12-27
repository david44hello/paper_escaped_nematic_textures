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

/-- Pair an ordinary coordinate gradient with a tangent vector. -/
def cov (a : Coord) : Coord →L[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ a).toContinuousLinearMap

theorem cov_apply (a y : Coord) : cov a y = a ⬝ᵥ y := rfl

/-- Scalar composition of three arbitrary scalar functions, with the
gradient specified by the classical chain rule and the composed trace. -/
def compose (v : Fin 3 → Scalar) (F : Coord → ℝ) (A : Coord → Coord) : Scalar where
  val x := F (fun i => (v i).val x)
  g x := (Matrix.of (fun i => (v i).g x))ᵀ *ᵥ A (fun i => (v i).val x)
  tr x := F (fun i => (v i).tr x)

/-- Textbook Sobolev chain rule and trace compatibility on the domain.
The input applies to arbitrary bounded triples and C¹ functions vanishing
at zero. There is no constraint on the range except boundedness. -/
def ChainRule (D : Body) : Prop :=
  ∀ (v : Fin 3 → Scalar), (∀ i, (v i).H1 D) → ∀ M : ℝ,
    (∀ᵐ x ∂D.μ, ∀ i, |(v i).val x| ≤ M) →
    (∀ᵐ x ∂D.σ, ∀ i, |(v i).tr x| ≤ M) →
    ∀ (F : Coord → ℝ) (A : Coord → Coord), F 0 = 0 → Continuous A →
      (∀ y, HasFDerivAt F (cov (A y)) y) → (compose v F A).H1 D

def Gradient (A : Coord → Coord) : Prop :=
  Continuous A ∧ ∃ F : Coord → ℝ, F 0 = 0 ∧ ∀ y, HasFDerivAt F (cov (A y)) y

theorem gradient_const (a : Coord) : Gradient (fun _ => a) :=
  ⟨continuous_const, cov a, map_zero _, fun _ => (cov a).hasFDerivAt⟩

theorem component_le {v : Coord} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1)
    (i : Fin 3) : |v i| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
  fin_cases i <;> simp only [one_pow, Fin.reduceFinMk] <;> linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

variable {D : Body} {d : Director} {c : Coord}

/-- Realize the lab gradient of a target potential by a scalar Sobolev
function. Its boundary value is the same scalar at every trace point a.e. -/
theorem realize (hd : d.H1 D) (ht : ∀ᵐ x ∂D.σ, d.tr x = c) (hc : ChainRule D)
    {A : Coord → Coord} (hA : Gradient A) :
    ∃ f : Scalar, f.H1 D ∧ (∃ a, ∀ᵐ x ∂D.σ, f.tr x = a) ∧
      ∀ x, f.g x = (d.G x)ᵀ *ᵥ A (d.n x) := by
  obtain ⟨hcont, F, h0, hF⟩ := hA
  refine ⟨compose d.component F A, hc d.component hd.1 1 ?_ ?_ F A h0 hcont hF,
    ⟨F c, ?_⟩, fun _ => rfl⟩
  · exact Eventually.of_forall fun x => component_le (d.frame x).unit
  · exact hd.2.mono fun _ hx => component_le hx
  · exact ht.mono fun _ hx => congrArg F hx

/-- Pairing any two exact one-forms on the target with a fixed coordinate
direction in the domain gives an integrable function with zero integral. -/
theorem exact_pair (hd : d.H1 D) (ht : ∀ᵐ x ∂D.σ, d.tr x = c)
    (hg : Published.ConstantTraceMinors D) (hc : ChainRule D)
    {A B : Coord → Coord} (hA : Gradient A) (hB : Gradient B) (i : Fin 3) :
    Vanishes D (fun x => (d.n x ⬝ᵥ (A (d.n x) ⨯₃ B (d.n x))) * current d x i) := by
  obtain ⟨f, hf, tf, gf⟩ := realize hd ht hc hA
  obtain ⟨g, hk, tg, gg⟩ := realize hd ht hc hB
  apply (cross_integral hg f g hf hk tf tg i).congr
  intro x
  rw [gf, gg, cross_gradient]
  rfl

end Pullback
end Nematic
