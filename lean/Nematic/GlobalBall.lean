-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.GlobalFrame

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic.Global

open Flux

/-- Whole-space testing of the charge equation. There are no boundary
conditions on the potential. -/
def ChargeTest (d : Director) (c : Charges) : Prop :=
  ∀ f : Space → ℝ, LipschitzWith 1 f →
    ∃ g : Space → Space, (∀ᵐ x, ‖g x‖ ≤ 1) ∧
      (∀ᵐ x, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
      Integrable (fun x => ⟪g x, current d x⟫_ℝ) ∧
      (∫ x, ⟪g x, current d x⟫_ℝ) = -(4*π)*c.eval f

variable {d : Director} {v : Coord} {K : Set Space} {D : Body} {c : Charges}

theorem current_zero {x : Space} (h : d.G x = 0) : current d x = 0 := by
  apply WithLp.ofLp_injective
  have he := Pullback.adj_lab d x (d.n x)
  rw [Pullback.unit_dot, one_smul, h] at he
  rw [← he]
  simp

theorem energy_zero {x : Space} (h : d.G x = 0) (s t k q : ℝ) :
    (d.jet x).energy s t k q = 0 := by
  simp [energy_lab, h, frob, nullTerm]

/-- Suppose the lab gradient vanishes almost everywhere outside K.
An observable that vanishes at zero lab gradient then has the same integral
on every region containing K as on all of space. -/
theorem integral_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hz : ∀ᵐ x, x ∉ K → d.G x = 0) (hi : K ⊆ D.region)
    {F : Space → E} (hF : ∀ x, d.G x = 0 → F x = 0) :
    (∫ x, F x ∂D.μ) = ∫ x, F x := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hz] with x hx h
  exact hF x (hx (mt (@hi x) h))

theorem ChargeTest.restrict (hc : ChargeTest d c)
    (hz : ∀ᵐ x, x ∉ K → d.G x = 0) (hi : K ⊆ D.region) :
    Published.ChargeTest D d c := by
  intro f hf
  obtain ⟨g, hg, he, hint, heq⟩ := hc f hf
  refine ⟨g, ae_restrict_of_ae hg, ae_restrict_of_ae he, hint.restrict, ?_⟩
  refine Eq.trans (integral_restrict hz hi ?_) heq
  intro x hx
  rw [current_zero hx, inner_zero_right]

theorem energy_restrict (hz : ∀ᵐ x, x ∉ K → d.G x = 0) (hi : K ⊆ D.region)
    (s t k q : ℝ) : d.elastic D s t k q = energy d s t k q :=
  integral_restrict hz hi (fun _ hx => energy_zero hx s t k q)

end Nematic.Global
