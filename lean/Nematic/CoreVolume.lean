-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Infinite

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Spectral
open Nematic.Infinite

variable {D : Body} [IsFiniteMeasure D.μ] {J : Space → CoreJet}
  {U : Set Entries} {F : Entries → Entries} {fB : Mat → ℝ}
  {feq L₁ L₂ L₃ S η β : ℝ}

/-- Finite total energy bounds the volume of the entire low-gap region.
No bound on the diameter of its components is asserted. -/
theorem Estimates.volume_bound (h : Spectral.Estimates D J fB feq L₁ L₂ L₃ S η β)
    (h₁ : 0 < L₁)
    (hi : Integrable (fun x => (J x).density L₁ L₂ L₃ fB feq) D.μ) :
    D.μ.real (Core.region J η S) ≤
      (∫ x, (J x).density L₁ L₂ L₃ fB feq ∂D.μ) / β := by
  have hg := h.global_bound
  rw [extendedIntegral_eq hi, EReal.coe_le_coe_iff] at hg
  have hn : 0 ≤ ∫ x in Core.exterior J η S, (J x).gradP ∂D.μ := by
    apply integral_nonneg
    intro x
    unfold CoreJet.gradP frob
    positivity
  rw [le_div_iff₀' h.positive]
  exact le_trans (le_add_of_nonneg_left (by positivity)) hg

/-- Theorem 2(c), finite-volume domains. One representative provides
local Sobolev eigenvectors, the two energy estimates, and the resulting
volume bound whenever the physical density is integrable. -/
theorem core_volume (ho : IsOpen D.region) (chain : LipschitzChain D)
    (b : Potential fB feq S) (A : Space → Mat) (H : Space → Fin 3 → Mat)
    (hs : ∀ᵐ x ∂D.μ, (A x).transpose = A x ∧ (A x).trace = 0)
    (hw : ∀ i j, W12 D (fun x => A x i j) (fun x k => H x k i j)) :
    ∃ J : Space → CoreJet, (fun x => (J x).Q) =ᵐ[D.μ] A ∧
      (fun x => (J x).dQ) =ᵐ[D.μ] H ∧ Spectral.Field D J ∧ EigenvectorCharts D J ∧
      (∀ x, 0 < (J x).gap → (J x).Differential) ∧
      ∀ L₁ L₂ L₃ η : ℝ, 0 < L₁ → Conditions D J L₂ L₃ → η ∈ Ioo (0 : ℝ) 1 →
        let β := Core.bulkFloor fB feq orderedGap η S
        Spectral.Estimates D J fB feq L₁ L₂ L₃ S η β ∧
        (Integrable (fun x => (J x).density L₁ L₂ L₃ fB feq) D.μ →
          D.μ.real (Core.region J η S) ≤ (∫ x, (J x).density L₁ L₂ L₃ fB feq ∂D.μ) / β) := by
  obtain ⟨U,F,hk⟩ := exists_kato
  obtain ⟨J,hq,hd,h,_,hj,he⟩ := Infinite.finite_defect_cores ho hk chain b A H hs hw
  have h₀ := he 1 0 0 (1/2) one_pos (.inl ⟨le_rfl,rfl⟩) (by constructor <;> norm_num)
  have hz : ZeroLipschitzChain D := fun u du hdu f C hf _ => chain u du hdu f C hf
  have hc := local_eigenvectors hz h₀.projection (ae_of_all _ hj)
  refine ⟨J,hq,hd,h,hc,hj,?_⟩
  intro L₁ L₂ L₃ η h₁ ht hη
  have hh := he L₁ L₂ L₃ η h₁ ht hη
  exact ⟨hh,hh.volume_bound h₁⟩

end Spectral

end Nematic
