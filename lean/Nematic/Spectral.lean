-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SpectralRepresentatives
public import Nematic.SpectralExample

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic
namespace Spectral

/-! ## Defect cores, Theorem 2(c)

Use `defect_cores` for a laboratory tensor with weak derivatives and
the hypotheses on the potential. It constructs an ordered spectral jet
and proves both estimates, including the case of infinite bulk energy.

For an integrable bulk excess, `comparison` and `threshold_comparison`
return the conclusions of `Core.core_comparison` directly.
`exists_comparison` constructs the spectral jet while preserving the
given representatives pointwise.

The external analytic inputs are `Kato`, `ChainRule` or its Lipschitz
form `LipschitzChain`, and the scalar density or Green formula in the
chosen branch of `Boundary`. The first elastic branch requires no
boundary data. `Example.sharp` checks an explicit nonconstant curve.
-/

variable {D : Body} [IsFiniteMeasure D.μ] {J : Space → CoreJet}
  {U : Set Entries} {F : Entries → Entries} {fB : Mat → ℝ}
  {G : Core.Tensor → ℝ} {feq L₁ L₂ L₃ S η : ℝ}

/-- Theorem 2(c) for a supplied local spectral lift. The analytic inputs
are the undifferentiated perturbation theorem, the scalar chain rule
and the boundary inputs specific to the chosen branch. -/
theorem comparison (hk : Kato U F) (chain : ChainRule D)
    (law : Core.BulkLaw fB feq G S) (h : Field D J)
    (hl : ∀ᵐ x ∂D.μ, 0 < (J x).gap → Lift F (J x))
    (hb : Integrable (fun x => fB (J x).Q - feq) D.μ)
    (h₁ : 0 < L₁) (hc : Conditions D J L₂ L₃) (hη : η ∈ Ioo (0 : ℝ) 1) :
    WeakProjection D J U ∧ 0 < Core.bulkFloor fB feq G η S ∧
    Core.Conclusions D.μ J fB feq L₁ L₂ L₃ η S (Core.bulkFloor fB feq G η S) := by
  have hd := data hk h law hl hb
  exact ⟨weak_projection hk chain h hl, Core.core_comparison law hd h₁ (regime h hd hc) hη⟩

/-- In the Lipschitz form of the chain rule, the weak representatives
also extend to the full threshold sets in the statement of Theorem 2(c). -/
theorem threshold_comparison (ho : IsOpen D.region) (hk : Kato U F)
    (chain : LipschitzChain D) (law : Core.BulkLaw fB feq G S) (h : Field D J)
    (hl : ∀ᵐ x ∂D.μ, 0 < (J x).gap → Lift F (J x))
    (hb : Integrable (fun x => fB (J x).Q - feq) D.μ)
    (h₁ : 0 < L₁) (hc : Conditions D J L₂ L₃) (hη : η ∈ Ioo (0 : ℝ) 1) :
    ThresholdProjection D J ∧ 0 < Core.bulkFloor fB feq G η S ∧
    Core.Conclusions D.μ J fB feq L₁ L₂ L₃ η S (Core.bulkFloor fB feq G η S) :=
  ⟨threshold_projection ho hk chain law h hl,
    (comparison hk chain.smooth law h hl hb h₁ hc hη).2⟩

/-- Start with the laboratory tensor and its weak derivatives. The same
spectral data work simultaneously for all elastic constants and thresholds. -/
theorem exists_comparison (ho : IsOpen D.region) (hk : Kato U F) (chain : LipschitzChain D)
    (law : Core.BulkLaw fB feq G S) (A : Space → Mat) (H : Space → Fin 3 → Mat)
    (hm : Measurable (fun x => entries (A x)))
    (hs : ∀ x, (A x).transpose = A x) (ht : ∀ x, (A x).trace = 0)
    (hh : ∀ x k, (H x k).transpose = H x k)
    (hw : ∀ i j, W12 D (fun x => A x i j) (fun x k => H x k i j))
    (hb : Integrable (fun x => fB (A x) - feq) D.μ) :
    ∃ J : Space → CoreJet, (∀ x, (J x).Q = A x) ∧ (∀ x, (J x).dQ = H x) ∧
      WeakProjection D J U ∧ ThresholdProjection D J ∧ Core.Data D.μ J fB feq ∧
      ∀ L₁ L₂ L₃ η : ℝ, 0 < L₁ → Conditions D J L₂ L₃ → η ∈ Ioo (0 : ℝ) 1 →
        0 < Core.bulkFloor fB feq G η S ∧
        Core.Conclusions D.μ J fB feq L₁ L₂ L₃ η S (Core.bulkFloor fB feq G η S) := by
  obtain ⟨J, hq, hd, h, hl⟩ := hk.field A H hm hs ht hh hw
  have ha := ae_of_all D.μ hl
  have hdata := data hk h law ha (by simpa only [hq] using hb)
  exact ⟨J, hq, hd, weak_projection hk chain.smooth h ha,
    threshold_projection ho hk chain law h ha, hdata, fun _ _ _ _ h₁ hc hη =>
    Core.core_comparison law hdata h₁ (regime h hdata hc) hη⟩

omit [IsFiniteMeasure D.μ] in
/-- Theorem 2(c) from a W¹,² symmetric trace-free tensor, allowing
infinite bulk energy. Neither differentiability identities nor the
continuity or choice of ordered eigenvalues are inputs. The data of
one spectral representative serve all thresholds and all branches. -/
theorem defect_cores (ho : IsOpen D.region) (hb : Bornology.IsBounded D.region)
    (hk : Kato U F) (chain : LipschitzChain D) (b : Potential fB feq S)
    (A : Space → Mat) (H : Space → Fin 3 → Mat)
    (hs : ∀ᵐ x ∂D.μ, (A x).transpose = A x ∧ (A x).trace = 0)
    (hw : ∀ i j, W12 D (fun x => A x i j) (fun x k => H x k i j)) :
    ∃ J : Space → CoreJet, (fun x => (J x).Q) =ᵐ[D.μ] A ∧
      (fun x => (J x).dQ) =ᵐ[D.μ] H ∧ Field D J ∧
      (∀ x, 0 < (J x).gap → Lift F (J x)) ∧
      (∀ x, 0 < (J x).gap → (J x).Differential) ∧
      ∀ L₁ L₂ L₃ η : ℝ, 0 < L₁ → Conditions D J L₂ L₃ → η ∈ Ioo (0 : ℝ) 1 →
        Estimates D J fB feq L₁ L₂ L₃ S η (Core.bulkFloor fB feq orderedGap η S) := by
  let : IsFiniteMeasure D.μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨J, hq, hd, h, hl⟩ := representatives ho hk A H hs hw
  exact ⟨J, hq, hd, h, hl, fun x hg => differential (hl x hg).realized,
    fun _ _ _ _ h₁ hc hη => extended_comparison ho hk chain b h (ae_of_all D.μ hl) h₁ hc hη⟩

end Spectral
end Nematic
