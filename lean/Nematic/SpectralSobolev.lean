-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SpectralKato

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic
namespace Spectral

/-- The textbook scalar Sobolev chain rule on a bounded domain,
for globally smooth functions of compact support on the target. -/
def ChainRule (D : Body) : Prop :=
  ∀ (u : Space → Entries) (du : Space → Fin 3 → Entries),
    (∀ i j, W12 D (fun x => u x i j) (fun x k => du x k i j)) →
    ∀ f : Entries → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      W12 D (fun x => f (u x)) (fun x k => fderiv ℝ f (u x) (du x k))

/-- Localize on compact subsets of the open target. The preimages in
physical space need not be open. -/
theorem cutoff {U K : Set Entries} {f : Entries → ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hs : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : Entries → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ A ∈ K, g =ᶠ[𝓝 A] f := by
  obtain ⟨V, hv, hkv, hvu, hc⟩ := exists_open_between_and_isCompact_closure hK hU hs
  obtain ⟨W, hw, hkw, hwv⟩ := normal_exists_closure_subset hK.isClosed hv hkv
  obtain ⟨χ, hχ, _, supp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hv isClosed_closure hwv
  have hcomp : HasCompactSupport χ := by simpa only [HasCompactSupport, tsupport, supp] using hc
  refine ⟨χ * f, contDiff_iff_contDiffAt.mpr ?_, hcomp.mul_right, ?_⟩
  · intro A
    by_cases ha : A ∈ closure V
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hvu ha)))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ha] with B hb
      have hz : χ B = 0 := Function.notMem_support.mp (by
        rw [supp]
        exact fun h => hb (subset_closure h))
      simp [hz]
  · intro A ha
    filter_upwards [hw.mem_nhds (hkw ha)] with B hb
    simp [(hone B).mp (subset_closure hb)]

variable {D : Body} {J : Space → CoreJet} {U : Set Entries} {F : Entries → Entries}
  {fB : Mat → ℝ} {feq S : ℝ} {G : Core.Tensor → ℝ}

/-- A weak derivative on the gap set, defined via ambient Sobolev
representatives on compact target patches. -/
def WeakProjection (D : Body) (J : Space → CoreJet) (U : Set Entries) : Prop :=
  ∀ K : Set Entries, IsCompact K → K ⊆ U → ∀ i j, ∃ f g, W12 D f g ∧
    ∀ᵐ x ∂D.μ, 0 < (J x).gap → entries (J x).Q ∈ K →
      f x = (J x).P i j ∧ ∀ k, g x k = (J x).dP k i j

theorem weak_projection (hk : Kato U F) (chain : ChainRule D) (h : Field D J)
    (hl : ∀ᵐ x ∂D.μ, 0 < (J x).gap → Lift F (J x)) : WeakProjection D J U := by
  intro K hc hs i j
  obtain ⟨f, hf, hfc, he⟩ := cutoff hk.domain hc hs (hk.smooth i j)
  refine ⟨_, _, chain (fun x => entries (J x).Q) (fun x k => entries ((J x).dQ k))
    h.weak f hf hfc, ?_⟩
  filter_upwards [hl] with x hx
  intro hg ha
  have heq := he _ ha
  refine ⟨heq.self_of_nhds.trans (congrFun (congrFun (hx hg).projection i) j), fun k => ?_⟩
  rw [heq.fderiv_eq, (hx hg).derivative hk hg]

theorem Field.gradient (h : Field D J) (i j k : Fin 3) :
    MemLp (fun x => (J x).dQ i j k) 2 D.μ :=
  (h.weak j k).gradient i

theorem Field.coordinates (h : Field D J) :
    Measurable (fun x => Core.coordinates (J x).Q) := by
  have he (i j : Fin 3) : Measurable (fun x => (J x).Q i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h.measurable)
  apply Measurable.of_eval
  intro i
  fin_cases i <;> exact he _ _

theorem Field.gap (h : Field D J) (law : Core.BulkLaw fB feq G S) :
    Measurable (fun x => (J x).gap) := by
  simpa only [Function.comp_def, law.gap] using law.continuousGap.measurable.comp h.coordinates

/-- Measurability follows in the laboratory frame, without a measurable
choice of eigenbasis. -/
theorem Field.projection (h : Field D J) (hk : Kato U F)
    (hl : ∀ᵐ x ∂D.μ, 0 < (J x).gap → Lift F (J x))
    (hm : Measurable (fun x => (J x).gap)) :
    AEStronglyMeasurable (fun x => (J x).gradP) (D.μ.restrict {x | 0 < (J x).gap}) := by
  have he (k i j : Fin 3) : AEMeasurable (fun x => (J x).dP k i j)
      (D.μ.restrict {x | 0 < (J x).gap}) := by
    have hd : AEMeasurable (fun x => entries ((J x).dQ k)) D.μ :=
      .of_eval fun a => .of_eval fun b => (h.gradient k a b).aestronglyMeasurable.aemeasurable
    have ha : Continuous (fun p : (Entries →L[ℝ] ℝ) × Entries => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have hf := (measurable_fderiv ℝ (fun A => F A i j)).comp h.measurable
    refine (ha.measurable.comp_aemeasurable (hf.aemeasurable.prodMk hd)).restrict.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_lt measurable_const hm)]
    filter_upwards [hl] with x hx
    exact fun hg => ((hx hg).derivative hk hg k i j).symm
  apply AEMeasurable.aestronglyMeasurable
  exact Finset.aemeasurable_fun_sum _ fun k _ => Finset.aemeasurable_fun_sum _ fun i _ =>
    Finset.aemeasurable_fun_sum _ fun j _ => (he k i j).pow_const 2

theorem data (hk : Kato U F) (h : Field D J) (law : Core.BulkLaw fB feq G S)
    (hl : ∀ᵐ x ∂D.μ, 0 < (J x).gap → Lift F (J x))
    (hb : Integrable (fun x => fB (J x).Q - feq) D.μ) : Core.Data D.μ J fB feq where
  gradient := h.gradient
  gap := h.gap law
  projection := h.projection hk hl (h.gap law)
  differential := hl.mono fun _ hx hg => differential (hx hg).realized
  bulk := hb
  minimum := ae_of_all _ fun x => by
    simpa only [Core.matrix_coordinates] using law.nonnegative (Core.coordinates (J x).Q)

end Spectral
end Nematic
