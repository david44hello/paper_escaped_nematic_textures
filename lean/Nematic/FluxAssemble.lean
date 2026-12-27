-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.FluxCellTest

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped ContDiff
namespace LocalFlux
open RigidMove Pair

variable {u : Space → Coord} {c : Charges} {φ : Space → ℝ}

theorem smooth_place (Q : Frame) (o : Space) : ContDiff ℝ ∞ (place Q o) :=
  (rotation Q).toContinuousLinearEquiv.contDiff.add contDiff_const

theorem support_comp {Q : Frame} {o x : Space}
    (h : x ∈ tsupport (φ ∘ place Q o)) : place Q o x ∈ tsupport φ := by
  by_contra hn
  have he : φ ∘ place Q o =ᶠ[𝓝 x] 0 :=
    ((place Q o).continuous.tendsto x).eventually (notMem_tsupport_iff_eventuallyEq.mp hn)
  exact notMem_tsupport_iff_eventuallyEq.mpr he h

theorem local_index (law : BoundaryFormula) (calcJ : Calculus)
    (hu : ∀ y, Tubes.UnitVec (u y)) (hs : ContDiffOn ℝ ∞ u (range c.a)ᶜ)
    {i : Fin c.size} (hi : Index u (c.a i) (c.d i))
    (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hone : ∀ᶠ x in 𝓝 (c.a i), φ x = 1)
    (he : ∀ j, j ≠ i → c.a j ∉ tsupport φ) :
    pairing (Colloid.bcl u) φ = -(4*π) * (c.d i : ℝ) := by
  obtain ⟨Q,o,z,hz,hflux⟩ := hi
  change place Q o (Tubes.tip z) = c.a i at hz
  let χ := φ ∘ place Q o
  let m := inChart Q o u
  have hm (y : Space) : Tubes.UnitVec (m y) := unit_back Q (hu _)
  have hx (x : Space) (h : x ∈ tsupport χ) (hne : x ≠ Tubes.tip z) :
      ContDiffAt ℝ ∞ u (place Q o x) := by
    have hh : place Q o x ∈ (range c.a)ᶜ := by
      rintro ⟨j,hj⟩
      by_cases hji : j = i
      · subst j
        exact hne ((place Q o).injective (hj.symm.trans hz.symm))
      exact he j hji (hj.symm ▸ support_comp h)
    exact hs.contDiffAt ((finite_range c.a).isClosed.isOpen_compl.mem_nhds hh)
  have h1 : ∀ᶠ x in 𝓝 (Tubes.tip z), χ x = 1 :=
    (show Tendsto (place Q o) (𝓝 (Tubes.tip z)) (𝓝 (c.a i)) by
      rw [← hz]; exact (place Q o).continuous.tendsto _).eventually hone
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a, ha, heq, hcell⟩ := (hpos.and
    (hflux.and (cell_small (U := {x | χ x = 1}) h1))).exists
  have hc' : HasCompactSupport χ := hc.comp_homeomorph (place Q o).toHomeomorph
  have hf := excise (m := m) (χ := χ) law calcJ ha hm (hp.comp (smooth_place Q o)) hc'
    (fun _ h => hcell h) (fun x h hne => (calcJ.2.1 u Q o x (hx x h hne)).1)
  rw [← heq]
  refine Eq.trans ?_ hf
  unfold pairing
  rw [← integral_place Q o]
  apply integral_congr_ae
  have ha' : ∀ᵐ x : Space, x ≠ Tubes.tip z := by simp [ae_iff]
  filter_upwards [ha'] with x hne
  have hd : HasFDerivAt (place Q o) (rotation Q).toContinuousLinearEquiv.toContinuousLinearMap x :=
    (rotation Q).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const o
  have hd' := (hp.differentiable (by simp) _).hasFDerivAt.comp x hd
  change fderiv ℝ φ (place Q o x) (Colloid.bcl u (place Q o x)) =
    fderiv ℝ (φ ∘ place Q o) x (Colloid.bcl m x)
  rw [hd'.fderiv]
  change _ = fderiv ℝ φ (place Q o x) (rotation Q (Colloid.bcl (inChart Q o u) x))
  by_cases h : x ∈ tsupport χ
  · rw [(calcJ.2.1 u Q o x (hx x h hne)).2]
    rfl
  have hh : place Q o x ∉ tsupport φ := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have hs' : Tendsto (place Q o).symm (𝓝 (place Q o x)) (𝓝 x) := by
      simpa using (place Q o).symm.continuous.tendsto (place Q o x)
    have ht := (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto hs'
    filter_upwards [ht] with y hy
    change φ (place Q o ((place Q o).symm y)) = 0 at hy
    simpa using hy
  simp [fderiv_of_notMem_tsupport ℝ hh]

theorem source (law : BoundaryFormula) (calcJ : Calculus) (atoms : Isolated) : DegreeCurrent := by
  intro u v c hinj hu _ hs hi hx
  have hu' := calcJ.2.2 u _ (finite_range c.a) hu hs hi
  apply atoms _ c hu' hinj
  · intro φ hp hc ha
    apply test_zero hp hc
    intro x h
    have ht : x ∈ (range c.a)ᶜ := by
      rintro ⟨i,rfl⟩
      exact ha i h
    exact calcJ.1 u x (hs.contDiffAt ((finite_range c.a).isClosed.isOpen_compl.mem_nhds ht)) hu
  · intro i χ hp hc h1 he
    exact local_index law calcJ hu hs (hx i) hp hc h1 he

end LocalFlux

end Nematic
