-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Stationary

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Stationary

theorem ratios (c : Leslie) {ζ : ℝ} (h : ζ ≠ 0) :
    gain c ζ = gain c 1 := by
  unfold gain enstrophyBound
  split <;> simp only [one_pow, div_eq_mul_inv, mul_inv_rev, inv_inv] <;>
    field_simp <;> ring

/-- For either nonzero sign of the activity, the improved ceiling gains more
than a factor of four for the two measured viscosity sets. The intervals
also certify the two-decimal rounding in the table. -/
theorem material_gains (ζ : ℝ) (h : ζ ≠ 0) :
    mbba.Admissible ∧ fiveCB.Admissible ∧ illustrative.Admissible ∧
    2*mbba.perp ≤ mbba.ext ∧ 2*fiveCB.perp ≤ fiveCB.ext ∧
    illustrative.ext < 2*illustrative.perp ∧
    gain mbba ζ ∈ Ioo (4.355:ℝ) 4.365 ∧
    gain fiveCB ζ ∈ Ioo (4.895:ℝ) 4.905 ∧
    gain illustrative ζ ∈ Ioo (2.605:ℝ) 2.615 := by
  rw [ratios mbba h, ratios fiveCB h, ratios illustrative h]
  have m : mbba.Admissible := by
    constructor <;> norm_num [mbba, Leslie.γ₂, Leslie.γ₁, Leslie.M₃, Leslie.ext, Leslie.bf]
  have f : fiveCB.Admissible := by
    constructor <;> norm_num [fiveCB, Leslie.γ₂, Leslie.γ₁, Leslie.M₃, Leslie.ext, Leslie.bf]
  have i : illustrative.Admissible := by
    constructor <;> norm_num [illustrative, Leslie.γ₂, Leslie.γ₁, Leslie.M₃, Leslie.ext, Leslie.bf]
  refine ⟨m,f,i,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [mem_Ioo, gain, enstrophyBound, mbba, fiveCB, illustrative, Leslie.γ₂,
      Leslie.γ₁, Leslie.M₃, Leslie.ext, Leslie.bf, Leslie.least, Leslie.perp, min_def]

/-- If the axial direction is tangent to a smooth wall and the velocity
vanishes on it, the axial strain at that point vanishes. A wall curve
through the point realizes the tangent vector. -/
theorem tangent_strain (u : Space → ℝ) (x : Space) (curve : ℝ → Space)
    (hu : DifferentiableAt ℝ u x) (h0 : curve 0 = x)
    (hc : HasDerivAt curve (EuclideanSpace.single 2 1) 0)
    (hw : ∀ᶠ t in 𝓝 (0:ℝ), u (curve t) = 0) :
    fderiv ℝ u x (EuclideanSpace.single 2 1) = 0 := by
  subst x
  have hd := hu.hasFDerivAt.comp_hasDerivAt 0 hc
  exact hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hw)

end Stationary

end Nematic
