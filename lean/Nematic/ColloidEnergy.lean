-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Current

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology Matrix
namespace Nematic
namespace Colloid

/-! Theorem 2(b), Step 2.2. We use the exterior measure even for fields
constant near infinity. Only the six gradient entries have to be in L². -/

export Flux (minors current norm_minors norm_current mass_integrable)

theorem Surface.locality (P : Surface) (f g : Space → Coord)
    (h : EqOn f g (frontier P.body.region)) (x : Space) (hx : x ∈ frontier P.body.region) :
    P.tang f x = P.tang g x := by
  ext i j
  simp only [Surface.tang, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro l _
  refine congrArg ((P.basis x).O l i * ·) (EventuallyEq.deriv_eq ?_)
  filter_upwards [P.along x hx j] with t ht using congrFun (h ht) l

/-- Project the normal derivative onto its unit principal direction.
The sign convention is dν(eᵢ) = κᵢ eᵢ. -/
theorem Surface.shape (P : Surface) {x : Space} (hx : x ∈ frontier P.body.region) :
    P.tang P.body.ν x 0 0 = P.κ₁ x ∧ P.tang P.body.ν x 1 1 = P.κ₂ x := by
  have h (i : Fin 3) (hi : i ≠ 2) :
      P.tang P.body.ν x i i = if i = 0 then P.κ₁ x else P.κ₂ x := by
    have hcol := congrArg (fun M : Mat => M i i) (P.basis x).ortho
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hcol
    simp only [tang, Matrix.of_apply, fun l => (P.principal x hx i hi l).deriv]
    conv_rhs => rw [← mul_one (if i = 0 then P.κ₁ x else P.κ₂ x), ← hcol, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  exact ⟨by simpa using h 0 (by decide), by simpa using h 1 (by decide)⟩

/-- Tangential trace of V dotted with the exterior domain's normal
(minus the third frame vector). The normal derivatives cancel. -/
def traceDensity (v : Coord) (A : Mat) : ℝ :=
  v 2 * (A 0 0 + A 1 1) - v 0 * A 2 0 - v 1 * A 2 1

theorem normal_cancellation (v : Coord) (A : Mat) :
    saddle v A ⬝ᵥ (-axial 1) = traceDensity v A := by
  simp [saddle, axial, traceDensity, Matrix.mulVec, dotProduct, Matrix.trace,
    Matrix.diag, Fin.sum_univ_succ]
  ring

variable {P : Surface} {d : Director} {s t k q : ℝ}

theorem axis_in_frame (e : Frame) : e.Oᵀ *ᵥ e.axis = axial 1 := by
  have h : e.O *ᵥ axial 1 = e.axis := by
    funext i
    simp [Frame.axis, axial, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [← h, Matrix.mulVec_mulVec, e.ortho, Matrix.one_mulVec]

theorem boundary_density (ha : Anchored P d) {x : Space} (hx : x ∈ frontier P.body.region) :
    boundaryFlux P d x = 2 * P.mean x := by
  have hn : P.ext.ν x = -P.body.ν x := rfl
  rw [boundaryFlux, hn, Matrix.mulVec_neg, ha hx, P.axis x hx, axis_in_frame,
    normal_cancellation, P.locality _ _ ha x hx]
  simp [traceDensity, axial, Surface.mean, (P.shape hx).1, (P.shape hx).2]
  ring

theorem null_integral (ha : Anchored P d) (ht : NullTrace P d) :
    (∫ x, nullTerm (d.G x) ∂P.ext.μ) = 2 * P.meanIntegral := by
  rw [ht, Surface.meanIntegral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [P.supported] with x hx using boundary_density ha hx

theorem det_integral (ha : Anchored P d) (ht : NullTrace P d) :
    (∫ x, (d.jet x).det ∂P.ext.μ) = -P.meanIntegral := by
  have h := null_integral ha ht
  simp only [Director.G, Frame.lab_null, integral_const_mul] at h
  linarith

theorem shift (hf : FiniteJet P.ext.μ d.jet) (ha : Anchored P d) (ht : NullTrace P d)
    (s t k q r : ℝ) : d.elastic P.ext s t k q =
      d.elastic P.ext s t k r + (q - r) * P.meanIntegral := by
  unfold Director.elastic
  rw [energy_shift hf s t k q r, det_integral ha ht]
  ring

theorem curvature_bound (hf : FiniteJet P.ext.μ d.jet) (ha : Anchored P d)
    (ht : NullTrace P d) (hs : 0 < s) (htw : 0 < t) (hk : 0 < k) (q : ℝ) :
    q * P.meanIntegral ≤ d.elastic P.ext s t k q := by
  have hzero : 0 ≤ d.elastic P.ext s t k 0 := by
    apply integral_nonneg
    intro x
    simp only [Jet.energy, zero_mul, sub_zero]
    positivity
  rw [shift hf ha ht s t k q 0, sub_zero]
  exact le_add_of_nonneg_left hzero

theorem integrated_ratio (hf : FiniteJet P.ext.μ d.jet)
    (hr : ∀ j : Jet, ratio (min s t) k q * j.mass ≤ j.energy s t k q) :
    4 * π * ratio (min s t) k q * lengthExt P d ≤ d.elastic P.ext s t k q := by
  unfold lengthExt Director.elastic
  simp only [norm_current]
  rw [show ∀ a b : ℝ, 4 * π * a * (b / (4 * π)) = a * b by
        intro a b; field_simp, ← integral_const_mul]
  exact integral_mono ((mass_integrable hf).const_mul _) (hf.energy _ _ _ _) (fun x => hr _)

theorem shifted_bound (hf : FiniteJet P.ext.μ d.jet) (ha : Anchored P d)
    (ht : NullTrace P d) (q : ℝ) {r : ℝ}
    (hr : ∀ j : Jet, ratio (min s t) k r * j.mass ≤ j.energy s t k r) :
    comparison P d s t k q r ≤ d.elastic P.ext s t k q := by
  rw [shift hf ha ht s t k q r]
  exact add_le_add_left (integrated_ratio hf hr) _

/-- The actual exterior energy is an upper bound for the whole nonempty
image, so no regularity assumption on the piecewise ratio is needed. -/
theorem envelope (hf : FiniteJet P.ext.μ d.jet) (ha : Anchored P d)
    (ht : NullTrace P d) (hs : 0 < s) (htw : 0 < t) (q : ℝ)
    (hr : ∀ r ∈ Icc 0 (2 * min s t), ∀ j : Jet,
      ratio (min s t) k r * j.mass ≤ j.energy s t k r) :
    sSup (comparison P d s t k q '' Icc 0 (2 * min s t)) ≤ d.elastic P.ext s t k q := by
  apply csSup_le ((nonempty_Icc.mpr (by positivity)).image _)
  rintro _ ⟨r, h, rfl⟩
  exact shifted_bound hf ha ht q (hr r h)

end Colloid
end Nematic
