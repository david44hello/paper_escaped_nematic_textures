-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SurfaceTraceNull

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Matrix ContDiff Real
namespace Nematic.SurfaceTrace
open Colloid Global

/-! Surface geometry and degree. The area formula is the ordinary
oriented degree formula applied to a smooth lift. The two principal
derivatives identify its signed area integrand with Gaussian curvature. -/

variable {P : Surface} {d : Director} {deg : Degree} {g : ℕ}
  {c : Coord} {F : Space → Coord}

theorem Lift.continuous_matrix (hF : Lift P c F) : Continuous (derivativeMatrix F) := by
  apply _root_.continuous_matrix
  exact fun i j => ((hF.test i).partial j).smooth.continuous

theorem normal_lift_eq (hF : Lift P 0 F) :
    EqOn F P.body.ν (frontier P.body.region) := by
  intro x hx
  funext i
  simpa using hF.eq x hx i

theorem Particle.gauss_integrable (hp : Particle P) : Integrable P.gauss P.body.σ := by
  obtain ⟨N, hN⟩ := hp.lift 0
  have h : Continuous (fun x => jac (N x) (derivativeMatrix N x) (N x)) :=
    hN.smooth.continuous.dotProduct
      (hN.continuous_matrix.matrix_transpose.matrix_adjugate.matrix_mulVec hN.smooth.continuous)
  apply (hp.integrable h).congr
  filter_upwards [P.supported] with x hx
  rw [normal_lift_eq hN hx, gauss_contraction hN hx]

theorem Particle.mean_integrable (hp : Particle P) : Integrable P.mean P.body.σ := by
  obtain ⟨N, hN⟩ := hp.lift 0
  have hn := hN.smooth.continuous
  have hm := hN.continuous_matrix
  have h : Continuous (fun x => saddle (N x) (derivativeMatrix N x) ⬝ᵥ (-N x)) :=
    ((hm.matrix_mulVec hn).sub (hm.matrix_trace.smul hn)).dotProduct hn.neg
  apply ((hp.integrable h).div_const 2).congr
  filter_upwards [P.supported] with x hx
  rw [normal_lift_eq hN hx, show -P.body.ν x = P.ext.ν x from rfl,
    mean_contraction hN hx]
  ring

theorem Particle.normal_integrable (hp : Particle P) :
    Integrable P.body.ν P.body.σ := by
  obtain ⟨N, hN⟩ := hp.lift 0
  let _ := hp.finite
  have hs : HasCompactSupport N := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion (fun i => (hN.test i).compact))
    intro x hx
    by_contra he
    apply hx
    funext i
    exact image_eq_zero_of_notMem_tsupport (f := fun y => N y i) fun h => he (mem_iUnion.mpr ⟨i, h⟩)
  exact (hN.smooth.continuous.integrable_of_hasCompactSupport hs).congr
    (P.supported.mono fun _ hx => normal_lift_eq hN hx)

theorem Particle.trace_integrable (hp : Particle P) (ha : Anchored P d) :
    Integrable d.n P.body.σ :=
  hp.normal_integrable.congr (P.supported.mono fun _ hx => (ha hx).symm)

theorem areaFormula (hp : Particle P) (hb : BoundaryDegree deg P.body) :
    4 * π * (deg.val P.body.region P.body.ν : ℝ) = ∫ x, P.gauss x ∂P.body.σ := by
  obtain ⟨N, hN⟩ := hp.lift 0
  have he := normal_lift_eq hN
  have hu (x : Space) (hx : x ∈ frontier P.body.region) : N x ⬝ᵥ N x = 1 := by
    rw [he hx, P.axis x hx]
    exact col_norm _ 2
  rw [← deg.congr he, ← hb N hN.smooth hu]
  apply integral_congr_ae
  filter_upwards [P.supported] with x hx
  rw [he hx, gauss_contraction hN hx]

theorem gaussBonnet (hp : Particle P) (hb : BoundaryDegree deg P.body)
    (hg : TotalCurvature P g) : GaussBonnet deg P g :=
  ⟨areaFormula hp hb, hg⟩

theorem normalized (hd : DegreeFormula deg) :
    ¬ (∀ U f, deg.val U f = 0) := by
  intro hz
  have h := radial_degree hd 0 (show (0 : ℝ) < 1 by norm_num)
  rw [hz] at h
  exact zero_ne_one h

end Nematic.SurfaceTrace
