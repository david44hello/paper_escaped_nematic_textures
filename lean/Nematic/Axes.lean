-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Connections
public import Nematic.Calibration

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped InnerProductSpace Matrix
open Flux

def Frame.proj (e : Frame) (a : Space) : Coord := e.Oᵀ *ᵥ (WithLp.ofLp a)
def Frame.u (e : Frame) (a : Space) : ℝ := e.proj a 2
def Frame.v (e : Frame) (a : Space) : ℝ := -(e.proj a 0)

def Director.adapted (d : Director) (μ : Measure Space) (e : Space) :=
  ∀ᵐ x ∂μ, (d.frame x).proj e 1 = 0

def Director.u (d : Director) (e : Space) (x : Space) : ℝ := (d.frame x).u e
def Director.v (d : Director) (e : Space) (x : Space) : ℝ := (d.frame x).v e

theorem Frame.proj_norm (f : Frame) (e : Space) (he : ‖e‖ = 1) (ha : f.proj e 1 = 0) :
    f.u e ^ 2 + f.v e ^ 2 = 1 := by
  have hn : ‖(WithLp.toLp 2 (f.proj e) : Space)‖^2 = ‖e‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [proj, WithLp.ofLp_toLp, star_trivial]
    rw [← Matrix.dotProduct_transpose_mulVec f.Oᵀ, Matrix.mulVec_mulVec,
      Matrix.transpose_transpose, mul_eq_one_comm.mp f.ortho, Matrix.one_mulVec]
  rw [he, PiLp.norm_sq_eq_of_L2] at hn
  simp [Fin.sum_univ_succ, Real.norm_eq_abs, ha] at hn
  simpa [Frame.u, Frame.v, add_comm] using hn

theorem axial_current (d : Director) (e x : Space) (ha : (d.frame x).proj e 1 = 0) :
    (d.jet x).axialFlux (d.u e x) (d.v e x) = ⟪e, current d x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [current, WithLp.ofLp_toLp, star_trivial]
  rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec (d.frame x).O, dotProduct_comm]
  change _ = (d.frame x).proj e ⬝ᵥ minors (d.jet x)
  simp [dotProduct, Fin.sum_univ_succ, ha, minors, Jet.axialFlux, Director.u,
    Director.v, Frame.u, Frame.v]
  <;> ring

theorem affine_charge {D : Body} {d : Director} {c : Charges}
    (hc : Published.ChargeTest D d c) (e : Space) (he : ‖e‖ = 1) :
    Integrable (fun x => ⟪e, current d x⟫_ℝ) D.μ ∧
    (∫ x, ⟪e, current d x⟫_ℝ ∂D.μ) = -(4*π)*⟪e,c.moment⟫_ℝ := by
  let f := fun x : Space => ⟪e,x⟫_ℝ
  have hl : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    simpa [f, inner_sub_right, he] using abs_real_inner_le_norm e (x-y)
  obtain ⟨g, _, hg, hint, hp⟩ := hc f hl
  have heq : (fun x => ⟪g x, current d x⟫_ℝ) =ᵐ[D.μ] fun x => ⟪e, current d x⟫_ℝ := by
    filter_upwards [hg] with x hx
    have hv : HasFDerivAt f (innerSL ℝ e) x := (innerSL ℝ e).hasFDerivAt
    exact DFunLike.congr_fun (hx.unique hv) (current d x)
  have hval : c.eval f = ⟪e,c.moment⟫_ℝ := by
    simp [Charges.eval, Charges.moment, f, inner_sum, real_inner_smul_right]
  rw [hval, integral_congr_ae heq] at hp
  exact ⟨hint.congr heq, hp⟩

theorem opposing_axis (p : Space) :
    ∃ e : Space, ‖e‖ = 1 ∧ ⟪e,p⟫_ℝ = -‖p‖ := by
  by_cases hp : p = 0
  · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [hp]⟩
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  refine ⟨(-‖p‖⁻¹) • p, ?_, ?_⟩
  · simp [norm_smul, hn]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp

end Nematic
