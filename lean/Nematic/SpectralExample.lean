-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SpectralCurve

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic
namespace Spectral
namespace Example
open Core.Example

/-! A nonconstant exact path for the exterior atom of Core.Example.
The lower eigenvalues coincide. In either active plane the relevant
matrix is [[2,3t],[3t,-1]]. -/

def slope (t : ℝ) := 2*t / (1 + Real.sqrt (1 + 4*t^2))
def first (t : ℝ) := 1 / Real.sqrt (1 + slope t ^ 2)
def second (t : ℝ) := first t * slope t
def leading (t : ℝ) := 2 + 3*t*slope t

theorem slope_identity (t : ℝ) : slope t + t * slope t ^ 2 = t := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + 4*t^2 by positivity)
  unfold slope
  field_simp
  rw [mul_comm (4 : ℝ)] at hs
  linarith only [congrArg (t * ·) hs]

theorem unit (t : ℝ) : first t * first t + second t * second t = 1 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + slope t ^ 2 by positivity)
  unfold second first
  field_simp
  linarith only [hs]

theorem plane (t : ℝ) :
    2 * first t + 3*t * second t = leading t * first t ∧
    3*t * first t - second t = leading t * second t := by
  unfold second leading
  exact ⟨by ring, by linarith only [congrArg (first t * ·) (slope_identity t)]⟩

def vector (k : Fin 3) (t : ℝ) : Coord :=
  if k = 0 then ![1,0,0] else
  if k = 1 then ![first t, second t, 0] else ![first t, 0, second t]

def value (k : Fin 3) (t : ℝ) := if k = 0 then 2 else leading t

theorem curve (k : Fin 3) :
    Curve (field true).eig ((field true).q k) (vector k) (value k) := by
  have hs : DifferentiableAt ℝ slope 0 := by
    unfold slope
    fun_prop (disch := positivity)
  have hf : DifferentiableAt ℝ first 0 := by
    unfold first
    fun_prop (disch := positivity)
  have hb : DifferentiableAt ℝ second 0 := hf.mul hs
  have hl : DifferentiableAt ℝ leading 0 := by unfold leading; fun_prop
  constructor
  · intro a
    fin_cases k <;> fin_cases a <;> norm_num [vector, first, second, slope]
  · fin_cases k <;> norm_num [value, leading, field]
  · intro a
    fin_cases k <;> fin_cases a <;> simp [vector] <;> first | exact hf | exact hb
  · unfold value
    fin_cases k <;> simp <;> exact hl
  · apply Eventually.of_forall
    intro t
    fin_cases k <;> norm_num [vector, Fin.sum_univ_three] <;> exact unit t
  · apply Eventually.of_forall
    intro t a
    fin_cases k <;> fin_cases a <;>
      norm_num [path, field, pair, tangent, vector, value, Fin.sum_univ_three,
        Matrix.diagonal_apply] <;>
      linarith only [(plane t).1, (plane t).2]

/-- Identify the given derivative slots using the computed derivatives,
without any perturbation theorem or assumed differential identities. -/
theorem realized : Realized (field true) := by
  intro k
  have he := curve k
  have hv : (field true).v k = velocity (vector k) := by
    funext a
    fin_cases a
    · exact he.normal.symm
    · have h := he.eigen 1 (by decide)
      norm_num [field, pair, tangent] at h ⊢
      split_ifs at h ⊢ <;> linarith only [h]
    · have h := he.eigen 2 (by decide)
      norm_num [field, pair, tangent] at h ⊢
      split_ifs at h ⊢ <;> linarith only [h]
  refine ⟨_, _, he, hv, ?_⟩
  ext i j
  rw [he.projection, ← hv]
  rfl

theorem sharp : (field true).gradP = 4 ∧
    (field true).gap^2 * (field true).gradP = (field true).gradQ := by
  have he := (pointwise realized).1
  rw [he, Core.Example.gradient]
  norm_num [CoreJet.gradE, CoreJet.gap, Fin.sum_univ_three, field, tangent]

end Example
end Spectral
end Nematic
