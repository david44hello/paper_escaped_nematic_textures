-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.ColloidCurrent
public import Nematic.GlobalFrame
public import Nematic.GlobalWeak

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix InnerProductSpace Topology
namespace Nematic.Divergence

open Colloid

open Global (axisVector)

variable {n : Space → Coord} {x e : Space}

private theorem dcomponent (hn : ContDiffAt ℝ 2 n x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => n y i) x :=
  (contDiffAt_pi.mp hn i).differentiableAt (by norm_num)

private theorem frame_of_unit {v : Coord} (hv : v ⬝ᵥ v = 1) :
    ∃ f : Frame, f.axis = v := by
  have hv' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hv
  refine ⟨⟨Global.rotation v, Global.rotation_ortho v hv', Global.rotation_det v hv'⟩, ?_⟩
  funext i
  fin_cases i <;> rfl

private theorem tangent (hn : ContDiffAt ℝ 2 n x)
    (hunit : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1) (j : Fin 3) :
    ∑ i, n x i * derivativeMatrix n x i j = 0 := by
  have heq : (fun y => ∑ i, n y i * n y i) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hunit
  have hz : fderiv ℝ (fun y => ∑ i, n y i * n y i) x (axisVector j) = 0 := by
    rw [heq.fderiv_eq]
    simp
  rw [fderiv_fun_sum (A := fun i y => n y i * n y i)
    (fun i _ => (dcomponent hn i).mul (dcomponent hn i)), _root_.sum_apply] at hz
  simp only [fun i => fderiv_fun_mul (dcomponent hn i) (dcomponent hn i),
    add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib] at hz
  change ∑ i, n x i * fderiv ℝ (fun y => n y i) x (axisVector j) = 0
  linarith only [hz]

/-- Realize the value and derivative of a sphere-valued map by a tangent
jet at x. No regularity or compatibility away from x is needed of the frame. -/
theorem tangent_jet (hn : ContDiffAt ℝ 2 n x)
    (hunit : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1) :
    ∃ d : Director, d.n x = n x ∧ d.G x = derivativeMatrix n x := by
  obtain ⟨f, hf⟩ := frame_of_unit hunit.self_of_nhds
  let G := derivativeMatrix n x
  let B := f.Oᵀ * G * f.O
  have hz (i : Fin 3) : (f.Oᵀ * G) 2 i = 0 := by
    change ∑ l, f.axis l * G l i = 0
    rw [hf]
    exact tangent hn hunit i
  have hb (i : Fin 3) : B 2 i = 0 := by
    unfold B
    rw [Matrix.mul_apply]
    simp [hz]
  let j : Jet := ⟨B 0 0, B 0 1, B 1 0, B 1 1, -B 0 2, -B 1 2⟩
  have hj : j.matrix = B := by
    ext i l
    fin_cases i <;> fin_cases l <;> simp [j, Jet.matrix, hb]
  refine ⟨⟨fun _ => f, fun _ => j, fun _ => 0⟩, hf, ?_⟩
  change f.O * j.matrix * f.Oᵀ = G
  have ho := mul_eq_one_comm.mp f.ortho
  rw [hj]
  unfold B
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ho, one_mul, Matrix.mul_assoc, ho, mul_one]

end Nematic.Divergence
