-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.CylinderMixed

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder
open RelativeDegree SurfaceTrace

/-- A sequence localized near one rim of a cylinder, matching an
arbitrary smooth test on that rim and vanishing weakly in the bulk. -/
def RimTest (R L : ℝ) : Prop :=
  ∀ z : ℝ, z = 0 ∨ z = L → ∀ φ : Space → ℝ, Test φ →
    ∃ f : ℕ → Space → ℝ, (∀ n, Test (f n)) ∧
      (∀ n t, t = 0 ∨ t = L → ∀ p, f n (wallPoint R t p) =
        if t = z then φ (wallPoint R t p) else 0) ∧
      (∀ i : Fin 3, ∀ g : Space → ℝ, MemLp g 2 (cyl R L) →
        Tendsto (fun n => ∫ x, diff i (f n) x * g x ∂cyl R L) atTop (𝓝 0)) ∧
      (∀ t, t = 0 ∨ t = L → ∀ g : Plane → ℝ, MemLp g 2 (area R) →
        Tendsto (fun n => ∫ y, f n (embed (t,y)) * g y ∂area R) atTop (𝓝 0))

/-- Scalar compatibility between the lateral and end traces at the rim.
Only the two end traces are required to have disk H¹ regularity. -/
def CommonRim (R L : ℝ) : Prop :=
  ∀ (b : Scalar) (t t₀ tL : RelativeDegree.Circle → ℝ) (g h : Plane → Coord),
    b.H1 (body R L) → MemLp t 2 arc → scalarWall R L b t →
    H1 R (fun y => b.tr (embed (0,y))) (fun y => g y 0) (fun y => g y 1) t₀ →
    H1 R (fun y => b.tr (embed (L,y))) (fun y => h y 0) (fun y => h y 1) tL →
    t₀ =ᵐ[arc] t ∧ tL =ᵐ[arc] t

end Cylinder

end Nematic
