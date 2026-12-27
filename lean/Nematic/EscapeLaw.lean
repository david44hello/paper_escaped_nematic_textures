-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.FullCylinder
public import Nematic.Gluing
public import Nematic.DensityAssembly
public import Nematic.PeriodicStack
public import Nematic.PeriodicSmooth
public import Nematic.SliceDensity
public import Nematic.TraceChain
public import Nematic.RimTrace
public import Nematic.RimCutoff
public import Nematic.RimBridge

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder
open RelativeDegree

/-- Double the height before scalar approximation. Blending each smooth
approximation with its translate gives equal end restrictions exactly. -/
theorem SmoothDensity.periodic {R L : ℝ} (hd : SmoothDensity) (hr : 0 < R) (hl : 0 < L) :
    PeriodicIBP R L := by
  apply periodicIBP_of_equal_ends hr hl
  intro b hb hp
  obtain ⟨a, ha, h₀, h₁⟩ := stack_periodic hr hl hb hp
  exact smooth_double hd hr hl hb ha h₀ h₁

theorem Background.calculus {R L : ℝ} (h : Background) (hr : 0 < R) (hl : 0 < L) :
    Calculus R L :=
  ⟨smoothDensity.slicing, gluedDegree h.sphereDensity h.degree, smoothDensity.chain hr hl,
    smoothDensity.periodic hr hl,
    capIBP_of_density hr hl (smoothDensity.caps hr hl), diskIBP_of_chain hr⟩

/-- Theorem 2(a) for strong anchoring. The bound holds for both orderings
and the optimal profile belongs to the very same comparison class. -/
theorem escape_law (R L s t k q : ℝ) (twist : Bool) (h : Background)
    (hr : 0 < R) (hl : 0 < L) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    let c : ℝ := if twist then 0 else 1
    let b : ℝ := if twist then 1 else 0
    let m := min s t
    let A := {d | WallClass R L m k q c b d}
    let E := lineEnergy R L s t k q
    let B := 2*π*keff m k + π*(m-q)
    (∀ d ∈ A, B ≤ E d) ∧
    ((if twist then t else s) = m → IsLeast (E '' A) B ∧
      ∃ u, Escape.Physical s t k q R L twist u ∧ Escape.field twist u R ∈ A ∧
        E (Escape.field twist u R) = B ∧ IsMinOn E A (Escape.field twist u R)) := by
  dsimp only
  rw [wallClass_eq (commonRim hr hl (rimTest hr hl))]
  exact escaped_capillary R L s t k q twist (h.calculus hr hl) hr hl hs ht hk

end Cylinder

end Nematic
