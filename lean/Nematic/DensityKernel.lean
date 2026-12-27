-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TraceChain

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder.Density
open RelativeDegree SurfaceTrace
open scoped Convolution
def rate (m : ℕ) : ℝ := 1 / ((m : ℝ) + 2)
def scale (m : ℕ) : ℝ := 1 - rate m
def focus (c : Space) (m : ℕ) (x : Space) : Space := c + scale m • (x - c)
def kernel (m : ℕ) (δ : ℝ) (hd : 0 < δ) : ContDiffBump (0 : Space) :=
  let r := δ * rate m
  have hp : 0 < r := by unfold r rate; positivity
  ⟨r / 2, r, half_pos hp, half_lt_self hp⟩
def regularize (c : Space) (δ : ℝ) (hd : 0 < δ) (m : ℕ) (f : Space → ℝ) (x : Space) : ℝ :=
  ((kernel m δ hd).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) (focus c m x)
end Cylinder.Density

end Nematic
