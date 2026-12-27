-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Geometry
public import Nematic.FK.HubbardCoexistence.Phys.FaberKrahn

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

/-- Robin variational spectrum. The infimum is taken over nonzero Sobolev functions. -/
def firstRobin (D : Body) (β : ℝ) :=
  sInf {r : ℝ | ∃ f : Scalar, f.H1 D ∧ 0 < f.mass D ∧
    r = (f.cost D + β * f.wall D) / f.mass D}

namespace Published

/-- Green's identity for a pair of scalar Sobolev functions with constant traces.
This is the mixed-derivative identity, stated without reference to any energy. -/
def ConstantTraceMinors (D : Body) : Prop :=
  ∀ (f g : Scalar), f.H1 D → g.H1 D →
    (∃ c, ∀ᵐ x ∂D.σ, f.tr x = c) → (∃ c, ∀ᵐ x ∂D.σ, g.tr x = c) →
    ∀ i l, (∫ x, f.g x i * g.g x l ∂D.μ) = ∫ x, f.g x l * g.g x i ∂D.μ

/-- Zero weak gradient on a connected domain, with the trace of a constant. -/
def Rigidity (D : Body) : Prop :=
  ∀ f : Scalar, f.H1 D → f.cost D = 0 →
    ∃ c : ℝ, (∀ᵐ x ∂D.μ, f.val x = c) ∧ ∀ᵐ x ∂D.σ, f.tr x = c

/-- Bossel–Daners for the domain and its equal volume ball with the same
positive Robin parameter. D and B include their surface measures and normals. -/
def BosselDaners (D B : Body) : Prop :=
  ∀ r : ℝ, 0 < r → B.region = Metric.ball (0 : Space) r →
    volume B.region = volume D.region →
    ∀ β : ℝ, 0 < β → firstRobin B β ≤ firstRobin D β

/-- First eigenfunction with trace, normalized only by a nonzero mass. -/
def Eigenmode (D : Body) (β lam : ℝ) (strong : Prop) : Prop :=
  ∃ f : Scalar, f.H1 D ∧ 0 < f.mass D ∧ (strong → ∀ᵐ x ∂D.σ, f.tr x = 0) ∧
    f.cost D + β * f.wall D = lam * f.mass D

end Published

end Nematic
