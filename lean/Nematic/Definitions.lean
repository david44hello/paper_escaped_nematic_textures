-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real
namespace Nematic

noncomputable def pStar (Kmin K₃ u : ℝ) : ℝ :=
  Kmin * (1 + Kmin * u / weightW Kmin K₃ u)

noncomputable def rStar (Kmin K₃ u : ℝ) : ℝ :=
  2 * Kmin * K₃ / weightW Kmin K₃ u

def cap (m b u : ℝ) := ∫ t in u..1, weightW m b t

def gap (m b q u : ℝ) := (2 * cap m b u + (m-q)*(1-u^2))/(1-u^2)

def ratio (m b q : ℝ) : ℝ :=
  if b < m ∧ |m-q| < m-b then Real.sqrt (m*b*(1-(m-q)^2/(m*(m-b))))
  else min (2*m-q) q

def Jet.dx (j : Jet) := j.d*j.x - j.b*j.y
def Jet.dy (j : Jet) := j.a*j.y - j.c*j.x
def Jet.mass (j : Jet) := Real.sqrt (j.dx^2 + j.dy^2 + j.det^2)

end Nematic
