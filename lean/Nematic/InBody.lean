-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Pullback

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

/-- Theorem 1(a,c) in a containing domain with constant trace and no extra
boundary charge. The primitive calculations use only scalar Sobolev calculus. -/
theorem in_body {D : Body} {d : Director} {c : Charges} {nFar : Coord}
    (hd : d.H1 D) (hj : FiniteJet D.μ d.jet) (hwall : ∀ᵐ x ∂D.σ, d.tr x = nFar)
    (hg : Published.ConstantTraceMinors D) (hr : Pullback.ChainRule D)
    (hc : Published.ChargeTest D d c)
    (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, d.elastic D s t k q = d.elastic D s t k r) ∧
    4*π*keff (min s t) k*‖c.moment‖ ≤ d.elastic D s t k q ∧
    4*π*min (min s t) (√(min s t*k))*c.length ≤ d.elastic D s t k q :=
  point_defects hd hj hwall hg hc (Pullback.nullPullbacks hd hj hwall hg hr) s t k q hs ht hk

end Nematic
