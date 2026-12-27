-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.GlobalTesting
public import Nematic.GlobalSmooth
public import Nematic.CompactSystem
public import Nematic.CompositionProof

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic.Global

open Flux

/-! # Point defects in the whole space

The pair bound is `pair_lower_dist`. CompositionProof and CompactSystem
give the scalar calculus directly for the shifted field. The distributional charge equation
is upgraded to Lipschitz tests in GlobalTesting, using GlobalMollify.
CompactSystem applies the calibration on the compact set using
the measurable frame from GlobalFrame.
GlobalSmooth proves removability from classical regularity off the pair. -/

variable {d : Director} {v : Coord} {p n : Space} {K : Set Space}

theorem pair_lower_dist (hsmooth : ContDiffOn ℝ ∞ d.n ({p,n} : Set Space)ᶜ)
    (hG : Genuine d) (hgrad : Integrable (fun x => (d.jet x).grad))
    (hK : IsCompact K) (hv : ∀ x ∉ K, d.n x = v) (hc : Distributional d (pair p n))
    (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, energy d s t k q = energy d s t k r) ∧
      4*π*keff (min s t) k*‖p-n‖ ≤ energy d s t k q := by
  have hd := sobolev_of_smooth (A := {p,n}) (by simp) hsmooth hG hgrad hK hv
  obtain ⟨hshift, hbound, _⟩ :=
    CompactSystem.point_defects_dist compactComposition hd hK (Eventually.of_forall hv) hc s t k q hs ht hk
  rw [(pair_moment p n).2] at hbound
  exact ⟨hshift, hbound⟩

end Nematic.Global
