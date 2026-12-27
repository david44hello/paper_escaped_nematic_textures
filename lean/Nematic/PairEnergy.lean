-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Infimum
public import Nematic.IdealTube
public import Nematic.FluxAtoms
public import Nematic.FluxCalculus
public import Nematic.FluxCell
public import Nematic.FluxAssemble

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

/-- The finite-site distributional Jacobian formula. The proof tests
away from the sites, excises a cylinder in a proper coordinate chart at
each site and removes tests vanishing at all the sites by localization. -/
theorem LocalFlux.degreeCurrent : Pair.DegreeCurrent :=
  LocalFlux.source LocalFlux.boundaryFormula LocalFlux.calculus LocalFlux.isolated

namespace Pair

/-- Theorem 1(b), with either ordering of the two moduli, arbitrary charge
locations and prescribed unit far field. The recovery part uses no degree or
analytic inputs. -/
theorem recovery {p n : Space} {v : Coord} (hv : Tubes.UnitVec v)
    (hL : 0 < ‖p-n‖) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    Approximation p n v s t k q := by
  obtain ⟨_, _, hi⟩ := IdealTube.exists_ideal hs ht hk
  exact approximate hL hi hv q

/-- Full dipole infimum. The lower bound uses the distributional
degree formula proved above and the upper bound uses shrinking
directors with the required degree at each endpoint. -/
theorem opposite_charges
    (p n : Space) (v : Coord) (hv : Tubes.UnitVec v) (hL : 0 < ‖p-n‖)
    (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ d, Competitor p n v d → ∀ r, Global.energy d s t k q = Global.energy d s t k r) ∧
    Approximation p n v s t k q ∧
    IsGLB (spectrum p n v s t k q) (4*π*keff (min s t) k*‖p-n‖) ∧
    infimum p n v s t k q = 4*π*keff (min s t) k*‖p-n‖ := by
  have he := recovery hv hL s t k q hs ht hk
  have hn := sub_ne_zero.mp (norm_pos_iff.mp hL)
  exact ⟨fun _ hd => (lower LocalFlux.degreeCurrent hn hd s t k q hs ht hk).1,
    he, infimum_of_tubes LocalFlux.degreeCurrent hs ht hk hL he⟩

theorem dependence
    (p n : Space) (v : Coord) (hv : Tubes.UnitVec v) (hL : 0 < ‖p-n‖)
    (s t q : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (∀ s' t' k q' : ℝ, 0 < s' → 0 < t' → 0 < k → min s t = min s' t' →
      infimum p n v s t k q = infimum p n v s' t' k q') ∧
    (∀ K : ℝ, 0 < K → infimum p n v K K K q = 4*π*K*‖p-n‖) ∧
    Tendsto (fun k => infimum p n v s t k q) (𝓝[>] 0)
      (𝓝 (2*π*min s t*‖p-n‖)) ∧ 0 < 2*π*min s t*‖p-n‖ := by
  have hlim := pair_energy_limit _ _ (lt_min hs ht) hL
  refine ⟨?_,?_,?_,hlim.2⟩
  · intro a b k r ha hb' hk he
    rw [(opposite_charges p n v hv hL s t k q hs ht hk).2.2.2,
      (opposite_charges p n v hv hL a b k r ha hb' hk).2.2.2, he]
  · intro k hk
    rw [(opposite_charges p n v hv hL k k k q hk hk hk).2.2.2, min_self,
      keff_equal _ hk]
  · apply hlim.1.congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact (opposite_charges p n v hv hL s t k q hs ht hk).2.2.2.symm

end Pair

end Nematic
