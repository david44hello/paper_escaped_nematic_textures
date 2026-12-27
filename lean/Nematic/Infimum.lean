-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.DipoleClass
public import Nematic.RigidMove

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Pair

theorem indices {p n : Space} {d : Director} (h : RigidMove.ChargeCertificate p n d) :
    Index d.n p 1 ∧ Index d.n n (-1) := by
  obtain ⟨Q,_,_,hp,hc,_⟩ := h.in_coordinates
  have h0 : chart Q n (Tubes.tip 0) = n := by
    change RigidMove.place Q n (Tubes.tip 0) = n
    rw [RigidMove.place_tip, zero_smul, zero_add]
  have h1 : chart Q n (Tubes.tip ‖p-n‖) = p := hp
  have hflux : ∀ᶠ a : ℝ in 𝓝[>] 0,
      Tubes.closedFlux (inChart Q n d.n) 0 a = -1 ∧
      Tubes.closedFlux (inChart Q n d.n) ‖p-n‖ a = 1 := hc.closed
  exact ⟨⟨Q,n,‖p-n‖,h1,hflux.mono fun _ h => by simpa using h.2⟩,
    ⟨Q,n,0,h0,hflux.mono fun _ h => by simpa using h.1⟩⟩

/-- Realization of the upper bound in a tube of arbitrarily small radius and
with the prescribed far field. A charged closed surface surrounds each endpoint. -/
theorem approximate {p n : Space} (hL : 0 < ‖p-n‖)
    {P : Tubes.Profile} {s t k q₀ β : ℝ} (hi : Tubes.Ideal P s t k q₀ β)
    {v : Coord} (hv : Tubes.UnitVec v) (q : ℝ) : Approximation p n v s t k q := by
  intro R ε hR he
  obtain ⟨d, hsm, hsing, hout, hfar, hc, hg, hf, hfin, herr⟩ :=
    RigidMove.recovery_full p n hL hi hv q hR he
  obtain ⟨hp, hn⟩ := indices hc
  rw [Tubes.elastic_eq] at herr
  refine ⟨d, ⟨?_, hg, hf, hfar, hp, hn⟩, hsing, hout, hfin, herr⟩
  intro x hx
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
  exact (hsm x hx.2 hx.1).contDiffWithinAt

theorem infimum_of_tubes {p n : Space} {v : Coord} {s t k q : ℝ}
    (hc : DegreeCurrent) (hs : 0 < s) (ht : 0 < t)
    (hk : 0 < k) (hL : 0 < ‖p-n‖) (h : Approximation p n v s t k q) :
    IsGLB (spectrum p n v s t k q) (4*π*keff (min s t) k*‖p-n‖) ∧
    infimum p n v s t k q = 4*π*keff (min s t) k*‖p-n‖ := by
  apply infimum_of_approx hc s t k q hs ht hk (sub_ne_zero.mp (norm_pos_iff.mp hL))
  intro ε hε
  obtain ⟨d,hd,_,_,_,he⟩ := h 1 ε one_pos hε
  exact ⟨d,hd,he⟩

end Pair

end Nematic
