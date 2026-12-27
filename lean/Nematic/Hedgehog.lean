-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.HedgehogMap
public import Nematic.HedgehogShift

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Hedgehog
open Sharpness Colloid

/-- At the shift 2s the radial jet saturates the pointwise bound. -/
theorem end_shift (j : Jet) (s t k : ℝ) (hs : 0 < s) (hk : 0 < k) (hst : s ≤ t) :
    0 ≤ j.energy s t k (2*s) := by
  have h : j.energy s t k (2*s) =
      s/2*((j.a-j.d)^2 + (j.b+j.c)^2) + (t-s)/2*(j.c-j.b)^2 + k/2*(j.x^2+j.y^2) := by
    unfold Jet.energy Jet.det
    ring
  rw [h]
  have := sub_nonneg.mpr hst
  positivity

/-- Section 8, the radial boundary condition on a ball. The comparison
runs over the entire H¹ class. The elastic coefficient q is arbitrary. -/
theorem radial_minimum {D : Body} {R : ℝ} (hD : Genuine D)
    (hr : 0 < R) (hB : D.region = Metric.ball (0 : Space) R)
    (s t k q : ℝ) (hs : 0 < s) (hk : 0 < k) (hst : s ≤ t) :
    let A := {d : Director | d.H1 D ∧ ∀ᵐ x ∂D.σ, d.tr x = hedgehog x}
    let E := fun d : Director => d.elastic D s t k q
    let B := (2*s-q) * (3 * D.μ.real univ / R^2)
    IsLeast (E '' A) B ∧ ∃ d ∈ A, (∀ x : Space, x ≠ 0 → d.n x = hedgehog x) ∧
      E d = B ∧ IsMinOn E A d := by
  intro A E B
  obtain ⟨d, hd, hj, ht, hn, hv⟩ := radial_exists hD hr hB
  have ha : d ∈ A := ⟨hd, ht⟩
  have hzero : (∫ x, (d.jet x).energy s t k (2*s) ∂D.μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (μ := volume) (volume.ae_ne (0 : Space))] with x hx
    rw [hv x hx]
    simp [Jet.energy, Jet.det]
    ring
  have he : E d = B := by
    change d.elastic D s t k q = B
    rw [Director.elastic, energy_shift hj s t k q (2*s), hzero, zero_add, total_det hD hr hB hd ht]
  have lb (e : Director) (hae : e ∈ A) : B ≤ E e := by
    have hm := Global.reframe_finite hae.1
    have hx := Global.reframe_H1 hae.1
    have hz := total_det hD hr hB hx hae.2
    have eq : E e = (Global.reframe e).elastic D s t k q :=
      integral_congr_ae (Eventually.of_forall fun x => (Global.reframe_energy e x s t k q).symm)
    rw [eq, Director.elastic, energy_shift hm s t k q (2*s), hz]
    exact le_add_of_nonneg_left (integral_nonneg fun _ => end_shift _ s t k hs hk hst)
  refine ⟨⟨⟨d, ha, he⟩, ?_⟩, d, ha, hn, he, ?_⟩
  · rintro _ ⟨e, hae, rfl⟩
    exact lb _ hae
  · exact fun e hae => he.le.trans (lb e hae)

end Hedgehog

end Nematic
