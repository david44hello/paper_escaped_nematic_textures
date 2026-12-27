-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Definitions

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

theorem positive_core_floor {X : Type} [MetricSpace X] [ProperSpace X]
    (f G : X → ℝ) (hf : Continuous f) (hG : Continuous G)
    (hc : Tendsto f (Bornology.cobounded X) atTop)
    (hn : ∀ x, 0 ≤ f x) (S η : ℝ) (hs : 0 < S) (he : η < 1)
    (hzero : ∀ x, f x = 0 → G x = S) (h0 : ∃ x, G x ≤ η * S) :
    0 < sInf (f '' {x | G x ≤ η*S}) := by
  obtain ⟨x0, hx0⟩ := h0
  let K : Set X := {x | G x ≤ η * S} ∩ {x | f x ≤ f x0}
  have hK_closed : IsClosed K :=
    (isClosed_le hG continuous_const).inter (isClosed_le hf continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    change ∀ᶠ x in Bornology.cobounded X, x ∉ K
    exact (hc.eventually (eventually_ge_atTop (f x0 + 1))).mono fun x hx hxK => by
      have h2 : f x ≤ f x0 := hxK.2
      linarith
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall x0).mp hK_bdd
  have hK_compact : IsCompact K :=
    (ProperSpace.isCompact_closedBall x0 r).of_isClosed_subset hK_closed hr
  have hfx0 : f x0 ≤ f x0 := le_refl (f x0)
  have hK_ne : K.Nonempty := ⟨x0, hx0, hfx0⟩
  obtain ⟨xm, hxm, hmin⟩ := hK_compact.exists_isMinOn hK_ne hf.continuousOn
  have hpos : 0 < f xm := by
    refine lt_of_le_of_ne (hn xm) fun h => ?_
    have hG_eq : G xm = S := hzero xm h.symm
    have hG_le : G xm ≤ η * S := hxm.1
    have hmul : η * S < 1 * S := mul_lt_mul_of_pos_right he hs
    linarith
  have hlb : ∀ y ∈ f '' {x | G x ≤ η * S}, f xm ≤ y := by
    rintro y ⟨x, hxA, rfl⟩
    by_cases hfx : f x ≤ f x0
    · exact hmin ⟨hxA, hfx⟩
    · have hxm_le : f xm ≤ f x0 := hxm.2
      linarith
  have hne : (f '' {x | G x ≤ η * S}).Nonempty := ⟨f x0, x0, hx0, rfl⟩
  exact lt_of_lt_of_le hpos (le_csInf hne hlb)

end Nematic
