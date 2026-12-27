-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.CompactSystemFrame
public import Nematic.CompactSystemPullback
public import Nematic.GlobalTesting
public import Nematic.GlobalSmooth

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic.CompactSystem

open Flux
open Global (CompactComposition Distributional Genuine LocalSobolev Sobolev current_zero
  energy energy_restrict reframe reframe_current reframe_energy reframe_n sobolev_of_smooth)

/-! # Whole-space bounds for compact perturbations

The only composition input is for shifted functions on the whole
space. The calibration uses a volume restriction to the compact set.
The auxiliary body's surface measure and normal play no role. -/

variable {d : Director}

/-- Separate the calibration from the proof of the determinant identity. -/
private theorem calibrate {D : Body} {c : Charges} (hj : FiniteJet D.μ d.jet)
    (hz : (∫ x, (d.jet x).det ∂D.μ) = 0) (hc : Published.ChargeTest D d c)
    (hp : NullPullbacks D d) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, d.elastic D s t k q = d.elastic D s t k r) ∧
    4*π*keff (min s t) k*‖c.moment‖ ≤ d.elastic D s t k q ∧
    4*π*min (min s t) (√(min s t*k))*c.length ≤ d.elastic D s t k q := by
  let m := min s t
  have shiftq (r : ℝ) : d.elastic D s t k q = d.elastic D s t k r := by
    unfold Director.elastic
    rw [energy_shift hj s t k q r, hz, mul_zero, add_zero]
  refine ⟨shiftq, ?_, (connections hj hc hz s t k q hs ht hk).2⟩
  obtain ⟨e, he, he'⟩ := opposing_axis c.moment
  obtain ⟨hi, ho⟩ := hp.transverse e he _ (coeff_cont (lt_min hs ht) hk m)
  obtain ⟨hi', ho'⟩ := point_projection hc hp e he m k
  rw [he'] at ho'
  rw [shiftq m]
  have hc' := integrate_calibration D d e he s t k m 1 hs ht hk (Or.inl rfl) hj
    (by simpa only [one_mul] using hi)
    (by simpa only [m, one_mul, sub_self, zero_mul, add_zero] using hi')
  dsimp only [m] at hc' ho ho'
  simp only [one_mul, sub_self, zero_mul, add_zero, ho, ho', zero_add] at hc'
  linarith only [hc']

/-- Both whole-space bounds from the distributional charge equation. -/
theorem point_defects_dist {c : Charges} {K : Set Space} {v : Coord}
    (hcomp : CompactComposition) (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hc : Distributional d c) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, energy d s t k q = energy d s t k r) ∧
    4*π*keff (min s t) k*‖c.moment‖ ≤ energy d s t k q ∧
    4*π*min (min s t) (√(min s t*k))*c.length ≤ energy d s t k q := by
  let D : Body := ⟨K, 0, 0⟩
  have hi : K ⊆ D.region := Subset.rfl
  have hz := hd.gradient_zero hK hv
  have htest := hc.test (current_integrable hd) hK
    (hz.mono fun _ hx h => current_zero (hx h))
  have hc' : Published.ChargeTest D (reframe d) c := by
    simpa only [Published.ChargeTest, reframe_current] using htest.restrict hz hi
  have hj : FiniteJet D.μ (reframe d).jet :=
    reframe_finite (measurable_n hd).restrict (fun i j => (hd.grad i j).restrict _)
  have hdet : (∫ x, ((reframe d).jet x).det ∂D.μ) = 0 := by
    simp_rw [← Pullback.dot_det, reframe_n, reframe_current, Pullback.dot_det]
    exact total_det hd hK hv hi hK.measurableSet hK.isBounded
  have hpairs : ExactPairs D (reframe d) := by
    intro A B hA hB i
    simpa only [reframe_n, reframe_current] using
      exact_pairs hcomp hd hK hv hi hK.measurableSet hK.isBounded hA hB i
  have he (a : ℝ) : (reframe d).elastic D s t k a = energy d s t k a := by
    simp only [Director.elastic, reframe_energy]
    exact energy_restrict hz hi _ _ _ _
  simpa only [he] using
    calibrate hj hdet hc' (nullPullbacks hpairs hj) s t k q hs ht hk

variable {v : Coord} {p n : Space} {K : Set Space} {c : Charges}

/-- The lower bound for a pair of opposite unit charges in Theorem 1(b). -/
theorem pair_lower_dist (hcomp : CompactComposition)
    (hsmooth : ContDiffOn ℝ ∞ d.n ({p,n} : Set Space)ᶜ)
    (hG : Genuine d) (hgrad : Integrable (fun x => (d.jet x).grad))
    (hK : IsCompact K) (hv : ∀ x ∉ K, d.n x = v) (hc : Distributional d (pair p n))
    (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, energy d s t k q = energy d s t k r) ∧
      4*π*keff (min s t) k*‖p-n‖ ≤ energy d s t k q := by
  have hd := sobolev_of_smooth (A := {p,n}) (by simp) hsmooth hG hgrad hK hv
  obtain ⟨hshift, hbound, _⟩ :=
    point_defects_dist hcomp hd hK (Eventually.of_forall hv) hc s t k q hs ht hk
  rw [(pair_moment p n).2] at hbound
  exact ⟨hshift, hbound⟩

/-- Theorem 1(c), including the minimizing jets and maximization over all
admissible shifts. The last inequality uses the unshifted whole-space energy. -/
theorem finite_system (hcomp : CompactComposition) (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hc : Distributional d c) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    let m := min s t
    (∀ a ∈ Icc 0 (2*m), IsLeast
      {r : ℝ | ∃ j : Jet, 0 < j.mass ∧ r = j.energy s t k a / j.mass} (ratio m k a)) ∧
    IsGreatest (ratio m k '' Icc 0 (2*m)) (min m (√(m*k))) ∧
    4*π*min m (√(m*k))*c.length ≤ energy d s t k q :=
  ⟨fun a ha => (ratio_exact s t k a hs ht hk ha).2, ratio_max _ _ (lt_min hs ht) hk,
    (point_defects_dist hcomp hd hK hv hc s t k q hs ht hk).2.2⟩

/-- Theorem 1(a,c) for a locally Sobolev director that is constant outside a
compact set. All integrals in the conclusion are Lebesgue integrals over
the whole space. Charge neutrality is a consequence of the assumptions. -/
theorem point_defects_local (hcomp : CompactComposition) (hd : LocalSobolev d)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hc : Distributional d c) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, energy d s t k q = energy d s t k r) ∧
    4*π*keff (min s t) k*‖c.moment‖ ≤ energy d s t k q ∧
    4*π*min (min s t) (√(min s t*k))*c.length ≤ energy d s t k q :=
  point_defects_dist hcomp (hd.global hK hv) hK hv hc s t k q hs ht hk

end Nematic.CompactSystem
