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

The main result is `point_defects_local`. CompositionProof and CompactSystem
give the scalar calculus directly for the shifted field. The distributional charge equation
is upgraded to Lipschitz tests in GlobalTesting, using GlobalMollify.
GlobalFrame constructs the measurable tangent basis used by GlobalBall
to apply the existing bounded-domain calibration. For the pair bound,
GlobalSmooth proves removability from classical regularity off the pair. -/

variable {d : Director} {v : Coord} {p n : Space} {K : Set Space}

/-- Lower half of Theorem 1(b), for arbitrary frames and stored trace.
The charge convention is +1 at p and −1 at n. The Dirichlet integral
suffices, since the proof recovers integrability of every elastic density. -/
theorem pair_lower (hb : BallFacts) (hsmooth : ContDiffOn ℝ ∞ d.n ({p,n} : Set Space)ᶜ)
    (hG : Genuine d) (hgrad : Integrable (fun x => (d.jet x).grad))
    (hK : IsCompact K) (hv : ∀ x ∉ K, d.n x = v) (hc : ChargeTest d (pair p n))
    (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, energy d s t k q = energy d s t k r) ∧
      4*π*keff (min s t) k*‖p-n‖ ≤ energy d s t k q := by
  have hd := sobolev_of_smooth (A := {p,n}) (by simp) hsmooth hG hgrad hK hv
  obtain ⟨hshift, hbound, _⟩ :=
    point_defects hb hd hK (Eventually.of_forall hv) hc s t k q hs ht hk
  rw [(pair_moment p n).2] at hbound
  exact ⟨hshift, hbound⟩

/-- Use the two charge locations directly in a smooth compact test. -/
theorem distributional_pair_iff :
    Distributional d (pair p n) ↔
      ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, fderiv ℝ φ x (current d x)) = -(4*π)*(φ p - φ n) := by
  have he (φ : Space → ℝ) : (pair p n).eval φ = φ p - φ n := by
    change (∑ i : Fin 2, (((![1,-1] : Fin 2 → ℤ) i) : ℝ) * φ (![p,n] i)) = _
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  simp only [Distributional, he]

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

/-- Independence of saddle-splay needs no sign or charge hypotheses. -/
theorem shift (hb : BallFacts) (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v) (s t k q r : ℝ) :
    energy d s t k q = energy d s t k r := by
  obtain ⟨D, _, hi, h1, hg, _⟩ := hd.ball hb hK hv isCompact_empty
  have hz := hd.gradient_zero hK hv
  have hi' : K ⊆ D.region := subset_union_left.trans hi
  have he (a : ℝ) : (reframe (traced d v)).elastic D s t k a = energy d s t k a := by
    simp only [Director.elastic, reframe_energy]
    exact energy_restrict hz hi' _ _ _ _
  have hw : ∀ᵐ x ∂D.σ, (reframe (traced d v)).tr x = v := Eventually.of_forall fun _ => rfl
  have hdet := constant_total_det (reframe_H1 h1) hw hg
  rw [← he q, ← he r, Director.elastic, Director.elastic,
    energy_shift (reframe_finite h1) s t k q r, hdet, mul_zero, add_zero]

variable {c : Charges}

/-- Neutrality follows by testing with a cutoff of the constant one. -/
theorem Distributional.neutral (hc : Distributional d c) (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v) : c.neutral := by
  have hz : ∀ᵐ x, x ∉ K → current d x = 0 :=
    (hd.gradient_zero hK hv).mono fun _ hx h => current_zero (hx h)
  have h := hc.smooth hK hz (fun _ => 1) contDiff_const
  have hsum : (∑ i, (c.d i : ℝ)) = 0 := by
    apply (mul_eq_zero.mp (show -(4*π) * (∑ i, (c.d i : ℝ)) = 0 by
      simpa [Charges.eval] using h.symm)).resolve_left
    exact neg_ne_zero.mpr (by positivity)
  unfold Charges.neutral
  exact_mod_cast hsum

/-- Theorem 1(c), including the minimizing jets and maximization over all
admissible shifts. The last inequality uses the unshifted whole-space energy. -/
theorem finite_system (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hc : Distributional d c) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    let m := min s t
    (∀ a ∈ Icc 0 (2*m), IsLeast
      {r : ℝ | ∃ j : Jet, 0 < j.mass ∧ r = j.energy s t k a / j.mass} (ratio m k a)) ∧
    IsGreatest (ratio m k '' Icc 0 (2*m)) (min m (√(m*k))) ∧
    4*π*min m (√(m*k))*c.length ≤ energy d s t k q :=
  ⟨fun a ha => (ratio_exact s t k a hs ht hk ha).2, ratio_max _ _ (lt_min hs ht) hk,
    (CompactSystem.point_defects_dist compactComposition hd hK hv hc s t k q hs ht hk).2.2⟩

/-- Theorem 1(a,c) for a locally Sobolev director that is constant outside a
compact set. All integrals in the conclusion are Lebesgue integrals over
the whole space. Charge neutrality is a consequence of the assumptions. -/
theorem point_defects_local (hd : LocalSobolev d)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hc : Distributional d c) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, energy d s t k q = energy d s t k r) ∧
    4*π*keff (min s t) k*‖c.moment‖ ≤ energy d s t k q ∧
    4*π*min (min s t) (√(min s t*k))*c.length ≤ energy d s t k q :=
  CompactSystem.point_defects_dist compactComposition (hd.global hK hv) hK hv hc s t k q hs ht hk

end Nematic.Global
