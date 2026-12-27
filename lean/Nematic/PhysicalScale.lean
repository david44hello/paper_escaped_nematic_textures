-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.PhysicalScaleCompact
public import Nematic.PhysicalScaleRigidity

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix ContDiff
namespace Nematic.PhysicalScale

open Global

/-!
# Theorem 3(b) for physical directors

The radial function is the actual excess evaluated on the pulled-back
director. Its three coefficients are the undeformed elastic, chiral
and aligning energies. The cancellation of the saddle-splay term is
needed only for independence of the elastic coefficient K₂₄.
-/

variable {d : Director} {s t k q₀ χ H : ℝ}

/-- The first variation exists independently of stationarity. -/
theorem radial_derivative (d : Director) (s t k q₀ χ H : ℝ) :
    HasDerivAt (radial d s t k q₀ χ H)
      (-E₂ d s t k - 2 * E₁ d t q₀ - 3 * E₀ d χ H) 1 := by
  apply (chiral_derrick_scaling_first_deriv _ _ _).1.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with a ha
  exact radial_scaling d s t k q₀ χ H ha

private theorem localMin_of_strict {F : ℝ → ℝ}
    (h : ∀ᶠ a in 𝓝[≠] (1 : ℝ), F 1 < F a) : IsLocalMin F 1 := by
  change ∀ᶠ a in 𝓝 (1 : ℝ), F 1 ≤ F a
  filter_upwards [eventually_nhdsWithin_iff.mp h] with a ha
  by_cases h1 : a = 1
  · exact h1.symm ▸ le_rfl
  · exact (ha h1).le

/-- At the cubic endpoint the other side of the stationary point
has strictly higher energy throughout the positive half-line below 1. -/
private theorem endpoint_left {A B C a : ℝ} (hA : 0 < A) (hv : A + 3*C = -2*B)
    (he : A = 3*C) (ha : 0 < a) (ha1 : a < 1) :
    derrickEnergy A B C 1 < derrickEnergy A B C a := by
  apply sub_pos.mp
  rw [energy_factor A B C a ha hv]
  have hp : 0 < (C-A)*a+2*C := by
    nlinarith [mul_pos (show 0 < C by linarith) (sub_pos.mpr ha1)]
  exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ha1.ne)) hp) (by positivity)

/-- For the unshifted energy, no far-field condition beyond finiteness
of the lower-order terms is needed. The weak gradient supplies the
elastic integrability, and the unit director gives E₀ ≥ 0. -/
theorem soliton_finite (hd : Homogeneous d)
    (h₁ : Integrable (chiral d t q₀)) (h₀ : Integrable (aligning d χ H))
    (hχ : 0 < χ) (h₂ : 0 < E₂ d s t k)
    (hs : HasDerivAt (radial d s t k q₀ χ H) 0 1) :
    RadialLaws (E₂ d s t k) (E₁ d t q₀) (E₀ d χ H) (radial d s t k q₀ χ H) := by
  have he := radial_eq_excess d s t k q₀ χ H
  have hsol := Nematic.soliton _ _ _ (hd.elastic_integrable s t k 0) h₁ h₀ h₂
    (E₀_nonneg d hχ H) (he ▸ hs)
  rw [← he] at hsol
  obtain ⟨hv, hv₁, hb, hdd, hsign, hcb, hec, hthird, hneg, hmin, hstrict, hoff⟩ := hsol
  have hscale (a : ℝ) (ha : 0 < a) := radial_scaling d s t k q₀ χ H ha
  have hdown (h : 3 * E₀ d χ H ≤ E₂ d s t k) (a : ℝ) (ha : 1 < a) :
      radial d s t k q₀ χ H a < radial d s t k q₀ χ H 1 := by
    rw [hscale a (zero_lt_one.trans ha), hscale 1 zero_lt_one]
    exact (stability_sign _ _ _ hv h₂).1 h a ha
  refine ⟨hscale, hs, hv, hv₁, hb, hdd, hsign, hcb, hec,
    ⟨hmin, fun h => localMin_of_strict (hstrict h)⟩,
    ⟨fun h => hmin (localMin_of_strict h), hstrict⟩, hdown, ?_, ?_,
    fun h => (hneg h).2, hoff⟩
  · intro heq
    have heq' : E₂ d s t k + 3 * E₀ d χ H = -2 * E₁ d t q₀ := hv
    obtain ⟨ht, hn⟩ := hthird heq
    refine ⟨by linarith only [heq', heq], hs.deriv, ?_, ht, hn, ?_, hdown heq.ge⟩
    · exact hdd.trans (sub_eq_zero.mpr heq.symm)
    · intro a ha
      rw [hscale 1 zero_lt_one, hscale a ha.1]
      exact endpoint_left h₂ hv heq ha.1 ha.2
  · rw [hv₁]
    change (E₂ d s t k - E₀ d χ H) / 2 < 0 ↔ E₂ d s t k < E₀ d χ H
    constructor <;> intro h <;> linarith only [h]

/-- Theorem 3(b), finite-energy decaying case. No global L² condition
is imposed on n or its difference from a constant. -/
theorem soliton_decay (hd : Homogeneous d) (h : Decay d t q₀ χ H)
    (hχ : 0 < χ) (h₂ : 0 < E₂ d s t k)
    (hs : HasDerivAt (radial d s t k q₀ χ H) 0 1) : Conclusions d s t k q₀ χ H := by
  have laws := soliton_finite hd h.chiral_int h.aligning_int hχ h₂ hs
  refine ⟨laws, fun _ ha => ⟨hd.dilate ha, h.dilate ha⟩, fun _ ha q =>
    ⟨(hd.dilate ha).elastic_integrable s t k q,
      (hd.dilate ha).energy_eq (h.dilate ha).null_zero s t k q⟩,
    (radial_one _ _ _ _ _ _ _).symm.trans laws.value, ?_⟩
  intro hn
  have hz : E₀ d χ H = 0 := by rw [hn, E₀_zero]
  have he := laws.second
  rw [hz, mul_zero, zero_sub] at he
  exact ⟨he, he.trans_lt (neg_neg_of_pos h₂), laws.no_min_of_zero hz⟩

/-- Theorem 3(b), compact-perturbation case. Neither integrability of
the lower-order terms nor null cancellation is an extra assumption. -/
theorem soliton_compact (hd : Homogeneous d) {K : Set Space} (hK : IsCompact K)
    (hv : ∀ᵐ x, x ∉ K → d.n x = axial 1)
    (hχ : 0 < χ) (h₂ : 0 < E₂ d s t k)
    (hs : HasDerivAt (radial d s t k q₀ χ H) 0 1) : Conclusions d s t k q₀ χ H :=
  soliton_decay hd (decay_of_compact hd hK hv t q₀ χ H) hχ h₂ hs

/-- Even without a stationarity hypothesis a zero-field local minimum
is impossible. A minimum would itself give stationarity. -/
theorem zero_field (hd : Homogeneous d) (h₁ : Integrable (chiral d t q₀))
    (hχ : 0 < χ) (h₂ : 0 < E₂ d s t k) :
    ¬ IsLocalMin (radial d s t k q₀ χ 0) 1 := by
  intro hm
  have hs := radial_derivative d s t k q₀ χ 0
  rw [hm.hasDerivAt_eq_zero hs] at hs
  have h₀ : Integrable (aligning d χ 0) := by
    simp [show aligning d χ 0 = 0 by ext; simp [aligning]]
  exact (soliton_finite hd h₁ h₀ hχ h₂ hs).no_min_of_zero (E₀_zero _ _) hm

/-- Step 3.2 at zero field for every nonconstant finite-energy director
with the stated decay. There is no stationarity or positivity premise
on the energy. -/
theorem zero_field_nonconstant (hd : Homogeneous d)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hχ : 0 < χ)
    (h₁ : Integrable (chiral d t q₀)) (hz : (∫ x, nullTerm (d.G x)) = 0)
    (hn : ¬ ∃ c : Coord, ∀ᵐ x, d.n x = c) :
    ¬ IsLocalMin (radial d s t k q₀ χ 0) 1 :=
  zero_field hd h₁ hχ (hd.E₂_pos hs ht hk hz hn)

/-- In particular, no nontrivial compact perturbation of the axial
state is stable under dilation at zero field. -/
theorem zero_field_compact (hd : Homogeneous d) {K : Set Space} (hK : IsCompact K)
    (hv : ∀ᵐ x, x ∉ K → d.n x = axial 1) (hn : ¬ ∀ᵐ x, d.n x = axial 1)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hχ : 0 < χ) (q₀ : ℝ) :
    ¬ IsLocalMin (radial d s t k q₀ χ 0) 1 := by
  have h := decay_of_compact hd hK hv t q₀ χ 0
  apply zero_field_nonconstant hd hs ht hk hχ h.chiral_int h.null_zero
  rintro ⟨c, hc⟩
  have hp : 0 < volume Kᶜ :=
    hK.isClosed.isOpen_compl.measure_pos volume (Set.nonempty_compl.mpr hK.ne_univ)
  obtain ⟨x, hx, he, he'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (ae_restrict_of_ae (hc.and hv))
  exact hn (hc.mono fun _ hy => hy.trans (he.symm.trans (he' hx)))

end Nematic.PhysicalScale
