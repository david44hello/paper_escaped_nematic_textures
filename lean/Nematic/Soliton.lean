-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Dilation

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

/-- Total excess of the dilated field, split into densities homogeneous of degree
two, one and zero in the gradient. Dilation multiplies every gradient by a. -/
def excess (f₂ f₁ f₀ : Space → ℝ) (a : ℝ) :=
  (∫ x, a^2 * f₂ (a • x)) + (∫ x, a * f₁ (a • x)) + (∫ x, f₀ (a • x))

theorem excess_scaling (f₂ f₁ f₀ : Space → ℝ) (a : ℝ) (ha : 0 < a) :
    excess f₂ f₁ f₀ a = derrickEnergy (∫ x, f₂ x) (∫ x, f₁ x) (∫ x, f₀ x) a := by
  have e1 := scale_integral f₁ a ha 1
  have e0 := scale_integral f₀ a ha 0
  simp only [pow_one, pow_zero, one_mul] at e1 e0
  unfold excess derrickEnergy
  rw [scale_integral f₂ a ha, e1, e0]
  field_simp

/-- Theorem 3(b) for all integrable densities of the three homogeneities.
In a director frame the three densities are the unshifted Jet energy,
K₂ q₀ times the twist, and χ H² (1 − n_z²) / 2. -/
theorem soliton (f₂ f₁ f₀ : Space → ℝ)
    (_h₂ : Integrable f₂) (_h₁ : Integrable f₁) (_h₀ : Integrable f₀)
    (ha : 0 < ∫ x, f₂ x) (hc : 0 ≤ ∫ x, f₀ x)
    (hs : HasDerivAt (excess f₂ f₁ f₀) 0 1) :
    let F := excess f₂ f₁ f₀
    let A := ∫ x, f₂ x
    let B := ∫ x, f₁ x
    let C := ∫ x, f₀ x
    A + 3*C = -2*B ∧ F 1 = (A-C)/2 ∧ B < 0 ∧
    deriv (deriv F) 1 = 3*C - A ∧
    (0 ≤ deriv (deriv F) 1 ↔ A ≤ 3*C) ∧
    (A ≤ 3*C ↔ A ≤ |B|) ∧ (A ≤ 3*C ↔ F 1 ≤ C) ∧
    (A = 3*C → deriv (deriv (deriv F)) 1 = -2*A ∧ -2*A < 0) ∧
    (F 1 < 0 → A < C ∧ 2*A < |B|) ∧
    (IsLocalMin F 1 → A < 3*C) ∧
    (A < 3*C → ∀ᶠ t in 𝓝[≠] (1:ℝ), F 1 < F t) ∧
    (C = 0 → ¬ IsLocalMin F 1) := by
  intro F A B C
  have he : F =ᶠ[𝓝 1] derrickEnergy A B C := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    exact excess_scaling _ _ _ _ ht
  obtain ⟨hv, e, bn, d, ds, bs, es, th, neg⟩ := virial A B C F ha hc he hs
  have necessary : IsLocalMin F 1 → A < 3*C := by
    intro hmin
    by_contra! h
    apply dilation_unstable A B C ha hc hv h
    change ∀ᶠ t in 𝓝 (1:ℝ), F 1 ≤ F t at hmin
    filter_upwards [hmin, he] with t ht eqt
    rwa [← he.eq_of_nhds, ← eqt]
  refine ⟨hv, e, bn, d, ds, bs, es, th, neg, necessary, ?_, ?_⟩
  · intro h
    filter_upwards [(stability_sign A B C hv ha).2 h, he.filter_mono nhdsWithin_le_nhds]
      with t ht eqt
    rwa [he.eq_of_nhds, eqt]
  · intro h hmin
    have : A < 3*C := necessary hmin
    change 0 < A at ha
    linarith

/-- Direct substitution of the physical densities. -/
theorem soliton_densities (j : Space → Jet) (u : Space → ℝ) (s t k q₀ χ H : ℝ)
    (a : ℝ) :
    let J := fun x => j (a • x)
    let scaled := fun x => Jet.mk (a*(J x).a) (a*(J x).b) (a*(J x).c)
      (a*(J x).d) (a*(J x).x) (a*(J x).y)
    (∫ x, (scaled x).energy s t k 0) + (∫ x, t*q₀*((scaled x).c-(scaled x).b)) +
      (∫ x, χ*H^2/2*(1-u (a • x)^2)) =
    excess (fun x => (j x).energy s t k 0) (fun x => t*q₀*((j x).c-(j x).b))
      (fun x => χ*H^2/2*(1-u x^2)) a := by
  intro J scaled
  unfold excess
  congr 2
  · apply integral_congr_ae
    filter_upwards with x
    dsimp [scaled, J, Jet.energy]
    ring
  · apply integral_congr_ae
    filter_upwards with x
    dsimp [scaled, J]
    ring

end Nematic
