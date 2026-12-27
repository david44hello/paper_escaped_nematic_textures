-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Definitions

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

theorem gronwall_energy (E : ℝ → ℝ) (rate : ℝ) (h : ∀ t : ℝ, 0 ≤ t →
    ∃ d : ℝ, HasDerivAt E d t ∧ d ≤ -rate * E t) (t : ℝ) (ht : 0 ≤ t) :
    E t ≤ E 0 * Real.exp (-rate*t) := by
  let g : ℝ → ℝ := fun s => E s * Real.exp (rate * s)
  have hg : ∀ s : ℝ, 0 ≤ s → ∃ d' : ℝ, HasDerivAt g d' s ∧ d' ≤ 0 := by
    intro s hs
    obtain ⟨d, hEd, hd⟩ := h s hs
    have h1 : HasDerivAt (fun x => rate * x) (rate * 1) s :=
      (hasDerivAt_id s).const_mul rate
    rw [mul_one] at h1
    have h2 : HasDerivAt (fun x => Real.exp (rate * x)) _ s := h1.exp
    have hprod : HasDerivAt g _ s := hEd.mul h2
    refine ⟨_, hprod, ?_⟩
    have hsum : d + rate * E s ≤ 0 := by linarith
    have hmul : (d + rate * E s) * Real.exp (rate * s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hsum (le_of_lt (Real.exp_pos (rate * s)))
    refine le_trans (le_of_eq ?_) hmul
    ring
  have hantitone : AntitoneOn g (Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    · intro s hs
      obtain ⟨_, hgd, _⟩ := hg s hs
      exact hgd.continuousAt.continuousWithinAt
    · intro s hs
      obtain ⟨_, hgd, _⟩ := hg s (interior_subset hs)
      exact hgd.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨d', hgd, hd'⟩ := hg s (interior_subset hs)
      rw [hgd.deriv]
      exact hd'
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have ht' : t ∈ Ici (0 : ℝ) := ht
  have hle : g t ≤ g 0 := hantitone h0 ht' ht
  change E t * Real.exp (rate * t) ≤ E 0 * Real.exp (rate * 0) at hle
  rw [mul_zero, Real.exp_zero, mul_one] at hle
  have hzero : rate * t + -rate * t = 0 := by ring
  calc E t = E t * Real.exp 0 := by rw [Real.exp_zero, mul_one]
    _ = E t * Real.exp (rate * t + -rate * t) := by rw [hzero]
    _ = E t * (Real.exp (rate * t) * Real.exp (-rate * t)) := by rw [Real.exp_add]
    _ = E t * Real.exp (rate * t) * Real.exp (-rate * t) := (mul_assoc _ _ _).symm
    _ ≤ E 0 * Real.exp (-rate * t) :=
      mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (-rate * t)))

end Nematic
