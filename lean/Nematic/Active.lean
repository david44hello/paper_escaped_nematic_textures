-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.FiniteInterval
public import Nematic.PhysicalAverage

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Active
open Decay

theorem work_eq (ζ : ℝ) (n : Coord) (G : Mat) :
    work (stress ζ n) G = ζ * Rate.contract n (symmPart G) := by
  simp only [work, stress, Matrix.of_apply, Rate.contract, Fin.sum_univ_three, symmPart]
  ring

theorem in_frame (ζ : ℝ) (e : Frame) (G : Mat) :
    work (stress ζ e.axis) G =
    ζ * (e.O.transpose * Stationary.symPart G * e.O) 2 2 := by
  rw [work_eq]
  simp only [Rate.contract, Frame.axis, symmPart, Stationary.symPart, Matrix.mul_apply,
    Matrix.of_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

variable {B : Body} {u : Space → Coord} {σ : Space → Mat}

theorem power_eq (hb : Bornology.IsBounded B.region) (green : Green B)
    (hu : ∀ i, C1 B (fun x => u x i)) (hw : ∀ᵐ x ∂B.σ, u x = 0)
    (hσ : ∀ i j, C1 B (fun x => σ x i j)) :
    forcePower B u σ = ∫ x, work (σ x) (gradient u x) ∂B.μ := by
  let f := fun i j x => diff (fun y => σ y i j) j x * u x i
  let g := fun (i j : Fin 3) (x : Space) => σ x i j * gradient u x i j
  have hf (i j : Fin 3) : Integrable (f i j) B.μ :=
    volume_integrable hb (((hσ i j).derivative j).mul (hu i).cont)
  have hg (i j : Fin 3) : Integrable (g i j) B.μ :=
    volume_integrable hb ((hσ i j).cont.mul ((hu i).derivative j))
  have he (i j : Fin 3) : (∫ x, f i j x ∂B.μ) + (∫ x, g i j x ∂B.μ) = 0 := by
    refine (green _ _ (hσ i j) (hu i) j).trans ?_
    apply integral_eq_zero_of_ae
    filter_upwards [hw] with x hx
    simp [hx]
  change (∫ x, ∑ i, ∑ j, f i j x ∂B.μ) = ∫ x, -(∑ i, ∑ j, g i j x) ∂B.μ
  rw [integral_neg, ← add_eq_zero_iff_eq_neg,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hf i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hg i j),
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_finsetSum _ (fun j _ => hf i j), integral_finsetSum _ (fun j _ => hg i j),
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => he i j

theorem active_power (s : Slice) (p : Parameters)
    (hb : Bornology.IsBounded B.region) (green : Green B)
    (hn : C2 B s.d.n) (hu : C2 B s.u)
    (hw : ∀ᵐ x ∂B.σ, s.u x = 0)
    (hD : ∀ᵐ x ∂B.μ, (s.r x).lab (s.d.frame x) = symmPart (gradient s.u x)) :
    forcePower B s.u (fun x => stress p.ζ (s.d.n x)) = s.power B p := by
  have hs (i j : Fin 3) : C1 B (fun x => stress p.ζ (s.d.n x) i j) := by
    intro x hx
    exact contDiffAt_const.mul ((hn.component i x hx).mul (hn.component j x hx))
  rw [power_eq hb green hu.component hw hs]
  apply integral_congr_ae
  filter_upwards [hD] with x hx
  rw [work_eq, ← hx, Director.n, Rate.longitudinal]

variable {F : Flow} {p : Parameters} {a b : ℝ}

theorem Smooth.interval (h : Smooth F B p a b)
    (hb : Bornology.IsBounded B.region) (green : Green B) : Molecular.Interval F B p a b := by
  refine ⟨h.continuous,h.director,h.velocity,h.equations,fun t ht => ?_⟩
  have hm := h.equations t ht
  have hd := h.forced t ht
  unfold Forced at hd
  rw [active_power (F t) p hb green (h.director t ht) (h.velocity t ht) hm.noSlip hm.strain] at hd
  exact hd

/-- Theorem 4(c). Activity enters via the divergence of the printed
stress. Both effects of the one-constant energy, its first variation
and its dissipation estimate, are derived on the interval of existence. -/
theorem decay (hp : p.Positive) (hb : Bornology.IsBounded B.region) (ho : IsOpen B.region)
    (hσ : ∀ᵐ x ∂B.σ, x ∉ B.region) (green : Green B) (pc : DirichletPoincare B p.lam)
    (h : Smooth F B p a b) :
    (|p.ζ| ≤ p.critical →
      (∀ t ∈ Ioo a b, deriv (energy F B p) t ≤ 0) ∧ AntitoneOn (energy F B p) (Icc a b)) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → |p.ζ| ≤ (1-ε) * p.critical →
      0 < p.rate ε ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
        energy F B p v ≤ energy F B p u * Real.exp (-p.rate ε * (v-u))) :=
  Molecular.interval_stability hp hb ho hσ green pc (h.interval hb green)

end Active

end Nematic
