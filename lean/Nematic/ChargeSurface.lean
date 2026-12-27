-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Tubes

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Tubes

theorem constant_angle {m : ℝ → ℝ → Coord} {r : ℝ} {c : Coord}
    (h : ∀ v, m r v = c) (φ : ℝ) : area m r φ = 0 := by
  have he (i : Fin 3) : (fun v => m r v i) = fun _ => c i := by
    ext v
    rw [h]
  simp [area, he, Matrix.det_fin_three]

theorem face_zero {n : Space → Coord} {z a : ℝ} (ha : 0 < a)
    (ht : ∀ x, radius x ≤ a → height x = z → n x = axial 1) :
    faceFlux n z a = 0 := by
  have van : (∫ r in (0:ℝ)..a, ∫ φ in (0:ℝ)..2*π,
      area (fun u v => n (facePoint z u v)) r φ) = 0 := by
    rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    have h (v : ℝ) : n (facePoint z r v) = axial 1 := by
      obtain ⟨hz,hρ⟩ := face_coords z r v hr.1
      exact ht _ (hρ.le.trans hr.2.le) hz
    simp_rw [constant_angle (m := fun u v => n (facePoint z u v)) (r := r) h]
    simp
  rw [faceFlux, van, zero_div]

theorem side_zero {n : Space → Coord} {z a : ℝ} (ha : 0 < a)
    (ht : ∀ x, radius x = a → height x ∈ Icc (z-a) (z+a) → n x = axial 1) :
    closedFlux n z a = faceFlux n (z+a) a - faceFlux n (z-a) a := by
  have van : (∫ h in (z-a)..(z+a), ∫ φ in (0:ℝ)..2*π,
      area (fun u v => n (facePoint u a v)) h φ) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith : z-a ≤ z+a)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    have h (v : ℝ) : n (facePoint r a v) = axial 1 := by
      obtain ⟨hz,hρ⟩ := face_coords r a v ha
      exact ht _ hρ (hz.symm ▸ Ioc_subset_Icc_self hr)
    simp_rw [constant_angle (m := fun u v => n (facePoint u a v)) (r := r) h]
    simp
  rw [closedFlux, van, zero_div, sub_zero]

theorem Charges.closed {L : ℝ} {n : Space → Coord} (hc : Charges L n) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, closedFlux n 0 a = -1 ∧ closedFlux n L a = 1 := by
  filter_upwards [hc, hc.face_flux, self_mem_nhdsWithin] with a h hf ha
  have ha' : 0 < a := ha
  obtain ⟨f,g,β,_,_,_,_,hh⟩ := h
  have hl : faceFlux n (-a) a = 0 :=
    face_zero ha' (fun x hx hz => (hh x hx).2.2.1 (Or.inl hz))
  have hu : faceFlux n (L+a) a = 0 :=
    face_zero ha' (fun x hx hz => (hh x hx).2.2.1 (Or.inr hz))
  have h0 := side_zero (n := n) (z := 0) ha' (fun x hx hz =>
    (hh x hx.le).2.2.2 hx (Or.inl (by simpa using hz)))
  have hL := side_zero (n := n) (z := L) ha' (fun x hx hz =>
    (hh x hx.le).2.2.2 hx (Or.inr hz))
  rw [h0,hL,zero_add,zero_sub,hl,hu,hf.1,sub_zero,zero_sub,hf.2]
  exact ⟨rfl,rfl⟩

end Tubes

end Nematic
