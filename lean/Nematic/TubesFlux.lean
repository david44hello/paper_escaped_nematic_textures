-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesDegree

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

lemma face_coords (z r φ : ℝ) (hr : 0 < r) :
    height (facePoint z r φ) = z ∧ radius (facePoint z r φ) = r := by
  refine ⟨rfl,?_⟩
  change Real.sqrt ((r*Real.cos φ)^2+(r*Real.sin φ)^2) = r
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]

lemma on_disk (z r φ β θ : ℝ) (hr : 0 < r) :
    disk β θ (facePoint z r φ) = polar (φ+β) θ := by
  unfold disk polar
  rw [(face_coords z r φ hr).2,Real.cos_add,Real.sin_add]
  have h0 : facePoint z r φ 0 = r*Real.cos φ := rfl
  have h1 : facePoint z r φ 1 = r*Real.sin φ := rfl
  rw [h0,h1]
  funext i
  fin_cases i <;> simp <;> field_simp <;> ring_nf <;> simp

lemma polar_area {f : ℝ → ℝ} (hf : Differentiable ℝ f) (β r φ : ℝ) :
    area (fun u v => polar (v+β) (f u)) r φ = Real.sin (f r)*deriv f r := by
  have hd := (hf r).hasDerivAt
  simp [area, Matrix.det_fin_three, polar]
  rw [hd.sin.deriv,hd.cos.deriv]
  linear_combination
    Real.sin (f r) * deriv f r * (Real.sin (φ+β)^2 + Real.cos (φ+β)^2) *
      Real.sin_sq_add_cos_sq (f r) +
    Real.sin (f r) * deriv f r * Real.sin_sq_add_cos_sq (φ+β)

lemma map_area {m : ℝ → ℝ → Coord} {f : ℝ → ℝ} {a : ℝ} (hf : Differentiable ℝ f)
    (β : ℝ) (he : ∀ r ∈ Ioo 0 a, ∀ φ, m r φ = polar (φ+β) (f r))
    {r : ℝ} (hr : r ∈ Ioo 0 a) (φ : ℝ) :
    area m r φ = Real.sin (f r)*deriv f r := by
  have h1 (i : Fin 3) :
      (fun u => m u φ i) =ᶠ[𝓝 r] (fun u => polar (φ+β) (f u) i) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
    rw [he u hu φ]
  have h2 (i : Fin 3) : (fun v => m r v i) = (fun v => polar (v+β) (f r) i) := by
    funext v; rw [he r hr v]
  rw [← polar_area hf β r φ]
  unfold area
  simp only [(h1 _).deriv_eq,h2, he r hr φ]

lemma face_flux_eq {n : Space → Coord} {f : ℝ → ℝ} {a z : ℝ} (ha : 0 < a)
    (hf : ContDiff ℝ ∞ f) (β : ℝ)
    (he : ∀ x, radius x ≤ a → height x = z → n x = disk β (f (radius x)) x) :
    faceFlux n z a = faceDegree f a := by
  have hm : ∀ r ∈ Ioo 0 a, ∀ φ, n (facePoint z r φ) = polar (φ+β) (f r) := by
    intro r hr φ
    obtain ⟨hh,hρ⟩ := face_coords z r φ hr.1
    rw [he _ (hρ.le.trans hr.2.le) hh, hρ, on_disk _ _ _ _ _ hr.1]
  rw [faceFlux, faceDegree, intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hh := map_area (m := fun r φ => n (facePoint z r φ))
    (hf.differentiable (by simp)) β hm hr
  simp_rw [hh,intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- The normalized signed area integrals of the actual director on the
two nonconstant faces, with their respective outward orientations. -/
theorem Charges.face_flux {L : ℝ} {n : Space → Coord} (hc : Charges L n) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, faceFlux n a a = -1 ∧ -faceFlux n (L-a) a = 1 := by
  filter_upwards [hc,self_mem_nhdsWithin] with a h ha
  obtain ⟨f,g,β,hf,hg,h1,h2,hh⟩ := h
  rw [face_flux_eq (z := a) (n := n) ha hf β (fun x hx => (hh x hx).1),
    face_flux_eq (z := L-a) (n := n) ha hg β (fun x hx => (hh x hx).2.1)]
  exact ⟨h1,h2⟩

end Nematic.Tubes
