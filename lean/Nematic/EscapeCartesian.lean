-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapeCylinder

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.Escape

variable {m b R L : ℝ} {twist : Bool} {u : ℝ → ℝ}

/-- The radial and azimuthal components of a path velocity. -/
def dr (x : Space) (a b : ℝ) := cx x * a + cy x * b
def da (x : Space) (a b : ℝ) := -cy x * a + cx x * b

variable {p : ℝ → Space} {t a c : ℝ}

theorem rho_deriv (h0 : HasDerivAt (fun z => p z 0) a t)
    (h1 : HasDerivAt (fun z => p z 1) c t) (hr : 0 < rho (p t)) :
    HasDerivAt (fun z => rho (p z)) (dr (p t) a c) t := by
  have hp : (p t 0)^2 + (p t 1)^2 ≠ 0 := by rw [← rho_sq]; positivity
  have hd := (((h0.pow 2).add (h1.pow 2))).sqrt hp
  convert hd using 1
  · simp [rho_eq]
  · simp [dr, cx, cy, rho_eq]
    ring

theorem horizontal_deriv (h0 : HasDerivAt (fun z => p z 0) a t)
    (h1 : HasDerivAt (fun z => p z 1) c t) (hr : 0 < rho (p t)) :
    HasDerivAt (fun z => cx (p z)) (-cy (p t) * da (p t) a c / rho (p t)) t ∧
    HasDerivAt (fun z => cy (p z)) (cx (p t) * da (p t) a c / rho (p t)) t := by
  have hd := rho_deriv h0 h1 hr
  have hs := rho_sq (p t)
  constructor
  · convert h0.div hd hr.ne' using 1
    · rfl
    · simp only [cy, da, dr, cx]
      field_simp
      grind
  · convert h1.div hd hr.ne' using 1
    · rfl
    · simp only [cy, da, dr, cx]
      field_simp
      grind

theorem Half.tilt_deriv (h : Half m b twist u) (hR : 0 < R)
    (h0 : HasDerivAt (fun z => p z 0) a t) (h1 : HasDerivAt (fun z => p z 1) c t)
    (hr : rho (p t) ∈ Ioc 0 R) :
    HasDerivAt (fun z => tilt u R (p z))
      (deriv (angle u) (logRadius R (rho (p t))) * (1/rho (p t) * dr (p t) a c)) t :=
  by
    have hd := (logRadius_deriv hR hr.1).comp t (rho_deriv h0 h1 hr.1)
    exact (h.angles.2.2 _ (logRadius_nonpos hR hr)).differentiableAt.hasDerivAt.comp t hd

/-- Each column of the laboratory gradient differentiates the physical director
along its Cartesian coordinate, including at positive radii on the wall. -/
theorem Half.cartesian (h : Half m b twist u) (hR : 0 < R)
    (i j : Fin 3) (hr : rho (p t) ∈ Ioc 0 R)
    (h0 : HasDerivAt (fun z => p z 0) (if j = 0 then 1 else 0) t)
    (h1 : HasDerivAt (fun z => p z 1) (if j = 1 then 1 else 0) t) :
    HasDerivAt (fun z => (field twist u R).n (p z) i) ((field twist u R).G (p t) i j) t := by
  obtain ⟨hc, hs⟩ := horizontal_deriv h0 h1 hr.1
  have hθ := h.tilt_deriv hR h0 h1 hr
  have hρ := rho_deriv h0 h1 hr.1
  have he : (fun z => (field twist u R).n (p z) i) =ᶠ[𝓝 t]
      fun z => ![Real.sin (tilt u R (p z)) * direction twist (p z) 0,
        Real.sin (tilt u R (p z)) * direction twist (p z) 1, Real.cos (tilt u R (p z))] i := by
    filter_upwards [hρ.continuousAt.eventually (lt_mem_nhds hr.1)] with z hz
    rw [field_off twist u R hz]
  rw [h.lab hR hr]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have hx := hθ.sin.mul hc
  have hy := hθ.sin.mul hs
  have hn := hθ.sin.mul hs.neg
  have hz := hθ.cos
  cases twist <;> fin_cases i
  · convert hx using 1
    · rfl
    fin_cases j <;> simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;>
      simp [turn, gradient, dr, da] <;> ring
  · convert hy using 1
    · rfl
    fin_cases j <;> simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;>
      simp [turn, gradient, dr, da] <;> ring
  · convert hz using 1
    · rfl
    fin_cases j <;> simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;>
      simp [turn, gradient, dr] <;> ring
  · convert hn using 1
    · rfl
    fin_cases j <;> simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;>
      simp [turn, gradient, dr, da] <;> ring
  · convert hx using 1
    · rfl
    fin_cases j <;> simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;>
      simp [turn, gradient, dr, da] <;> ring
  · convert hz using 1
    · rfl
    fin_cases j <;> simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;>
      simp [turn, gradient, dr] <;> ring

end Nematic.Escape
