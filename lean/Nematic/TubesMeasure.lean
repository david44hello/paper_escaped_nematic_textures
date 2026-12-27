-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesShell
public import Nematic.TubesJet

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

def radius (x : Space) := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
def height (x : Space) := x 2
def distSeg (L : ℝ) (x : Space) :=
  Real.sqrt (radius x ^ 2 + (max 0 (max (-height x) (height x - L)))^2)

@[fun_prop] lemma radius_cont : Continuous radius := by unfold radius; fun_prop
@[fun_prop] lemma height_cont : Continuous height := by unfold height; fun_prop
@[fun_prop] lemma dist_cont (L : ℝ) : Continuous (distSeg L) := by unfold distSeg; fun_prop
lemma radius_nn (x : Space) : 0 ≤ radius x := Real.sqrt_nonneg _
lemma radius_le (L : ℝ) (x : Space) : radius x ≤ distSeg L x := by
  unfold distSeg
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (max 0 (max (-height x) (height x - L)))])
lemma dist_eq {L : ℝ} {x : Space} (hz : height x ∈ Icc 0 L) :
    distSeg L x = radius x := by
  rw [distSeg, max_eq_left (max_le (neg_nonpos.mpr hz.1) (sub_nonpos.mpr hz.2))]
  simpa using Real.sqrt_sq (radius_nn x)

def slab (a b : ℝ) (F : ℝ → ℝ → ℝ) (x : Space) :=
  if height x ∈ Ioo a b then F (height x) (radius x) else 0

/-- Textbook cylindrical integration (Fubini and change of variables).
The Jacobian condition is explicit, for arbitrary positive smooth scale.
Only the case with a z-independent transformed integrand is needed. -/
def PolarFormula : Prop :=
  ∀ (a b : ℝ) (w : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (g : ℝ → ℝ),
    a ≤ b → ContDiffOn ℝ 1 w (Ioo a b) → (∀ z ∈ Ioo a b, 0 < w z) →
    Measurable (Function.uncurry F) →
    (∀ z ∈ Ioo a b, ∀ r : ℝ, 0 < r → 2*π*r*(w z)^2 * F z (w z*r) = g r) →
    IntegrableOn g (Ioi 0) →
    Integrable (slab a b F) ∧ (∫ x, slab a b F x) = (b-a) * ∫ r in Ioi (0:ℝ), g r

/-- Coarea and the Steiner formula for a segment's parallel surfaces. -/
def SteinerFormula (L : ℝ) : Prop :=
  ∀ (a b : ℝ) (g : ℝ → ℝ), 0 < a → a ≤ b → ContinuousOn g (Icc a b) →
    let F := fun x => (Icc a b).indicator g (distSeg L x)
    Integrable F ∧ (∫ x, F x) = ∫ r in a..b, (2*π*L*r + 4*π*r^2)*g r

def rescale (w f : ℝ → ℝ) (z r : ℝ) := f (r/w z) / (w z)^2

lemma rescale_integral (H : PolarFormula) {a b : ℝ} {w f : ℝ → ℝ}
    (hab : a ≤ b) (hw : ContDiff ℝ ∞ w) (hp : ∀ z ∈ Ioo a b, 0 < w z)
    (hm : Measurable f) (hf : FinitePlane f) :
    Integrable (slab a b (rescale w f)) ∧
    (∫ x, slab a b (rescale w f) x) = (b-a)*plane f := by
  refine H a b w _ _ hab (hw.of_le (by simp)).contDiffOn hp ?_ ?_ hf
  · have hw' := hw.continuous.measurable
    unfold Function.uncurry rescale
    fun_prop
  intro z hz r _
  have ho := hp z hz
  unfold rescale
  rw [mul_div_cancel_left₀ _ ho.ne']
  field_simp

/-- Smooth taper. Only its restriction to (0,L) is used. -/
structure Taper (L δ : ℝ) where
  s : ℝ → ℝ
  smooth : ContDiff ℝ ∞ s
  range : ∀ z ∈ Ioo 0 L, s z ∈ Ioc 0 1
  slope : ∀ z ∈ Ioo 0 L, |deriv s z| ≤ 2/δ
  left : ∀ z, z ≤ δ/2 → s z = z/δ
  right : ∀ z, L-δ/2 ≤ z → s z = (L-z)/δ
  middle : ∀ z ∈ Icc δ (L-δ), s z = 1 ∧ deriv s z = 0

variable {L δ η : ℝ} (S : Taper L δ)

def scale (η : ℝ) (z : ℝ) := η*δ^2*S.s z

lemma scale_smooth (η : ℝ) : ContDiff ℝ ∞ (scale S η) :=
  contDiff_const.mul S.smooth

lemma scale_pos (hd : 0 < δ) (he : 0 < η) {z : ℝ} (hz : z ∈ Ioo 0 L) :
    0 < scale S η z := mul_pos (by positivity) (S.range z hz).1

lemma scale_deriv (η z : ℝ) :
    deriv (scale S η) z = η*δ^2*deriv S.s z :=
  ((S.smooth.differentiable (by simp) z).hasDerivAt.const_mul _).deriv

/-- Actual axial derivative of a dilated angle. -/
theorem longitudinal {w f : ℝ → ℝ} (hw : Differentiable ℝ w)
    (hf : Differentiable ℝ f) (z r : ℝ) (h : w z ≠ 0) :
    deriv (fun y => f (r/w y)) z =
      -(r/w z)*deriv w z*(deriv f (r/w z)/w z) := by
  have hh := (hf _).hasDerivAt.comp z ((hasDerivAt_const z r).div (hw z).hasDerivAt h)
  rw [show (fun y => f (r/w y)) = f ∘ ((fun _ => r) / w) from rfl, hh.deriv]
  simp; ring

theorem transverse {f : ℝ → ℝ} (hf : Differentiable ℝ f) (r w : ℝ) :
    deriv (fun y => f (y/w)) r = deriv f (r/w)/w := by
  have hh := (hf _).hasDerivAt.comp r ((hasDerivAt_id' r).div_const w)
  rw [show (fun y => f (y/w)) = f ∘ (fun y => y/w) from rfl, hh.deriv]
  ring

end Nematic.Tubes
