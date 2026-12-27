-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.CapillaryLaw

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped ContDiff Matrix
namespace Axial

open Cylinder Flux RelativeDegree

variable {R L : ℝ}

theorem line_repr (z : ℝ) (y : Plane) :
    embed (z,y) = embed (0,y) + z • zAxis := by
  ext i
  fin_cases i <;> simp [embed, zAxis]

theorem line_deriv {φ : Space → ℝ} (hp : ContDiff ℝ ∞ φ)
    (y : Plane) (z : ℝ) :
    deriv (fun t => φ (embed (t,y))) z = fderiv ℝ φ (embed (z,y)) zAxis := by
  have he : HasDerivAt (fun t => embed (t,y)) zAxis z := by
    rw [show (fun t : ℝ => embed (t,y)) = (fun t => embed (0,y) + t • zAxis) from funext fun t => line_repr t y]
    simpa using (((hasDerivAt_id' z).smul_const zAxis).const_add (embed (0,y)))
  exact (((hp.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt z he).deriv

theorem line_test {φ : Space → ℝ} (hL : 0 < L) (hp : ContDiff ℝ ∞ φ)
    (ht : tsupport φ ⊆ Extension.slab L) (y : Plane) :
    (∫ z, fderiv ℝ φ (embed (z,y)) zAxis ∂dz L) = 0 := by
  let f := fun z => φ (embed (z,y))
  have hdiff : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (φ ∘ (fun t : ℝ => embed (t,y)))
    rw [show (fun t : ℝ => embed (t,y)) = (fun t => embed (0,y) + t • zAxis) from funext fun t => line_repr t y]
    exact hp.comp (by fun_prop)
  have h0 : f 0 = 0 :=
    image_eq_zero_of_notMem_tsupport (f := φ) fun h => (ht h).1.false
  have h1 : f L = 0 :=
    image_eq_zero_of_notMem_tsupport (f := φ) fun h => (ht h).2.false
  have hder (z : ℝ) : fderiv ℝ φ (embed (z,y)) zAxis = deriv f z :=
    (line_deriv hp y z).symm
  simp_rw [hder]
  rw [dz, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hdiff.differentiable (by simp) x)
      ((hdiff.continuous_deriv (by simp)).intervalIntegrable 0 L), h0, h1, sub_zero]

theorem current_smul {d : Director} {x : Space} (hz : ∀ i, d.G x i 2 = 0) :
    current d x = current d x 2 • zAxis := by
  have h := planarCurrent_zero hz
  have h0 : current d x 0 = 0 := congrArg (fun y : Plane => y 0) h
  have h1 : current d x 1 = 0 := congrArg (fun y : Plane => y 1) h
  ext i
  fin_cases i <;> simp [zAxis, h0, h1]

/-- For an escaped profile the current has no planar components, and
its axial component is independent of height. Integrate any slab test
along the axial lines, including when the test meets the lateral wall. -/
theorem field_A2 {m b : ℝ} {twist : Bool} {u : ℝ → ℝ}
    (h : Escape.Half m b twist u) (hr : 0 < R) (hl : 0 < L)
    (hd : (Escape.field twist u R).H1 (body R L)) (w c s : ℝ) :
    Extension.A2 R L w c s (Escape.field twist u R) := by
  let d := Escape.field twist u R
  intro φ hp hc ht
  rw [Extension.integral_eq_body hr, body_volume]
  have hi := Extension.test_integrable hd hp hc
  unfold cyl area dz at hi ⊢
  rw [integral_map embed_measurable.aemeasurable hi.aestronglyMeasurable]
  refine Eq.trans (integral_prod_symm _ (hi.comp_measurable embed_measurable)) ?_
  have hne : ∀ᵐ y ∂area R, y ≠ 0 := ae_restrict_of_ae (by simp [ae_iff])
  refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (integral_zero _ _)
  filter_upwards [hne, ae_restrict_mem (μ := (volume : Measure Plane))
    (s := disk R) measurableSet_ball] with y hy hdy
  have he (z : ℝ) : current d (embed (z,y)) = current d (embed (0,y)) 2 • zAxis := by
    obtain ⟨hg,hz⟩ := field_lab h hr z ⟨norm_pos_iff.mpr hy, (mem_ball_zero_iff.mp hdy).le⟩
    have hn := (Escape.field_axial_invariance twist u R
      (x := embed (z,y)) (y := embed (0,y)) rfl rfl).1
    rw [current_smul (d := d) hz, current_eq, current_eq]
    unfold d
    rw [hn,hg]
  change (∫ z, fderiv ℝ φ (embed (z,y)) (current d (embed (z,y))) ∂dz L) = 0
  have hact (z : ℝ) : fderiv ℝ φ (embed (z,y)) (current d (embed (z,y))) =
      current d (embed (0,y)) 2 * fderiv ℝ φ (embed (z,y)) zAxis := by
    rw [he z, map_smul, smul_eq_mul]
  simp_rw [hact]
  rw [integral_const_mul, line_test hl hp ht, mul_zero]

end Axial

end Nematic
