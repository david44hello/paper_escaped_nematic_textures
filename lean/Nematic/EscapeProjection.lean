-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapeWall

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.Escape

variable {m b R L : ℝ} {twist : Bool} {u : ℝ → ℝ}

open Real
open scoped Classical

def point (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]

theorem continuous_point {X : Type*} [TopologicalSpace X] {x y z : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun i => point (x i) (y i) (z i)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (f := fun i => ![x i,y i,z i]) ?_
  apply continuous_pi
  intro j
  fin_cases j
  · exact hx
  · exact hy
  · exact hz

def side (R z θ : ℝ) := point (R*cos θ) (R*sin θ) z

def edge (j : Fin 3) (s t z : ℝ) :=
  if j = 0 then point s t z else point t s z

def capPoint (z : ℝ) (p : Plane) := point (p 0) (p 1) z

theorem line_edge (j : Fin 3) (hj : j ≠ 2) (y : Plane) (s : ℝ) :
    line j y s = edge j s (y 0) (y 1) := by
  ext i
  fin_cases j <;> fin_cases i <;> first | rfl | contradiction

theorem line_cap (y : Plane) (s : ℝ) : line 2 y s = capPoint s y := by
  ext i
  fin_cases i <;> rfl

def rect (a b c d : ℝ) := Ioo a b ×ˢ Ioo c d

theorem rect_integrable {f : ℝ × ℝ → ℝ} (hf : Continuous f) (a b c d : ℝ) :
    IntegrableOn f (rect a b c d) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem rect_integral {f : ℝ × ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (c d : ℝ) :
    (∫ p in rect a b c d, f p) = ∫ z in Ioo c d, ∫ t in a..b, f (t,z) := by
  have hi := rect_integrable hf a b c d
  rw [IntegrableOn, rect, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [rect, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm f hi]
  exact integral_congr_ae (Eventually.of_forall fun z =>
    by dsimp only; rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo])

def unpack : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem unpack_volume : MeasurePreserving unpack :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem slice_horizontal (hR : 0 < R) (L : ℝ) (j : Fin 3) (hj : j ≠ 2)
    {f : Space → ℝ} (hf : Continuous f) :
    sliceFlux R L j f = ∫ z in Ioo 0 L, ∫ t in -R..R,
      f (edge j (spanR R t) t z) - f (edge j (-spanR R t) t z) := by
  let g := fun p : ℝ × ℝ => f (edge j (spanR R p.1) p.1 p.2) -
    f (edge j (-spanR R p.1) p.1 p.2)
  have hg : Continuous g := by
    unfold g edge spanR
    split_ifs <;> apply Continuous.sub <;> apply hf.comp <;>
      apply continuous_point <;> fun_prop
  rw [← rect_integral hg (show -R ≤ R by linarith) 0 L, ← integral_indicator
    (show MeasurableSet (rect (-R) R 0 L) from measurableSet_Ioo.prod measurableSet_Ioo),
    ← unpack_volume.integral_comp unpack.measurableEmbedding, sliceFlux]
  apply integral_congr_ae
  filter_upwards with y
  have hq : (y 0)^2 < R^2 ↔ -R < y 0 ∧ y 0 < R := by
    rw [← abs_lt, ← sq_lt_sq₀ (abs_nonneg _) hR.le, sq_abs]
  change _ = (rect (-R) R 0 L).indicator g (y 0, y 1)
  simp [window, hj, upper, lower, line_edge j hj, indicator, rect, hq, and_comm, g, spanR]

def normal (R L : ℝ) (x : Space) : Coord :=
  if x 2 = 0 then axial (-1) else if x 2 = L then axial 1 else ![x 0/R, x 1/R, 0]

def wallIntegrand (R : ℝ) (j : Fin 3) (f : Space → ℝ) (p : ℝ × ℝ) :=
  f (side R p.2 p.1) * ![cos p.1, sin p.1, (0:ℝ)] j

theorem continuous_wall (R : ℝ) (j : Fin 3) {f : Space → ℝ} (hf : Continuous f) :
    Continuous (wallIntegrand R j f) := by
  unfold wallIntegrand side
  apply Continuous.mul
  · apply hf.comp
    apply continuous_point <;> fun_prop
  · fin_cases j <;> simp <;> fun_prop

theorem side_projection (hR : 0 < R) (L : ℝ) (j : Fin 3) (hj : j ≠ 2)
    {f : Space → ℝ} (hf : Continuous f) :
    R * (∫ p in rect 0 (2*π) 0 L, wallIntegrand R j f p) = sliceFlux R L j f := by
  rw [slice_horizontal hR L j hj hf, rect_integral (continuous_wall R j hf) (by positivity),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← intervalIntegral.integral_const_mul]
  have hg : Continuous (Function.uncurry (fun x y => f (point x y z))) :=
    hf.comp (continuous_point continuous_fst continuous_snd continuous_const)
  fin_cases j
  · simp [edge]
    rw [← circle_cos hR _ hg, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp [wallIntegrand, side]
    ring
  · simp [edge]
    rw [← circle_sin hR _ hg, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp [wallIntegrand, side]
    ring
  · contradiction

end Nematic.Escape
