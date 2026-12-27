-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapeProjection
public import Nematic.RelativeDegreeVolume

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.Escape

variable {m b R L : ℝ} {twist : Bool} {u : ℝ → ℝ}

open Real RelativeDegree
open scoped Pointwise

/-- Counterclockwise rotation of a transverse plane. -/
def rot (t : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  let T : Plane →ₗᵢ[ℝ] Plane := {
    toFun := fun y => !₂[cos t*y 0-sin t*y 1, sin t*y 0+cos t*y 1]
    map_add' := by intro x y; ext i; fin_cases i <;> simp <;> ring
    map_smul' := by intro c y; ext i; fin_cases i <;> simp <;> ring
    norm_map' := by
      intro y
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_succ]
      linear_combination (y 0^2+y 1^2) * sin_sq_add_cos_sq t }
  T.toLinearIsometryEquiv rfl

def rotateCircle (e : Plane ≃ₗᵢ[ℝ] Plane) (p : RelativeDegree.Circle) : RelativeDegree.Circle :=
  ⟨e p.val, mem_sphere_zero_iff_norm.mpr ((e.norm_map _).trans
    (mem_sphere_zero_iff_norm.mp p.property))⟩

/-- The cone definition of the circle measure is rotation invariant. -/
theorem rotate_arc (e : Plane ≃ₗᵢ[ℝ] Plane) :
    MeasurePreserving (rotateCircle e) arc arc := by
  have hc : Continuous (rotateCircle e) :=
    (e.continuous.comp continuous_subtypeVal).subtype_mk _
  refine ⟨hc.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hc.measurable hs, Measure.toSphere_apply' _ (hc.measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  rw [← e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding
    (Ioo (0 : ℝ) 1 • (Subtype.val '' s))]
  congr 1
  ext v
  constructor
  · rintro ⟨r, hr, _, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨rotateCircle e p, hp, rfl⟩, (map_smul e r p.val).symm⟩
  · intro h
    change e v ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' s) at h
    rcases h with ⟨r, hr, _, ⟨p, hp, rfl⟩, he⟩
    have hinv : rotateCircle e (rotateCircle e.symm p) = p := Subtype.ext (e.apply_symm_apply _)
    refine ⟨r, hr, _, ⟨rotateCircle e.symm p,
      show rotateCircle e (rotateCircle e.symm p) ∈ s by rwa [hinv], rfl⟩, ?_⟩
    apply e.injective
    change e (r • e.symm p.val) = e v
    rw [map_smul, e.apply_symm_apply]
    exact he

def unitCircle (t : ℝ) : Plane := !₂[cos t, sin t]

theorem circle_param (p : RelativeDegree.Circle) : ∃ s, p.val = unitCircle s := by
  have hn := EuclideanSpace.real_norm_sq_eq p.val
  rw [mem_sphere_zero_iff_norm.mp p.property] at hn
  simp [Fin.sum_univ_succ] at hn
  have h1 : -1 ≤ p.val 0 := by nlinarith [sq_nonneg (p.val 1)]
  have h2 : p.val 0 ≤ 1 := by nlinarith [sq_nonneg (p.val 1)]
  have he : 1 - (p.val 0)^2 = (p.val 1)^2 := by linarith
  rcases le_total 0 (p.val 1) with h | h
  · refine ⟨arccos (p.val 0), ?_⟩
    ext i
    fin_cases i <;> simp [unitCircle, cos_arccos h1 h2, sin_arccos, he, sqrt_sq h]
  · refine ⟨-arccos (p.val 0), ?_⟩
    ext i
    fin_cases i <;> simp [unitCircle, cos_arccos h1 h2, sin_arccos, he, sqrt_sq_eq_abs,
      abs_of_nonpos h]

private theorem orbit_integral (g : Plane → ℝ) (p : RelativeDegree.Circle) :
    (∫ t in Ioo 0 (2*π), g (rot t p.val)) = ∫ t in Ioo 0 (2*π), g (unitCircle t) := by
  obtain ⟨s, hs⟩ := circle_param p
  have he : (fun t => g (rot t p.val)) = fun t => g (unitCircle (t+s)) := by
    ext t
    rw [hs]
    congr 1
    ext i
    fin_cases i <;> simp [rot, unitCircle, sin_add, cos_add]
  have hp : Function.Periodic (fun t => g (unitCircle t)) (2*π) :=
    fun t => by simp [unitCircle]
  have h := hp.intervalIntegral_add_eq s 0
  rw [zero_add] at h
  rw [he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity)]
  change (∫ t in (0:ℝ)..2*π, (fun a => g (unitCircle a)) (t+s)) = _
  rw [intervalIntegral.integral_comp_add_right (fun a => g (unitCircle a)), zero_add,
    add_comm (2*π) s]
  exact h

/-- Identify the project's cone measure on the circle with angular integration
by averaging rotations in both orders. -/
theorem arc_integral {g : Plane → ℝ} (hg : Continuous g) :
    (∫ p : RelativeDegree.Circle, g p.val ∂arc) = ∫ t in Ioo 0 (2*π), g (unitCircle t) := by
  let J := Ioo 0 (2*π)
  let F := fun p : ℝ × RelativeDegree.Circle => g (rot p.1 p.2.val)
  have hf : Continuous F := by
    apply hg.comp
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (f := fun p : ℝ × RelativeDegree.Circle => ![cos p.1*p.2.val 0-sin p.1*p.2.val 1,
        sin p.1*p.2.val 0+cos p.1*p.2.val 1]) ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hi : Integrable F ((volume.restrict J).prod arc) := by
    rw [← Measure.restrict_univ (μ := arc), Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_univ)).mono_set (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have h := (integral_prod F hi).symm.trans (integral_prod_symm F hi)
  have h1 (t : ℝ) : (∫ p, F (t,p) ∂arc) = ∫ p : RelativeDegree.Circle, g p.val ∂arc := by
    have hc := hg.comp (continuous_subtypeVal (p := fun x : Plane => x ∈ Metric.sphere 0 1))
    have hr := rotate_arc (rot t)
    exact (integral_map hr.measurable.aemeasurable hc.aestronglyMeasurable).symm.trans
      (by rw [hr.map_eq]; rfl)
  have h2 (p : RelativeDegree.Circle) : (∫ t in J, F (t,p)) = ∫ t in J, g (unitCircle t) :=
    orbit_integral g p
  simp_rw [h1, h2] at h
  rw [integral_const, integral_const, arc_univ, smul_eq_mul, smul_eq_mul] at h
  have hv : (volume.restrict J).real univ = 2 * π := by
    simp [Measure.real, J, volume_Ioo, Real.pi_pos.le]
  rw [hv] at h
  exact mul_left_cancel₀ (by positivity : 2 * π ≠ 0) h

end Nematic.Escape
