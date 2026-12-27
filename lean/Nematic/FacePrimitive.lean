-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.WallLaw

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder

theorem shift_odd (m k u : ℝ) : shift m k (-u) = -shift m k u := by
  simp [shift, neg_mul, weight_even]

theorem shift_cont (m k : ℝ) (hm : 0 < m) (hk : 0 < k) :
    ContinuousOn (shift m k) (Icc (-1:ℝ) 1) := by
  let C := fun x : ℝ => max (-1:ℝ) (min 1 x)
  have hc : Continuous C := by unfold C; fun_prop
  let F := fun u s : ℝ => s^2 / weightW m k (C (u*s))
  have hf : Continuous (Function.uncurry F) := by
    refine (continuous_snd.pow 2).div
      ((weight_continuous m k).comp (hc.comp (continuous_fst.mul continuous_snd))) ?_
    intro p
    exact (weight_positive hm hk ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩).ne'
  have hi : Continuous (fun u => ∫ s in (0:ℝ)..1, F u s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1
  refine (((continuous_const (y := 2*m*(m-k))).mul continuous_id).mul hi).continuousOn.congr ?_
  intro u hu
  change shift m k u = 2*m*(m-k)*u * ∫ s in (0:ℝ)..1, F u s
  unfold shift
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le zero_le_one] at hs
  have h1 : -1 ≤ u*s := by nlinarith [hu.1, hs.1, hs.2]
  have h2 : u*s ≤ 1 := by nlinarith [hu.2, hs.1, hs.2]
  simp [F,C,min_eq_right h2,max_eq_right h1]

/-- Differentiating u times the shift avoids differentiating a singular quotient
at the equator. The value of the shift there is zero. -/
theorem weighted_shift_deriv (m k u : ℝ) (hm : 0 < m) (hk : 0 < k) (hu : u^2 ≤ 1) :
    HasDerivAt (fun x => x * shift m k x)
      (2*(m*(m-k)*u / weightW m k u) - shift m k u) u := by
  by_cases hz : u = 0
  · subst u
    have h0 : shift m k 0 = 0 := by simp [shift]
    simp only [mul_zero, zero_div, h0, sub_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have hc : ContinuousAt (shift m k) 0 :=
      (shift_cont m k hm hk).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    have ht := hc.tendsto
    rw [h0] at ht
    apply (ht.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv' : v ≠ 0 := hv
    simp [slope_def_field, hv']
  · let g := fun t : ℝ => t^2 / weightW m k t
    have hw : weightW m k u ≠ 0 := (Real.sqrt_pos.mpr
      (weightW_arg_pos m k u hm hk hu)).ne'
    have hi : HasDerivAt (fun z => ∫ t in (0:ℝ)..z, g t) (g u) u :=
      intervalIntegral.integral_hasDerivAt_right
        (continuousOn_sq_div_weightW hm hk hu).intervalIntegrable
        (by apply StronglyMeasurable.stronglyMeasurableAtFilter
            exact ((continuous_pow 2).measurable.div (weight_continuous m k).measurable).stronglyMeasurable)
        ((continuousAt_id.pow 2).div (weight_continuous m k).continuousAt hw)
    have h2 : HasDerivAt (fun t => t^2*shift m k t) (2*m*(m-k)*g u) u := by
      simp_rw [u_sq_mul_shift_eq]
      exact hi.const_mul _
    have heq : (fun t => t * shift m k t) = fun t => t^2*shift m k t / t := by
      ext t
      by_cases ht : t = 0
      · simp [ht]
      field_simp
    rw [heq]
    refine (h2.div (hasDerivAt_id' u) hz).congr_deriv ?_
    dsimp [g]
    field_simp
    <;> ring

def facePotential (m k q ε u : ℝ) := 2*density m k q ε u - u * boundaryCoeff m k q ε u

theorem density_deriv (m k q ε u : ℝ) (hm : 0 < m) (hk : 0 < k)
    (he : ε = 1 ∨ ε = -1) (hu : u^2 ≤ 1) :
    HasDerivAt (density m k q ε) (transverseCoeff m k q (ε*u)) u := by
  have h := ((hasDerivAt_weightW hm hk hu).const_mul ε).add
    ((hasDerivAt_id' u).const_mul (m-q))
  refine h.congr_deriv ?_
  unfold transverseCoeff
  rcases he with rfl|rfl <;> simp only [one_mul, neg_one_mul, weight_even] <;> ring

theorem face_deriv (m k q ε u : ℝ) (hm : 0 < m) (hk : 0 < k)
    (he : ε = 1 ∨ ε= -1) (hu : u^2 ≤ 1) :
    HasDerivAt (facePotential m k q ε) (boundaryCoeff m k q ε u) u := by
  have hw := weighted_shift_deriv m k u hm hk hu
  have h := ((density_deriv m k q ε u hm hk he hu).const_mul 2).sub
    (((hasDerivAt_id' u).const_mul (m-q)).add (hw.const_mul ε))
  have eq : facePotential m k q ε = fun x =>
      2*density m k q ε x - ((m-q)*x + ε*(x*shift m k x)) := by
    ext
    unfold facePotential boundaryCoeff
    ring
  rw [eq]
  refine h.congr_deriv ?_
  unfold boundaryCoeff transverseCoeff
  rcases he with rfl|rfl <;> simp only [one_mul, neg_one_mul, weight_even] <;> ring

end Cylinder

end Nematic
