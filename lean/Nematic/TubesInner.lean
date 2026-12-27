-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesMeasure
public import Nematic.TubesCut

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

variable {L δ η : ℝ} (S : Taper L δ)

def axialSlope (w f : ℝ → ℝ) (z r : ℝ) :=
  -(r/w z)*deriv w z*(deriv f (r/w z)/w z)

def innerJet (β : ℝ) (w f : ℝ → ℝ) (z r : ℝ) :=
  cylJet β (f (r/w z)) (deriv f (r/w z)/w z) ((Real.sin (f (r/w z))/(r/w z))/w z)
    (axialSlope w f z r)

def innerEnergy (s t k q β : ℝ) (w f : ℝ → ℝ) (z r : ℝ) :=
  (innerJet β w f z r).energy s t k q

lemma inner_grad (β : ℝ) (w f : ℝ → ℝ) (z r : ℝ) :
    (innerJet β w f z r).grad =
    rescale w (radialGrad f) z r + (axialSlope w f z r)^2 := by
  rw [innerJet, cyl_grad, rescale, radialGrad, add_div, div_pow, div_pow]

lemma inner_middle (s t k q β : ℝ) (f : ℝ → ℝ) (hd : 0 < δ) (he : 0 < η)
    {z : ℝ} (hz : z ∈ Ioo 0 L) (hm : z ∈ Icc δ (L-δ)) (r : ℝ) :
    axialSlope (scale S η) f z r = 0 ∧
    innerEnergy s t k q β (scale S η) f z r =
      rescale (scale S η) (radialEnergy s t k q β f) z r := by
  have h : axialSlope (scale S η) f z r = 0 := by
    simp [axialSlope, scale_deriv, (S.middle _ hm).2]
  refine ⟨h, ?_⟩
  have hw := scale_pos S hd he hz
  rw [innerEnergy, innerJet, h, rescale, eq_div_iff (by positivity), mul_comm]
  exact cyl_scale _ _ _ _ _ _ _ _ _ hw.ne'

variable (P : Profile) (C : Cutoff)

theorem axial_bound (hd : 0 < δ) (he : 0 < η)
    {z : ℝ} (hz : z ∈ Ioo 0 L) (r : ℝ) (hr : 0 ≤ r) :
    (axialSlope (scale S η) (cut P C η) z r)^2 ≤
      δ^2 * rescale (scale S η) (radialGrad (cut P C η)) z r := by
  let x := r / scale S η z
  have hw := scale_pos S hd he hz
  have hx : 0 ≤ x := div_nonneg hr hw.le
  unfold axialSlope rescale
  by_cases hh : 1/2 < η*x
  · have hz' : deriv (cut P C η) (r/scale S η z) = 0 := cut_outside P C hh
    rw [hz']
    have hn := radialGrad_nn (cut P C η) (r / scale S η z)
    simp only [zero_div, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  have h1 : |-x * deriv (scale S η) z| ≤ δ := by
    rw [scale_deriv, abs_mul, abs_neg, abs_of_nonneg hx, abs_mul,
      abs_of_pos (by positivity : 0 < η*δ^2)]
    calc
      _ ≤ x * (η*δ^2*(2/δ)) := by gcongr; exact S.slope _ hz
      _ = (2*η*x)*δ := by field_simp
      _ ≤ δ := by nlinarith [mul_le_mul_of_nonneg_right (not_lt.mp hh) hd.le]
  rw [mul_pow, div_pow]
  apply mul_le_mul (sq_le_sq.mpr (h1.trans (le_abs_self _))) _ (by positivity) (by positivity)
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

lemma rescale_nn (w f : ℝ → ℝ) (z r : ℝ) : 0 ≤ rescale w (radialGrad f) z r :=
  div_nonneg (radialGrad_nn _ _) (sq_nonneg _)

/-- Integrate a pointwise error supported at the two ends. -/
lemma tip_bound (H : PolarFormula) (hd : 0 < δ) (hl : 2*δ < L)
    (he : 0 < η) (he' : η < 1/8) (F : ℝ → ℝ → ℝ)
    (hm : Measurable (slab 0 L F)) (D : ℝ)
    (hb : ∀ z ∈ Ioo 0 L, ∀ r, 0 ≤ r → |F z r| ≤
      D * rescale (scale S η) (radialGrad (cut P C η)) z r)
    (hz : ∀ z ∈ Ioo 0 L, z ∈ Icc δ (L-δ) → ∀ r, F z r = 0) :
    Integrable (slab 0 L F) ∧
    |∫ x, slab 0 L F x| ≤ D*(2*δ)*plane (radialGrad (cut P C η)) := by
  have hi := (cut_grad P C he he').1
  have hmg := grad_meas (cut_smooth P C η).continuous.measurable
  have hr := scale_smooth S η
  obtain ⟨i1,e1⟩ := rescale_integral H hd.le hr
    (fun z hz => scale_pos S hd he ⟨hz.1, by linarith [hz.2]⟩) hmg hi
  obtain ⟨i2,e2⟩ := rescale_integral H (show L-δ ≤ L by linarith) hr
    (fun z hz => scale_pos S hd he ⟨by linarith [hz.1], hz.2⟩) hmg hi
  let g := rescale (scale S η) (radialGrad (cut P C η))
  let G := fun x => D*(slab 0 δ g x + slab (L-δ) L g x)
  have ig : Integrable G := (i1.add i2).const_mul D
  have hdom : ∀ x, ‖slab 0 L F x‖ ≤ G x := by
    intro x
    have b := hb (height x)
    have z := hz (height x)
    rw [Real.norm_eq_abs]
    unfold G slab g
    split_ifs with h h1 h2 h3 h4 h5 h6
    all_goals simp only [mem_Ioo] at *
    all_goals first
      | solve | exfalso; grind
      | solve | simp
      | solve | simpa using b h (radius x) (radius_nn x)
      | solve | rw [z h ⟨by grind, by grind⟩]; simp
  have ii := ig.mono' hm.aestronglyMeasurable (Eventually.of_forall hdom)
  refine ⟨ii, ?_⟩
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono ii.norm ig hdom).trans
  unfold G g
  rw [integral_const_mul, integral_add i1 i2, e1, e2]
  exact le_of_eq (by ring)

lemma slab_meas {a b : ℝ} {F : ℝ → ℝ → ℝ}
    (h : Measurable (fun x => F (height x) (radius x))) :
    Measurable (slab a b F) :=
  h.ite (measurableSet_Ioo.preimage height_cont.measurable) measurable_const

lemma slope_meas {w f : ℝ → ℝ} (hw : Measurable w) :
    Measurable (fun x => axialSlope w f (height x) (radius x)) := by
  have hx := height_cont.measurable
  have hr := radius_cont.measurable
  have hd := measurable_deriv w
  have hf := measurable_deriv f
  unfold axialSlope
  fun_prop

theorem longitudinal_integral (H : PolarFormula) (hd : 0 < δ) (hl : 2*δ < L)
    (he : 0 < η) (he' : η < 1/8) :
    let F := slab 0 L (fun z r => (axialSlope (scale S η) (cut P C η) z r)^2)
    Integrable F ∧ |∫ x, F x| ≤ 2*δ^3*plane (radialGrad (cut P C η)) := by
  dsimp only
  rw [show 2*δ^3 = δ^2*(2*δ) by ring]
  apply tip_bound S P C H hd hl he he'
  · exact slab_meas ((slope_meas (scale_smooth S η).continuous.measurable).pow_const _)
  · intro z hz r hr
    rw [abs_of_nonneg (sq_nonneg _)]
    exact axial_bound S P C hd he hz r hr
  · intro z _ hm r
    simp [axialSlope, scale_deriv, (S.middle _ hm).2]

lemma inner_meas (s t k q β : ℝ) {w f : ℝ → ℝ} (hw : Measurable w) (hf : Measurable f) :
    Measurable (fun x => innerEnergy s t k q β w f (height x) (radius x)) := by
  have hx := height_cont.measurable
  have hr := radius_cont.measurable
  have hd := measurable_deriv f
  have hv := slope_meas (f := f) hw
  simp only [innerEnergy, innerJet, cylJet, Jet.energy, Jet.det]
  fun_prop

/-- Physical volume integral of the actual tapered jets. Comparing against
the unshortened cylinder absorbs the missing 2δ into the end estimate. -/
theorem inner_integral (H : PolarFormula) (hd : 0 < δ) (hl : 2*δ < L)
    (he : 0 < η) (he' : η < 1/8) (s t k q β : ℝ) :
    let E := slab 0 L (innerEnergy s t k q β (scale S η) (cut P C η))
    Integrable E ∧
    |(∫ x, E x) - L*plane (radialEnergy s t k q β (cut P C η))| ≤
      (stiffness s t k q*(2+δ^2))*(2*δ)*plane (radialGrad (cut P C η)) := by
  let w := scale S η
  let f := cut P C η
  let R := radialEnergy s t k q β f
  let E := innerEnergy s t k q β w f
  let F := fun z r => E z r - rescale w R z r
  have h0 : 0 ≤ L := by linarith
  obtain ⟨iR,eR⟩ := rescale_integral H h0 (scale_smooth S η) (fun _ => scale_pos S hd he)
    (energy_meas _ _ _ _ _ (cut_smooth P C η).continuous.measurable)
    (cut_energy P C s t k q β he he').1
  have hw : Measurable w := (scale_smooth S η).continuous.measurable
  have hf : Measurable f := (cut_smooth P C η).continuous.measurable
  have hm : Measurable (slab 0 L F) := by
    apply slab_meas
    exact (inner_meas s t k q β hw hf).sub
      (((energy_meas s t k q β hf).comp (radius_cont.measurable.div
        (hw.comp height_cont.measurable))).div ((hw.comp height_cont.measurable).pow_const 2))
  have hb : ∀ z ∈ Ioo 0 L, ∀ r, 0 ≤ r → |F z r| ≤
      stiffness s t k q*(2+δ^2) * rescale w (radialGrad f) z r := by
    intro z hz r hr
    have hi : |E z r| ≤ stiffness s t k q *
        (rescale w (radialGrad f) z r + δ^2 * rescale w (radialGrad f) z r) := by
      apply (energy_abs _ _ _ _ (innerJet β w f z r)).trans
      rw [inner_grad]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (axial_bound S P C hd he hz r hr))
        (stiffness_nonneg ..)
    have hj : |rescale w R z r| ≤ stiffness s t k q * rescale w (radialGrad f) z r := by
      rw [rescale, abs_div, abs_of_nonneg (sq_nonneg (w z)), rescale, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (radial_bound ..) (sq_nonneg _)
    exact ((abs_sub ..).trans (add_le_add hi hj)).trans (le_of_eq (by ring))
  obtain ⟨iF,eF⟩ := tip_bound S P C H hd hl he he' F hm _ hb
    (fun z hz hm r => sub_eq_zero.mpr (inner_middle S s t k q β f hd he hz hm r).2)
  have heq : slab 0 L E = slab 0 L F + slab 0 L (rescale w R) := by
    funext x
    simp only [Pi.add_apply, slab, F]
    split <;> simp
  change Integrable (slab 0 L E) ∧ |(∫ x, slab 0 L E x) - L*plane R| ≤ _
  rw [heq]
  refine ⟨iF.add iR, ?_⟩
  change (∫ x, slab 0 L (rescale w R) x) = (L-0)*plane R at eR
  change Integrable (slab 0 L (rescale w R)) at iR
  simp only [Pi.add_apply]
  rw [integral_add iF iR, eR, sub_zero, add_sub_cancel_right]
  exact eF

end Nematic.Tubes
