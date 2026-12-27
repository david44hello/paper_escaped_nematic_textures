-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.PhysicalScaleEnergy

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix ContDiff
namespace Nematic.PhysicalScale

open Global

variable {d : Director} {a : ℝ} {K : Set Space}

/-- Dilating a compact perturbation shrinks its exceptional set by the
reciprocal factor. The assertion concerns arbitrary a.e. representatives. -/
theorem compact_dilate {v : Coord} (hK : IsCompact K)
    (hv : ∀ᵐ x, x ∉ K → d.n x = v) (ha : 0 < a) :
    IsCompact ((fun y => a⁻¹ • y) '' K) ∧
      ∀ᵐ x, x ∉ (fun y => a⁻¹ • y) '' K → (dilate d a).n x = v := by
  refine ⟨hK.image (by fun_prop), ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume ha.ne').ae hv] with x hx h
  exact hx fun hy => h ⟨a • x, hy, inv_smul_smul₀ ha.ne' x⟩

/-- Once the perturbation is inside the unit ball, the whole-space
weak equation is exactly the zero-extension boundary condition. -/
theorem anchored_ball (hd : Sobolev d (axial 1)) (hK : IsCompact K)
    (hv : ∀ᵐ x, x ∉ K → d.n x = axial 1) (hi : K ⊆ Box.ball) :
    Box.Anchored Box.ball d := by
  have hz := hd.gradient_zero hK hv
  let : IsFiniteMeasure (volume.restrict Box.ball) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  intro i
  refine ⟨(homogeneous_of_sobolev hd).local_memLp i, fun j => (hd.grad i j).restrict _,
    fun φ hφ hs j => ?_⟩
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  · exact hd.weak i j φ hφ hs
  · filter_upwards [hv, hz] with x hx hx' h
    have ho : x ∉ K := mt (@hi x) h
    simp [hx ho, hx' ho]

/-- Cancellation on all of space follows by fitting the perturbation into
the unit ball, applying the proved mixed-derivative identity there, and
undoing the dilation. No trace or regularity theorem is assumed. -/
theorem null_zero_of_compact (hd : Sobolev d (axial 1)) (hK : IsCompact K)
    (hv : ∀ᵐ x, x ∉ K → d.n x = axial 1) :
    (∫ x, nullTerm (d.G x)) = 0 := by
  obtain ⟨R, hR, hi⟩ := hK.isBounded.subset_ball_lt 0 0
  obtain ⟨hL, hw⟩ := compact_dilate hK hv hR
  have hsub : (fun y => R⁻¹ • y) '' K ⊆ Box.ball := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' := hi hy
    rw [Metric.mem_ball, dist_zero_right] at hy'
    rw [Box.ball, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), inv_mul_lt_iff₀ hR, mul_one]
    exact hy'
  have hd' := sobolev_dilate hd hR
  have hz := hd'.gradient_zero hL hw
  have hn := (Box.null_zero (anchored_ball hd' hL hw hsub)).2
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero, null_dilate d hR] at hn
  · exact (mul_eq_zero.mp hn).resolve_left (by positivity)
  · filter_upwards [hz] with x hx h
    simp [hx (mt (@hsub x) h), nullTerm]

/-- Both lower order terms are automatically integrable on a compact
perturbation, even for arbitrary values of their coefficients. -/
theorem decay_of_compact (hd : Homogeneous d) (hK : IsCompact K)
    (hv : ∀ᵐ x, x ∉ K → d.n x = axial 1) (t q₀ χ H : ℝ) : Decay d t q₀ χ H := by
  have hs := hd.sobolev_of_compact hK hv
  have hz := hs.gradient_zero hK hv
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  refine ⟨?_, ?_, null_zero_of_compact hs hK hv⟩
  · have ht := (hd.twist_memLp.restrict K).integrable (by norm_num)
    apply ((integrable_indicator_iff hK.measurableSet).mpr (ht.const_mul (t*q₀))).congr
    filter_upwards [hz] with x hx
    by_cases hxK : x ∈ K
    · exact indicator_of_mem hxK _
    · rw [indicator_of_notMem hxK]
      simp [chiral, twist, hx hxK, curl, dotProduct, Fin.sum_univ_three]
  · have hn : MemLp (fun x => d.n x 2) 2 (volume.restrict K) :=
      hd.local_memLp 2
    have hf : IntegrableOn (aligning d χ H) K :=
      ((integrable_const (1 : ℝ)).sub hn.integrable_sq).const_mul _
    apply ((integrable_indicator_iff hK.measurableSet).mpr hf).congr
    filter_upwards [hv] with x hx
    by_cases hxK : x ∈ K
    · exact indicator_of_mem hxK _
    · simp [indicator_of_notMem hxK, aligning, hx hxK, axial]

end Nematic.PhysicalScale
