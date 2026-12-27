-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Global
public import Nematic.Soliton

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix ContDiff
namespace Nematic.PhysicalScale

open Global

@[simp] theorem dilate_n (d : Director) (a : ℝ) (x : Space) :
    (dilate d a).n x = d.n (a • x) := rfl

@[simp] theorem dilate_one (d : Director) : dilate d 1 = d := by
  simp [dilate, scaleJet]

theorem scaleJet_matrix (a : ℝ) (J : Jet) : (scaleJet a J).matrix = a • J.matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Jet.matrix, scaleJet]

theorem dilate_G (d : Director) (a : ℝ) (x : Space) :
    (dilate d a).G x = a • d.G (a • x) := by
  simp only [Director.G, Frame.lab, dilate, scaleJet_matrix, Matrix.mul_smul, Matrix.smul_mul]

variable {d : Director} {v : Coord} {a : ℝ}

/-- The pushforward of volume only introduces a finite scalar factor. -/
theorem memLp_scale {f : Space → ℝ} {p : ENNReal} (hf : MemLp f p) (ha : 0 < a) :
    MemLp (fun x => f (a • x)) p := by
  have hp : MemLp f p (Measure.map (fun x : Space => a • x) volume) := by
    rw [Measure.map_addHaar_smul _ ha.ne']
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hp.comp_of_map (measurable_const_smul a).aemeasurable

/-- Test the original weak equation with y ↦ φ (a⁻¹ • y).
The Jacobian multiplies the entire zero integral and the chain rule
leaves one factor of a on the weak partial. -/
theorem weakPartial_scale {f g : Space → ℝ} {j : Fin 3}
    (hw : WeakPartial f g j) (ha : 0 < a) :
    WeakPartial (fun x => f (a • x)) (fun x => a * g (a • x)) j := by
  intro φ hφ hs
  let ψ := fun y : Space => φ (a⁻¹ • y)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (show ContDiff ℝ ∞ (fun y : Space => a⁻¹ • y) by fun_prop)
  have hk : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hs.isCompact.image (show Continuous (fun x : Space => a • x) by fun_prop))
    intro y hy
    exact ⟨a⁻¹ • y, subset_tsupport φ hy, smul_inv_smul₀ ha.ne' y⟩
  have he (y : Space) :
      fderiv ℝ ψ y (axisVector j) = a⁻¹ * fderiv ℝ φ (a⁻¹ • y) (axisVector j) := by
    have h := ((hφ.differentiable (by simp) (a⁻¹ • y)).hasFDerivAt).comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul a⁻¹)
    change fderiv ℝ (φ ∘ (fun z : Space => a⁻¹ • z)) y (axisVector j) = _
    rw [h.fderiv]
    simp
  let I := fun y => f y * fderiv ℝ ψ y (axisVector j) + g y * ψ y
  have hz : (∫ y, I y) = 0 := hw ψ hψ hk
  calc
    _ = ∫ x : Space, a * I (a • x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [I, he, ψ, inv_smul_smul₀ ha.ne']
      field_simp
    _ = 0 := by
      rw [integral_const_mul, Measure.integral_comp_smul, hz, smul_zero, mul_zero]

theorem grad_scale (hg : ∀ i j, MemLp (fun x => d.G x i j) 2) (ha : 0 < a)
    (i j : Fin 3) : MemLp (fun x => (dilate d a).G x i j) 2 := by
  simp only [dilate_G, Matrix.smul_apply, smul_eq_mul]
  exact (memLp_scale (hg i j) ha).const_mul a

theorem sobolev_dilate (hd : Sobolev d v) (ha : 0 < a) :
    Sobolev (dilate d a) v := by
  refine ⟨fun i => memLp_scale (hd.value i) ha, grad_scale hd.grad ha, fun i j => ?_⟩
  simp only [dilate_n, dilate_G, Matrix.smul_apply, smul_eq_mul]
  exact weakPartial_scale (hd.weak i j) ha

theorem Homogeneous.dilate (hd : Homogeneous d) (ha : 0 < a) :
    Homogeneous (PhysicalScale.dilate d a) := by
  refine ⟨fun i => (hd.value i).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul volume ha.ne'), grad_scale hd.grad ha, fun i j => ?_⟩
  simp only [dilate_n, dilate_G, Matrix.smul_apply, smul_eq_mul]
  exact weakPartial_scale (hd.weak i j) ha

theorem coord_bound (d : Director) (i : Fin 3) (x : Space) : ‖d.n x i‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact Pullback.component_le (d.frame x).unit i

theorem Homogeneous.local_memLp (hd : Homogeneous d) (i : Fin 3)
    {U : Set Space} [IsFiniteMeasure (volume.restrict U)] :
    MemLp (fun x => d.n x i) 2 (volume.restrict U) :=
  MemLp.of_bound (hd.value i).restrict 1 (Eventually.of_forall (coord_bound d i))

theorem Homogeneous.grad_integrable (hd : Homogeneous d) :
    Integrable (fun x => (d.jet x).grad) := by
  have hg : Integrable (fun x => frob (d.G x)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hd.grad i j).integrable_sq
  simpa only [Director.G, Frame.lab_grad] using hg

/-- Subtracting a constant changes neither the weak equation nor its
integrability. All products with test functions below are in L¹. -/
theorem weak_iff_shift (i j : Fin 3) (c : ℝ)
    (hn : AEStronglyMeasurable (fun x => d.n x i) volume)
    (hg : MemLp (fun x => d.G x i j) 2) :
    WeakPartial (fun x => d.n x i) (fun x => d.G x i j) j ↔
    WeakPartial (fun x => d.n x i - c) (fun x => d.G x i j) j := by
  unfold WeakPartial
  refine forall_congr' fun φ => forall_congr' fun hφ => forall_congr' fun hs => ?_
  let δ := fun x => fderiv ℝ φ x (axisVector j)
  have hδ : Integrable δ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ (axisVector j))
  have hc : (∫ x, c * δ x) = 0 := by
    have h : (∫ x, c * δ x) = - ∫ x, (0 : ℝ) * φ x :=
      integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
        (B := ContinuousLinearMap.mul ℝ ℝ) (v := axisVector j) (f := fun _ => c)
        (f' := fun _ => 0) (g := φ) (g' := δ)
        (by simp) (hδ.const_mul c) ((hφ.continuous.integrable_of_hasCompactSupport hs).const_mul c)
        (fun _ _ => hasDerivAt_const _ _)
        (fun x _ => ((hφ.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt _)
    simpa using h
  have hi : Integrable (fun x => d.n x i * δ x + d.G x i j * φ x) :=
    (hδ.bdd_mul hn (Eventually.of_forall (coord_bound d i))).add
      (hg.integrable_mul (show MemLp φ 2 from hφ.continuous.memLp_of_hasCompactSupport hs))
  have he (x : Space) : (d.n x i - c) * fderiv ℝ φ x (axisVector j) + d.G x i j * φ x =
      (d.n x i * δ x + d.G x i j * φ x) - c * δ x := by unfold δ; ring
  simp only [he, integral_sub hi (hδ.const_mul c), hc, sub_zero, δ]

theorem homogeneous_of_sobolev (hd : Sobolev d v) : Homogeneous d := by
  have hn (i : Fin 3) : AEStronglyMeasurable (fun x => d.n x i) volume := by
    refine ((hd.value i).aestronglyMeasurable.add
      (aestronglyMeasurable_const (b := v i))).congr ?_
    filter_upwards with x
    exact sub_add_cancel _ _
  exact ⟨hn, hd.grad, fun i j =>
    (weak_iff_shift i j (v i) (hn i) (hd.grad i j)).mpr (hd.weak i j)⟩

/-- An almost-everywhere compact perturbation automatically has the
global L² shift used in Global.Sobolev. -/
theorem Homogeneous.sobolev_of_compact (hd : Homogeneous d) {K : Set Space}
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v) : Sobolev d v := by
  refine ⟨fun i => ?_, hd.grad, fun i j =>
    (weak_iff_shift i j (v i) (hd.value i) (hd.grad i j)).mp (hd.weak i j)⟩
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hvK : MemLp (fun x => d.n x i - v i) 2 (volume.restrict K) :=
    (hd.local_memLp i).sub (memLp_const _)
  apply ((memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hvK).ae_eq
  filter_upwards [hv] with x hx
  by_cases hxK : x ∈ K
  · exact indicator_of_mem hxK _
  · rw [indicator_of_notMem hxK, hx hxK, sub_self]

end Nematic.PhysicalScale
