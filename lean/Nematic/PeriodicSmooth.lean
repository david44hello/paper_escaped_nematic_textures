-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SmoothDensity

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.Cylinder
open RelativeDegree SurfaceTrace

/-! Translate the upper half onto the lower one. Blend each smooth function
with its translate so both end restrictions are exactly the middle slice. -/

variable {R L : ℝ} {u v w : ℕ → Space → ℝ} {f g : Space → ℝ}

private def shift (t : ℝ) (f : Space → ℝ) (x : Space) := f (x + t • zAxis)

private theorem shift_measure (R : ℝ) {t : ℝ} (ht : t ∈ Icc 0 L) :
    (body R L).μ.map (· + t • zAxis) ≤ (body R (L + L)).μ := by
  have he : MeasurableEmbedding (fun x : Space => x + t • zAxis) :=
    (Homeomorph.addRight (t • zAxis)).measurableEmbedding
  have hs : (body R L).region ⊆ (· + t • zAxis) ⁻¹' (body R (L + L)).region := by
    intro x hx
    have hz : x 2 ∈ Ioo 0 L := hx.1
    change (x + t • zAxis) 2 ∈ Ioo 0 (L + L) ∧
      (!₂[(x + t • zAxis) 0, (x + t • zAxis) 1] : Plane) ∈ disk R
    simpa [zAxis] using
      And.intro (show x 2 + t ∈ Ioo 0 (L + L) from
        ⟨add_pos_of_pos_of_nonneg hz.1 ht.1, add_lt_add_of_lt_of_le hz.2 ht.2⟩) hx.2
  unfold Body.μ
  have h := Measure.map_mono_of_aemeasurable
    (Measure.restrict_mono hs (le_refl (volume : Measure Space))) he.measurable.aemeasurable
  rwa [← he.restrict_map, (measurePreserving_add_right volume (t • zAxis)).map_eq] at h

private theorem limit_shift (hu : L2Limit (body R (L + L)).μ u f)
    (hg : MemLp g 2 (body R L).μ) {t : ℝ} (ht : t ∈ Icc 0 L)
    (heq : shift t f =ᵐ[(body R L).μ] g) :
    L2Limit (body R L).μ (fun n => shift t (u n)) g := by
  have he : MeasurableEmbedding (fun x : Space => x + t • zAxis) :=
    (Homeomorph.addRight (t • zAxis)).measurableEmbedding
  refine ⟨hg, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu.2
    (fun _ => zero_le) ?_⟩
  intro n
  refine le_trans (le_of_eq ?_) (eLpNorm_mono_measure _ (shift_measure R ht))
  rw [he.eLpNorm_map_measure]
  apply eLpNorm_congr_ae
  filter_upwards [heq] with x hx
  exact congrArg (shift t (u n) x - ·) hx.symm

private theorem limit_halves (hl : 0 < L) (hu : L2Limit (body R (L + L)).μ u f)
    (hg : MemLp g 2 (body R L).μ)
    (h0 : f =ᵐ[(body R L).μ] g) (h1 : shift L f =ᵐ[(body R L).μ] g) :
    L2Limit (body R L).μ u g ∧
    L2Limit (body R L).μ (fun n => shift L (u n)) g := by
  refine ⟨?_, limit_shift hu hg (right_mem_Icc.mpr hl.le) h1⟩
  have hz (F : Space → ℝ) : shift 0 F = F := by funext x; simp [shift]
  have he : shift 0 f =ᵐ[(body R L).μ] g := by rwa [hz]
  simpa only [hz] using limit_shift hu hg (left_mem_Icc.mpr hl.le) he

/-- A bounded multiple of the difference of two approximations to the
same function does not change the limit. -/
private theorem limit_adjust {μ : Measure Space} {p : Space → ℝ}
    (hu : L2Limit μ u f) (hp : MemLp p ⊤ μ) (hv : L2Limit μ v g) (hw : L2Limit μ w g) :
    L2Limit μ (fun n => u n + p * (v n - w n)) f := by
  have ht := ENNReal.Tendsto.const_mul (hv.2.add hw.2) (Or.inr hp.eLpNorm_ne_top)
  rw [add_zero, mul_zero] at ht
  have hs := hu.2.add ht
  rw [add_zero] at hs
  refine ⟨hu.1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => zero_le) ?_⟩
  intro n
  change eLpNorm (u n + p * (v n - w n) - f) 2 μ ≤ _
  rw [add_sub_right_comm, ← sub_sub_sub_cancel_right (v n) (w n) g]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl ?_)
  exact (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (φ := p)
    (f := (v n - g) - (w n - g)) 2 hp.aestronglyMeasurable).trans
    (mul_le_mul_of_nonneg_left (eLpNorm_sub_le (by norm_num)) zero_le)

private def weight (L : ℝ) : Space →L[ℝ] ℝ := L⁻¹ • EuclideanSpace.proj 2

private theorem weight_bound (R : ℝ) (hl : 0 < L) :
    MemLp (weight L) ⊤ (body R L).μ := by
  refine memLp_top_of_bound (weight L).continuous.aestronglyMeasurable 1 ?_
  rw [Body.μ, ae_restrict_iff (measurableSet_le (weight L).continuous.norm.measurable
    measurable_const)]
  filter_upwards with x hx
  have hz : x 2 ∈ Ioo 0 L := hx.1
  change ‖L⁻¹ * x 2‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.mpr hl) hz.1)]
  exact (inv_mul_le_iff₀ hl).mpr (by simpa using hz.2.le)

private def blend (L : ℝ) (f : Space → ℝ) : Space → ℝ :=
  shift L f + (weight L : Space → ℝ) * (f - shift L f)

private theorem test_shift (L : ℝ) (hf : Test f) : Test (shift L f) :=
  ⟨hf.smooth.comp (contDiff_id.add contDiff_const),
    hf.compact.comp_homeomorph (Homeomorph.addRight (L • zAxis))⟩

private theorem test_blend (L : ℝ) (hf : Test f) : Test (blend L f) := by
  have hs := test_shift L hf
  exact hs.add ⟨(weight L).contDiff.mul (hf.smooth.sub hs.smooth),
    (hf.compact.sub hs.compact).mul_left⟩

private theorem blend_ends (hl : 0 < L) (f : Space → ℝ) (y : Plane) :
    blend L f (embed (0,y)) = blend L f (embed (L,y)) := by
  have he : embed (0,y) + L • zAxis = embed (L,y) := by
    ext i
    fin_cases i <;> simp [embed, zAxis]
  have h0 : weight L (embed (0,y)) = 0 := mul_zero L⁻¹
  have hL : weight L (embed (L,y)) = 1 := inv_mul_cancel₀ hl.ne'
  simp only [blend, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, h0, hL, shift, he]
  ring

private theorem diff_blend (L : ℝ) (hf : Test f) (i : Fin 3) :
    diff i (blend L f) =
      shift L (diff i f) + (weight L : Space → ℝ) * (diff i f - shift L (diff i f)) +
      (fun _ => weight L (Global.axisVector i)) * (f - shift L f) := by
  funext x
  have hf' := hf.smooth.differentiable (by simp) x
  have hs := (test_shift L hf).smooth.differentiable (by simp) x
  have hp := (weight L).differentiableAt (x := x)
  simp only [blend, diff, fderiv_add hs (hp.mul (hf'.sub hs)), fderiv_mul hp (hf'.sub hs),
    fderiv_sub hf' hs, ContinuousLinearMap.fderiv]
  unfold shift
  simp [fderiv_comp_add_right, diff]
  ring

/-- Ordinary density on a doubled cylinder gives smooth approximations with
matching end values. The two copies agree in value and gradient almost
everywhere, so both corrections in the product rule tend to zero in L². -/
theorem smooth_double {R L : ℝ} {b a : Scalar} (hd : SmoothDensity)
    (hr : 0 < R) (hl : 0 < L) (hb : b.H1 (body R L)) (ha : a.H1 (body R (L + L)))
    (h0 : ∀ᵐ x ∂cyl R L, a.val x = b.val x ∧ a.g x = b.g x)
    (h1 : ∀ᵐ x ∂cyl R L, a.val (x + L • zAxis) = b.val x ∧ a.g (x + L • zAxis) = b.g x) :
    ∃ u : ℕ → Space → ℝ, (∀ n, Test (u n) ∧ ∀ y, u n (embed (0,y)) = u n (embed (L,y))) ∧
      ∀ i, L2Limit (cyl R L) (fun n => diff i (u n)) (fun x => b.g x i) := by
  obtain ⟨f, hf, hv, hg, -⟩ := hd R (L + L) hr (add_pos hl hl) a ha
  refine ⟨fun n => blend L (f n), fun n => ⟨test_blend L (hf n), blend_ends hl (f n)⟩, ?_⟩
  rw [← body_volume] at h0 h1 ⊢
  obtain ⟨hv0, hv1⟩ := limit_halves hl hv hb.1
    (h0.mono fun _ hx => hx.1) (h1.mono fun _ hx => hx.1)
  intro i
  obtain ⟨hg0, hg1⟩ := limit_halves hl (hg i) (hb.2.2.1 i)
    (h0.mono fun _ hx => congrFun hx.2 i) (h1.mono fun _ hx => congrFun hx.2 i)
  simp_rw [fun n => diff_blend L (hf n) i]
  exact limit_adjust (limit_adjust hg1 (weight_bound R hl) hg0 hg1)
    (memLp_top_const (weight L (Global.axisVector i))) hv0 hv1

end Nematic.Cylinder
