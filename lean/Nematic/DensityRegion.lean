-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.DensityKernel
public import Nematic.ExtensionWeak

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder.Density
open RelativeDegree SurfaceTrace

variable {R L : ℝ}

def center (L : ℝ) := embed (L/2, 0)

theorem scale_range (m : ℕ) : 0 < scale m ∧ scale m ≤ 1 := by
  have h : 0 < rate m := by unfold rate; positivity
  have hu : rate m < 1 := by
    unfold rate
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  unfold scale
  constructor <;> linarith

private theorem norm_square (x : Space) : ‖x‖ ^ 2 = Extension.radius x ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Extension.radius_sq]

theorem cyl_bounded (hr : 0 < R) (hl : 0 < L) : Bornology.IsBounded (body R L).region := by
  apply (Metric.isBounded_ball (x := (0 : Space)) (r := R + L)).subset
  intro x hx
  obtain ⟨hz, hxy⟩ := (Extension.mem_body _).mp hx
  change 0 < x 2 ∧ x 2 < L at hz
  rw [mem_ball_zero_iff]
  have hp : 0 ≤ Extension.radius x := norm_nonneg _
  nlinarith [norm_square x, hz.1, hz.2]

/-- The smoothing ball at a contracted point misses the wall and both caps. -/
theorem inside {δ : ℝ} (h₁ : δ ≤ R) (h₂ : δ ≤ L/2) (m : ℕ)
    {x : Space} (hx : x ∈ (body R L).region) :
    Metric.closedBall (focus (center L) m x) (δ * rate m) ⊆ (body R L).region := by
  obtain ⟨hz, hxy⟩ := (Extension.mem_body _).mp hx
  change 0 < x 2 ∧ x 2 < L at hz
  let y := focus (center L) m x
  have ha : 0 < rate m := by unfold rate; positivity
  have hs := (scale_range m).1
  have he : scale m + rate m = 1 := sub_add_cancel _ _
  have hy : y 2 = scale m * x 2 + rate m * (L/2) := by
    change L/2 + scale m * (x 2 - L/2) = _
    unfold scale
    ring
  have hy' : Extension.radius y = scale m * Extension.radius x := by
    have h0 : Extension.horizontal (center L) = 0 := Extension.horizontal_embed _ _
    unfold y focus Extension.radius
    rw [map_add, map_smul, map_sub, h0, sub_zero, zero_add, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs]
  intro v hv
  have hdist : ‖v-y‖ ≤ δ * rate m := by
    rwa [Metric.mem_closedBall, dist_eq_norm] at hv
  have hb := (PiLp.norm_apply_le (v-y) 2).trans hdist
  rw [Real.norm_eq_abs] at hb
  change |v 2 - y 2| ≤ _ at hb
  rw [Extension.mem_body]
  constructor
  · change 0 < v 2 ∧ v 2 < L
    have ha' := mul_le_mul_of_nonneg_right h₂ ha.le
    constructor
    · linarith [mul_pos hs hz.1, (abs_le.mp hb).1]
    · linarith [mul_lt_mul_of_pos_left hz.2 hs, (abs_le.mp hb).2,
        congrArg (fun a : ℝ => a*L) he]
  · have hp : Extension.radius (v-y) ≤ ‖v-y‖ := by
      nlinarith [norm_square (v-y), norm_nonneg (v-y), sq_nonneg ((v-y) 2)]
    have ht : Extension.radius v ≤ Extension.radius (v-y) + Extension.radius y := by
      unfold Extension.radius
      rw [map_sub]
      exact norm_le_norm_sub_add _ _
    linarith [mul_lt_mul_of_pos_left hxy hs, mul_le_mul_of_nonneg_right h₁ ha.le,
      congrArg (fun a : ℝ => a*R) he]

theorem scale_limit {μ : Measure Space} {a : ℕ → Space → ℝ} {f : Space → ℝ}
    (ha : L2Limit μ a f) : L2Limit μ (fun n x => scale n * a n x) f := by
  have hr : Tendsto rate atTop (𝓝 0) := by
    change Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0)
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2
      tendsto_natCast_atTop_atTop)
  have hr' : Tendsto (fun n => ‖rate n‖ₑ) atTop (𝓝 0) := by
    simpa using hr.eNorm
  have h := ha.2.add (ENNReal.Tendsto.mul_const hr' (Or.inr ha.1.eLpNorm_ne_top))
  rw [zero_mul, add_zero] at h
  refine ⟨ha.1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) ?_⟩
  intro n
  have he : (fun x => scale n * a n x - f x) =
      scale n • (a n - f) - rate n • f := by
    ext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, scale]
    ring
  dsimp only
  rw [he]
  refine (eLpNorm_sub_le (by norm_num)).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul]
  have hn : ‖scale n‖ₑ ≤ 1 := by
    rw [Real.eNorm_eq_ofReal (scale_range n).1.le]
    exact ENNReal.ofReal_le_one.mpr (scale_range n).2
  exact add_le_add (mul_le_of_le_one_left zero_le hn) le_rfl

theorem cut_limit {Ω : Set Space} (hm : MeasurableSet Ω)
    {u : ℕ → Space → ℝ} {f : Space → ℝ}
    (hu : L2Limit volume u (Ω.indicator f)) :
    L2Limit (volume.restrict Ω) u f := by
  refine ⟨(memLp_indicator_iff_restrict hm.nullMeasurableSet).mp hu.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu.2
      (fun _ => zero_le) (fun n => ?_)⟩
  refine le_trans (le_of_eq ?_) (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := Ω)))
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hm] with x hx
  rw [indicator_of_mem hx]

end Cylinder.Density

end Nematic
