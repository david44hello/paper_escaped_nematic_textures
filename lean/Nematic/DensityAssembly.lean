-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.DensityRegion
public import Nematic.DensityTrace
public import Nematic.DensityDiff
public import Nematic.DensityLimit

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder
open Density RelativeDegree SurfaceTrace

/-- Contract the cylinder before smoothing. Each convolution test then
has support in the interior, so it differentiates the weak field without
introducing a boundary term. Both end traces and the wall trace converge. -/
theorem smoothDensity : SmoothDensity := by
  intro R L hr hl f hf
  let D := body R L
  let δ := min R (L/2)
  have hd : 0 < δ := lt_min hr (half_pos hl)
  have hb := cyl_bounded hr hl
  have hm := Extension.body_measurable R L
  have hs := Extension.boundary_off_body hr L
  let c := center L
  let u := fun n => regularize c δ hd n (D.region.indicator f.val)
  have ht (n : ℕ) : Test (u n) := by
    apply reg_test
    · have : IsFiniteMeasure D.μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
      exact (integrable_indicator_iff hm).mpr (hf.1.integrable (by norm_num))
    · apply HasCompactSupport.of_support_subset_isCompact hb.isCompact_closure
      exact support_indicator_subset.trans subset_closure
  have approx {g : Space → ℝ} (hg : MemLp g 2 D.μ) :
      L2Limit D.μ (fun n => regularize c δ hd n (D.region.indicator g)) g :=
    cut_limit hm (focus_limit c hd ((memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr hg))
  have hv := approx hf.1
  have hg (i : Fin 3) : L2Limit D.μ (fun n => diff i (u n)) (fun x => f.g x i) := by
    have h := scale_limit (approx (hf.2.2.1 i))
    refine ⟨h.1, h.2.congr' (Eventually.of_forall fun n => ?_)⟩
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hm] with x hx
    exact congrArg (· - f.g x i) (reg_partial hf hb hm hs c hd n x
      (inside (min_le_left ..) (min_le_right ..) n hx) i).symm
  exact ⟨u, ht, hv, hg, trace_limit hr hl hf ht hv hg⟩

end Cylinder

end Nematic
