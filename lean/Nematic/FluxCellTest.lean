-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.FluxTesting

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped ContDiff
namespace LocalFlux
open Tubes

variable {a z : ℝ} {m : Space → Coord} {χ : Space → ℝ}

theorem cell_open (z a : ℝ) : IsOpen (cell z a) := by
  have hr : Continuous radius := by unfold radius; fun_prop
  have hz : Continuous (fun x : Space => x 2) := PiLp.continuous_apply _ _ _
  exact (isOpen_lt hr continuous_const).inter (hz.isOpen_preimage _ isOpen_Ioo)

theorem tip_mem (z : ℝ) (ha : 0 < a) : tip z ∈ cell z a := by
  change radius (tip z) < a ∧ z-a < height (tip z) ∧ height (tip z) < z+a
  rw [(tip_coords z).1,(tip_coords z).2]
  exact ⟨ha,by linarith,by linarith⟩

theorem cell_small {U : Set Space} (hu : U ∈ 𝓝 (tip z)) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), closure (cell z a) ⊆ U := by
  obtain ⟨r,hr,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < r/2 by positivity)] with a ha
  refine Subset.trans (closure_minimal ?_ Metric.isClosed_closedBall) hi
  intro x hx
  change radius x < a ∧ z-a < height x ∧ height x < z+a at hx
  rw [Metric.mem_closedBall, dist_tip, Real.sqrt_le_iff]
  have ht : |height x-z| < a := abs_lt.mpr ⟨by linarith [hx.2.1],by linarith [hx.2.2]⟩
  have h1 := mul_self_le_mul_self (radius_nn x) hx.1.le
  have h2 := mul_self_le_mul_self (abs_nonneg _) ht.le
  rw [← sq, sq_abs] at h2
  exact ⟨hr.le, by nlinarith only [h1,h2,mul_self_le_mul_self ha.1.le ha.2.le,sq_nonneg a]⟩

/-- Excision at one puncture. The auxiliary current is smooth through
the hole and agrees with the actual current on the cylinder boundary. -/
theorem excise (law : BoundaryFormula) (calcJ : Calculus)
    (ha : 0 < a) (hu : ∀ y, UnitVec (m y))
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (h1 : ∀ x ∈ closure (cell z a), χ x = 1)
    (hs : ∀ x ∈ tsupport χ, x ≠ tip z → ContDiffAt ℝ ∞ m x) :
    pairing (Colloid.bcl m) χ = -(4*π) * closedFlux m z a := by
  obtain ⟨r,hr,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((cell_open z a).mem_nhds (tip_mem z ha))
  let B : ContDiffBump (tip z) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let ψ : Space → ℝ := fun x => χ x * (1-B x)
  have hp : ContDiff ℝ ∞ ψ := hχ.mul (contDiff_const.sub B.contDiff)
  have hpc : HasCompactSupport ψ := hc.mul_right
  have hsub : tsupport ψ ⊆ tsupport χ := by
    apply closure_mono
    intro x hx h
    exact hx (by simp [ψ,h])
  have hne : tip z ∉ tsupport ψ := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [B.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self (half_pos hr))] with x hx
    simp [ψ, show B x = 1 from hx]
  have hJ (x : Space) (hx : x ∈ tsupport ψ) :
      ContDiffAt ℝ ∞ (Colloid.bcl m) x ∧ divergence (Colloid.bcl m) x = 0 :=
    calcJ.1 m x (hs x (hsub hx) (by rintro rfl; contradiction)) hu
  let F : Space → Space := fun x => ψ x • Colloid.bcl m x
  obtain ⟨hF,hdiv⟩ := div_test hp hJ
  obtain ⟨hint,hzero⟩ := div_zero hF hpc.smul_right
  have hB : tsupport (B : Space → ℝ) ⊆ cell z a := by rw [B.tsupport_eq]; exact hi
  have hsides (x : Space) (hx : x ∈ frontier (cell z a)) :
      ContDiffAt ℝ ∞ m x ∧ F x = Colloid.bcl m x := by
    have hout : x ∉ cell z a := by simpa only [(cell_open z a).interior_eq] using hx.2
    have hχx := h1 x hx.1
    have ht : x ∈ tsupport χ := subset_tsupport _ (show χ x ≠ 0 by simp [hχx])
    have hb := image_eq_zero_of_notMem_tsupport (f := (B : Space → ℝ)) (mt (@hB x) hout)
    refine ⟨hs x ht (by rintro rfl; exact hout (tip_mem _ ha)),?_⟩
    simp [F, ψ, hχx, hb]
  have hcyl := law m F z a ha hF hsides
  have he (x : Space) :
      fderiv ℝ χ x (Colloid.bcl m x) =
      divergence F x - (cell z a).indicator (divergence F) x := by
    by_cases hx : x ∈ cell z a
    · have hh : χ =ᶠ[𝓝 x] fun _ => (1:ℝ) :=
        Filter.mem_of_superset ((cell_open z a).mem_nhds hx) fun y hy => h1 y (subset_closure hy)
      rw [indicator_of_mem hx, hh.fderiv_eq]
      simp
    · have hh : ψ =ᶠ[𝓝 x] χ := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hB x) hx)] with y hy
        simp [ψ, show B y = 0 from hy]
      rw [indicator_of_notMem hx, sub_zero, ← hh.fderiv_eq]
      exact (hdiv x).symm
  unfold pairing
  simp_rw [he]
  rw [integral_sub hint (hint.indicator (cell_open z a).measurableSet),
    integral_indicator (cell_open z a).measurableSet, hzero, hcyl, zero_sub, neg_mul]

end LocalFlux

end Nematic
