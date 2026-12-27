-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Cofactor
public import Nematic.SphereMeasure

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Real Topology Matrix

namespace Nematic.RelativeDegree

open Cylinder Flux

/-! The disk is oriented by (x,y). The boundary is parametrized by R times
the actual unit circle, with arclength measure on the unit circle. -/

/-- Scalar Sobolev slicing with commutation of the lateral trace. -/
def TraceSlicing : Prop :=
  ∀ (R L : ℝ), 0 < R → 0 < L → ∀ u : Scalar, u.H1 (body R L) →
    ∀ᵐ z ∂dz L, H1 R (fun p => u.val (embed (z,p)))
      (fun p => u.g (embed (z,p)) 0) (fun p => u.g (embed (z,p)) 1)
      (fun q => u.tr (wallPoint R z q))

/-- Trace gluing and the Brouwer integral formula on the closed oriented
double of a disk. The second chart carries the opposite orientation.
The test is an arbitrary continuous function of all three target coordinates. -/
def GluedDegree : Prop :=
  ∀ R : ℝ, 0 < R → ∀ u v : DiskMap, u.Sobolev R → v.Sobolev R →
    u.tr =ᵐ[arc] v.tr → ∃ k : ℤ, ∀ F : Coord → ℝ, Continuous F →
      u.pull R F - v.pull R F =
        (k : ℝ) * ∫ p : Sphere.Point, F p.val.ofLp ∂Sphere.area

theorem height_area {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ p : Sphere.Point, f (Sphere.coord 2 p) ∂Sphere.area) =
      2 * π * ∫ t in (-1:ℝ)..1, f t := by
  let e : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.swap (0 : Fin 3) 2)
  rw [← Sphere.integral_coord hf]
  exact Sphere.integral_act e (f := fun p => f (Sphere.coord 0 p)) (hf.comp (Sphere.continuous_coord 0))

theorem rim_norm {R : ℝ} (hR : 0 < R) (p : Circle) : ‖rim R p‖ = R := by
  simp [rim, norm_smul, abs_of_pos hR]

private theorem memLp_disk {R : ℝ} {u : Plane → ℝ}
    (h : ContinuousOn u (Metric.closedBall 0 R)) : MemLp u 2 (area R) := by
  apply (memLp_two_iff_integrable_sq
    ((h.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)).mpr
  exact ((h.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
    Metric.ball_subset_closedBall

private theorem L2Limit.const {X : Type} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (h : MemLp u 2 μ) : L2Limit μ (fun _ => u) u := by
  refine ⟨h, ?_⟩
  simp

theorem Regular.h1 {R : ℝ} (hR : 0 < R) {u x y : Plane → ℝ} (h : Regular R u x y) :
    H1 R u x y (u ∘ rim R) := by
  have ht : Continuous (u ∘ rim R) := h.1.comp_continuous (by unfold rim; fun_prop)
    (fun p => mem_closedBall_zero_iff.mpr (rim_norm hR p).le)
  exact ⟨fun _ => u, fun _ => x, fun _ => y, fun _ => h,
    .const (memLp_disk h.1), .const (memLp_disk h.2.1), .const (memLp_disk h.2.2.1),
    .const (ht.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))⟩

def slice (R : ℝ) (d : Director) (z : ℝ) : DiskMap where
  n := fun p => d.n (embed (z,p))
  dx := fun p i => d.G (embed (z,p)) i 0
  dy := fun p i => d.G (embed (z,p)) i 1
  tr := fun p => d.tr (wallPoint R z p)

theorem slice_sobolev (hs : TraceSlicing) {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {d : Director} (hd : d.H1 (body R L)) :
    ∀ᵐ z ∂dz L, (slice R d z).Sobolev R := by
  have h := ae_all_iff.mpr (fun i => hs R L hR hL _ (hd.1 i))
  filter_upwards [h] with z hz
  exact ⟨hz, ae_of_all _ (fun p => (d.frame (embed (z,p))).unit)⟩

theorem slice_jac (R : ℝ) (d : Director) (z : ℝ) (p : Plane) :
    (slice R d z).jac p = d.ax zAxis (embed (z,p)) := by
  let x := embed (z,p)
  have hc : (slice R d z).dx p ⨯₃ (slice R d z).dy p = (d.G x).adjugate 2 := by
    funext i
    fin_cases i <;> simp [slice, x, Matrix.adjugate_fin_three, cross_apply] <;> ring
  have hu : d.n x 0 ^ 2 + d.n x 1 ^ 2 + d.n x 2 ^ 2 = 1 := (d.frame x).unit
  rw [DiskMap.jac, hc, vertical_ax]
  change d.n x ⬝ᵥ (d.G x).adjugate 2 = current d x 2
  simp only [dotProduct, current_cofactor, Fin.sum_univ_three]
  linear_combination current d x 2 * hu

theorem slice_pull (R : ℝ) (d : Director) (z : ℝ) (f : ℝ → ℝ) :
    (slice R d z).pull R (fun n => f (n 2)) = sliceFlux R d f z := by
  simp only [DiskMap.pull, sliceFlux, slice_jac, vertical_u]
  rfl

/-- Polar integration on the planar disk, obtained from the Haar measure formula. -/
theorem radial_integral {R : ℝ} (hR : 0 < R) (g : ℝ → ℝ) :
    (∫ p, g ‖p‖ ∂area R) = 2 * π * ∫ r in (0:ℝ)..R, r * g r := by
  have hvol : (volume : Measure Plane).real (Metric.ball 0 1) = π := by
    simp [Measure.real, Plane, ENNReal.toReal_ofReal Real.pi_pos.le]
  have h_ind : (disk R).indicator (fun p => g ‖p‖) =
      (fun p : Plane => (Iio R).indicator g ‖p‖) := by
    funext p
    simp [disk, indicator]
  have h_r : (fun r : ℝ => r * (Iio R).indicator g r) =
      (Iio R).indicator (fun r => r * g r) := by
    funext r
    by_cases hr : r < R <;> simp [indicator, hr]
  rw [area, ← integral_indicator (show MeasurableSet (disk R) from measurableSet_ball),
    h_ind, integral_fun_norm_addHaar volume ((Iio R).indicator g), hvol]
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  simp only [hdim, Nat.reduceSub, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [h_r, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo, mul_assoc]

/-- The substitution `t = 1 - a r²` gives an oriented integral from `w` to `1`.
In `RelativeDegree.north_pull` the latitude and map hypotheses give the
northern cap interpretation. -/
theorem quadratic_integral {a R w : ℝ} (hR : 0 < R) (ha : a * R^2 = 1 - w)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ p, f (1 - a * ‖p‖^2) * (2*a) ∂area R) =
      2 * π * ∫ t in w..1, f t := by
  rw [radial_integral hR (fun r => f (1 - a*r^2) * (2*a))]
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := R)
    (f := fun r => 1 - a*r^2) (f' := fun r => -(a*(2*r)))
    (fun r _ => by simpa using (((hasDerivAt_pow 2 r).const_mul a).const_sub 1))
    (by fun_prop) hf
  simp only [Function.comp_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero, ha, sub_sub_cancel] at h
  rw [intervalIntegral.integral_symm 1 w, ← h, ← intervalIntegral.integral_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  ring

end Nematic.RelativeDegree
