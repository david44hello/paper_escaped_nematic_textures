-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Slices
public import Nematic.CalPrimitive

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder

def density (m k q ε u : ℝ) := ε*weightW m k u + (m-q)*u

theorem density_cont (m k q ε : ℝ) : Continuous (density m k q ε) :=
  (continuous_const.mul (weight_continuous _ _)).add (continuous_const.mul continuous_id)

theorem density_interval (m k q ε a b : ℝ) :
    (∫ t in a..b, density m k q ε t) =
      ε * (∫ t in a..b, weightW m k t) + (m-q)*((b^2-a^2)/2) := by
  unfold density
  have ha : IntervalIntegrable (fun u => ε * weightW m k u) volume a b :=
    ((weight_continuous m k).intervalIntegrable a b).const_mul ε
  have hb : IntervalIntegrable (fun u => (m-q)*u) volume a b :=
    (show Continuous (fun u : ℝ => (m-q)*u) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id]

theorem axial_slice {R w z : ℝ} {d : Director} {n : ℤ} (hn : covers R w d z n)
    (m k q ε : ℝ) :
    sliceFlux R d (density m k q ε) z =
      π*(m-q)*(1-w^2) + 2*π*ε*(cap m k w + 2*n*keff m k) := by
  rw [hn _ (density_cont _ _ _ _), density_interval, density_interval,
    show (∫ t in (-1:ℝ)..1, weightW m k t) = 2*keff m k by linarith [keff_half m k]]
  unfold cap
  ring

theorem cap_le {m k w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    cap m k w ≤ keff m k := by
  have h := weight_continuous m k
  have hi := intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable (μ := volume) 0 w)
    (h.intervalIntegrable w 1)
  have hnn : 0 ≤ ∫ t in (0:ℝ)..w, weightW m k t :=
    intervalIntegral.integral_nonneg hw.1 (fun _ _ => Real.sqrt_nonneg _)
  unfold cap keff
  linarith

/-- One sign works on every disk once the integer is fixed. -/
theorem select_sign (m k w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) (n : ℤ) :
    ∃ ε : ℝ, (ε=1 ∨ ε= -1) ∧ cap m k w ≤ ε*(cap m k w + 2*n*keff m k) := by
  have hv : cap m k w ≤ keff m k := cap_le hw
  have h0 : 0 ≤ keff m k := (cap_nonnegative m k w hw.2).trans hv
  rcases le_or_gt 0 n with hn | hn
  · refine ⟨1, Or.inl rfl, ?_⟩
    have hn' : 0 ≤ (n:ℝ) := by exact_mod_cast hn
    nlinarith [mul_nonneg hn' h0]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have hn' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right hn' h0]

theorem integral_dz (L v : ℝ) (hL : 0 < L) : (∫ _ : ℝ, v ∂dz L) = L*v := by
  rw [integral_const, smul_eq_mul]
  have h : (dz L).real univ = L := by
    simpa [dz, Measure.real] using Real.volume_real_Ioo_of_le hL.le
  rw [h]

/-- Ordinary unweighted no-charge testing plus the Brouwer formula suffice for
all the axial weights in the capillary estimate. -/
theorem axial_bound (d : Director) (R L w m k q : ℝ) (hr : 0 < R) (hl : 0 < L)
    (hw : w ∈ Icc (0:ℝ) 1) (hdeg : SliceDegree R L w d)
    (hn : NoCharge R L d) (hc : WeakConstancy L)
    (hf : Integrable (d.ax zAxis) (cyl R L)) :
    ∃ ε : ℝ, (ε=1 ∨ ε= -1) ∧
    (Integrable (fun x => density m k q ε (d.u zAxis x)*d.ax zAxis x) (cyl R L) →
      L*(2*π*cap m k w + π*(m-q)*(1-w^2)) ≤
      ∫ x, density m k q ε (d.u zAxis x)*d.ax zAxis x ∂cyl R L) := by
  obtain ⟨n, hd⟩ := same_cover hl hdeg (flux_constant hr d hn hf hc)
  obtain ⟨ε, he, hε⟩ := select_sign m k w hw n
  refine ⟨ε, he, fun hi => ?_⟩
  rw [slicing R L _ hi]
  change _ ≤ ∫ z, sliceFlux R d (density m k q ε) z ∂dz L
  rw [integral_congr_ae (hd.mono (fun z hz => axial_slice hz m k q ε)), integral_dz L _ hl]
  have hp := mul_le_mul_of_nonneg_left hε (show 0 ≤ 2*π by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith only [hp]) hl.le

def boundaryCoeff (m k q ε u : ℝ) := m - q + ε*shift m k u

/-- Integrated identity for the primitive of the transverse two-form.
The factor u² removes the apparent singularity at zero. -/
theorem boundary_primitive (m k q ε u : ℝ) (hm : 0 < m) (hk : 0 < k)
    (hε : ε = 1 ∨ ε= -1) (hu : u^2 ≤ 1) :
    u^2 * boundaryCoeff m k q ε u =
      ∫ t in (0:ℝ)..u, 2*t*transverseCoeff m k q (ε*t) := by
  have hcont : ContinuousOn (fun t => t^2 / weightW m k t) (uIcc 0 u) := by
    apply (continuous_pow 2).continuousOn.div (weight_continuous m k).continuousOn
    intro t ht
    apply (weight_positive hm hk _).ne'
    have h0 := ht.1
    have h1 := ht.2
    exact ⟨(le_min (by norm_num) (by nlinarith)).trans h0,
      h1.trans (max_le (by norm_num) (by nlinarith))⟩
  have hlin : IntervalIntegrable (fun t : ℝ => t) volume 0 u :=
    continuous_id.intervalIntegrable _ _
  have eq : (fun t => 2*t*transverseCoeff m k q (ε*t)) =
      fun t => 2*(m-q)*t + (2*m*(m-k)*ε)*(t^2 / weightW m k t) := by
    funext t
    unfold transverseCoeff
    rcases hε with rfl | rfl <;> simp only [one_mul, neg_one_mul, weight_even] <;> ring
  rw [eq, intervalIntegral.integral_add (hlin.const_mul _) (hcont.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id]
  have scale := intervalIntegral.smul_integral_comp_mul_left
    (a := (0:ℝ)) (b := 1) (fun t => t^2 / weightW m k t) u
  simp only [smul_eq_mul, mul_zero, mul_one, mul_pow, mul_div_assoc] at scale
  rw [intervalIntegral.integral_const_mul] at scale
  unfold boundaryCoeff shift
  rw [← scale]
  ring

end Cylinder

end Nematic
