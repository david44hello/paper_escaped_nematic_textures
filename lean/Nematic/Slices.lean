-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.PointDefects

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder

open scoped ContDiff
open Flux

def zAxis : Space := EuclideanSpace.single 2 1

def cyl (R L : ℝ) := ((dz L).prod (area R)).map embed

theorem zAxis_unit : ‖zAxis‖ = 1 := by simp [zAxis]

theorem embed_measurable : Measurable embed := by
  apply Continuous.measurable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (show Continuous (fun p : ℝ × Plane => (![p.2 0,p.2 1,p.1] : Coord)) from by
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop)

theorem slicing (R L : ℝ) (f : Space → ℝ) (hf : Integrable f (cyl R L)) :
    (∫ x, f x ∂cyl R L) = ∫ z, ∫ y, f (embed (z,y)) ∂area R ∂dz L := by
  unfold cyl at *
  unfold area dz at *
  rw [integral_map embed_measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ (hf.comp_measurable embed_measurable)

def sliceFlux (R : ℝ) (d : Director) (f : ℝ → ℝ) (z : ℝ) :=
  ∫ y, f (d.u zAxis (embed (z,y))) * d.ax zAxis (embed (z,y)) ∂area R

def rawFlux (R : ℝ) (d : Director) (z : ℝ) :=
  ∫ y, d.ax zAxis (embed (z,y)) ∂area R

def planarCurrent (d : Director) (x : Space) : Plane :=
  !₂[current d x 0, current d x 1]

/-- The no-charge equation on separated compactly supported test functions,
with the rank-one wall extension contributing zero current outside the disk. -/
def NoCharge (R L : ℝ) (d : Director) : Prop :=
  ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 L →
    ∀ χ : Plane → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∫ z, ∫ y, deriv η z * χ y * d.ax zAxis (embed (z,y)) +
      η z * fderiv ℝ χ y (planarCurrent d (embed (z,y))) ∂area R ∂dz L) = 0

/-- One-dimensional distributional constancy on the connected interval. -/
def WeakConstancy (L : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Integrable g (dz L) →
    (∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 L →
      (∫ z, deriv η z * g z ∂dz L) = 0) → ∃ c, ∀ᵐ z ∂dz L, g z = c

theorem flux_constant {R L : ℝ} (hr : 0 < R) (d : Director) (ha : NoCharge R L d)
    (hi : Integrable (d.ax zAxis) (cyl R L)) (hw : WeakConstancy L) :
    ∃ c, ∀ᵐ z ∂dz L, rawFlux R d z = c := by
  apply hw
  · unfold cyl area dz at hi
    exact (hi.comp_measurable embed_measurable).integral_prod_left
  intro η he hc ht
  let χ : ContDiffBump (0 : Plane) := ⟨R,R+1,hr,by linarith⟩
  have h := ha η he hc ht χ χ.contDiff χ.hasCompactSupport
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards with z
  unfold rawFlux
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) (s := disk R)
    measurableSet_ball] with y hy
  have ho := χ.eventuallyEq_one_of_mem_ball hy
  have hv : χ y = 1 := ho.eq_of_nhds
  have hd : fderiv ℝ χ y = 0 := by
    rw [ho.fderiv_eq]
    exact fderiv_const_apply (1:ℝ)
  rw [hv, hd]
  simp

/-- Relative degree for a slice whose boundary winds once about latitude w.
The same two integers apply to every continuous area weight. -/
def SliceDegree (R L w : ℝ) (d : Director) : Prop :=
  ∀ᵐ z ∂dz L, ∃ p n : ℤ, p-n = 1 ∧
    ∀ f : ℝ → ℝ, Continuous f → sliceFlux R d f z =
      2*π*((p:ℝ)*(∫ u in w..1, f u)+(n:ℝ)*(∫ u in (-1:ℝ)..w, f u))

def covers (R w : ℝ) (d : Director) (z : ℝ) (n : ℤ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → sliceFlux R d f z =
    2*π*((∫ u in w..1, f u)+(n:ℝ)*(∫ u in (-1:ℝ)..1, f u))

theorem relative_cover {R L w : ℝ} {d : Director} (hd : SliceDegree R L w d) :
    ∀ᵐ z ∂dz L, ∃ n : ℤ, covers R w d z n := by
  filter_upwards [hd] with z hz
  obtain ⟨p,n,hpn,h⟩ := hz
  refine ⟨n, fun f hf => ?_⟩
  rw [h f hf, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-1) w) (hf.intervalIntegrable w 1)]
  rw [show p = n + 1 by omega]
  push_cast
  ring

theorem cover_flux {R w z : ℝ} {d : Director} {n : ℤ} (hn : covers R w d z n) :
    rawFlux R d z = 2*π*(1-w+2*(n:ℝ)) := by
  have h := hn (fun _ => 1) continuous_const
  simp only [sliceFlux, one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  unfold rawFlux
  rw [h]
  ring

theorem same_cover {R L w : ℝ} (hL : 0 < L) {d : Director}
    (hd : SliceDegree R L w d) (hflux : ∃ c, ∀ᵐ z ∂dz L, rawFlux R d z = c) :
    ∃ n : ℤ, ∀ᵐ z ∂dz L, covers R w d z n := by
  have hne : (dz L) ≠ 0 := by
    intro h
    have hv := congrArg (fun μ : Measure ℝ => μ univ) h
    simp [dz, Real.volume_Ioo, hL, hL.not_ge] at hv
  letI : NeZero (dz L) := ⟨hne⟩
  obtain ⟨c, hc⟩ := hflux
  obtain ⟨a, ⟨n, han⟩, ha⟩ := ((relative_cover hd).and hc).exists
  refine ⟨n, ?_⟩
  filter_upwards [relative_cover hd, hc] with z hz hzc
  obtain ⟨m, hm⟩ := hz
  have eq := (cover_flux hm).symm.trans (hzc.trans (ha.symm.trans (cover_flux han)))
  have h : (m:ℝ) = n := by
    have := mul_left_cancel₀ (show 2*π ≠ 0 by positivity) eq
    linarith
  rwa [← (show m = n by exact_mod_cast h)]

end Cylinder

end Nematic
