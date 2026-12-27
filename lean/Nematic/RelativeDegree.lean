-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.RelativeDegreeVolume

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Real Topology Matrix

namespace Nematic.RelativeDegree

open Cylinder Flux

/-! The inverse Lambert azimuthal equal-area projection scaled to radius R.
Its height is 1 - a |p|², with a R² = 1 - w. The transverse gain is
strictly positive even at the rim, including when w = 0. -/

def radiusSq (p : Plane) := p 0 ^ 2 + p 1 ^ 2
def gain (a : ℝ) (p : Plane) := √(a * (2 - a * radiusSq p))
def slopeFactor (a : ℝ) (p : Plane) := -(a^2) / gain a p

def spin (c s : ℝ) (u : Coord) : Coord := ![c*u 0 - s*u 1, s*u 0 + c*u 1, u 2]

def north (R a c s : ℝ) : DiskMap :=
  let n := fun p : Plane => spin c s ![gain a p * p 0, gain a p * p 1, 1 - a * radiusSq p]
  { n := n
    dx := fun p => spin c s
      ![gain a p + slopeFactor a p * p 0^2, slopeFactor a p * p 0 * p 1, -2*a*p 0]
    dy := fun p => spin c s
      ![slopeFactor a p * p 0 * p 1, gain a p + slopeFactor a p * p 1^2, -2*a*p 1]
    tr := n ∘ rim R }

theorem radiusSq_eq (p : Plane) : radiusSq p = ‖p‖^2 := by
  simp [radiusSq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem gain_pos {R a : ℝ} (ha : 0 < a) (hb : a * R^2 ≤ 1)
    {p : Plane} (hp : p ∈ Metric.closedBall 0 R) : 0 < gain a p := by
  have h : a * radiusSq p ≤ 1 := by
    rw [radiusSq_eq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (mem_closedBall_zero_iff.mp hp) 2) ha.le).trans hb
  exact Real.sqrt_pos.mpr (mul_pos ha (by linarith))

theorem gain_sq {R a : ℝ} (ha : 0 < a) (hb : a * R^2 ≤ 1)
    {p : Plane} (hp : p ∈ Metric.closedBall 0 R) :
    gain a p ^ 2 = a * (2 - a * radiusSq p) :=
  Real.sq_sqrt (Real.sqrt_pos.mp (gain_pos ha hb hp)).le

@[fun_prop] theorem radiusSq_cont : Continuous radiusSq := by
  unfold radiusSq
  fun_prop

@[fun_prop] theorem gain_cont (a : ℝ) : Continuous (gain a) := by
  unfold gain
  fun_prop

theorem slopeFactor_cont {R a : ℝ} (ha : 0 < a) (hb : a * R^2 ≤ 1) :
    ContinuousOn (slopeFactor a) (Metric.closedBall 0 R) :=
  continuousOn_const.div (gain_cont a).continuousOn (fun _ hp => (gain_pos ha hb hp).ne')

@[simp] theorem line_zero (p v : Plane) : line p v 0 = p := by
  ext i
  fin_cases i <;> simp [line]

theorem line_deriv (p v : Plane) (i : Fin 2) :
    HasDerivAt (fun t => line p v t i) (v i) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (p i))
  fin_cases i <;> simpa [line] using h

theorem radiusSq_deriv (p v : Plane) :
    HasDerivAt (fun t => radiusSq (line p v t)) (2 * (p 0*v 0 + p 1*v 1)) 0 := by
  have h := ((line_deriv p v 0).pow 2).add ((line_deriv p v 1).pow 2)
  simp only [line_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  convert! h using 1
  ring

theorem gain_deriv {a : ℝ} (p v : Plane) (hp : 0 < gain a p) :
    HasDerivAt (fun t => gain a (line p v t))
      (slopeFactor a p * (p 0*v 0 + p 1*v 1)) 0 := by
  have h := (((radiusSq_deriv p v).const_mul a).const_sub 2).const_mul a
  have h0 : a * (2 - a * radiusSq (line p v 0)) ≠ 0 := by
    rw [line_zero]
    exact (Real.sqrt_pos.mp hp).ne'
  have h' := h.sqrt h0
  simp only [line_zero] at h'
  convert! h' using 1
  unfold slopeFactor gain
  ring

theorem north_regular {R a : ℝ} (ha : 0 < a) (hb : a * R^2 ≤ 1)
    (c s : ℝ) (i : Fin 3) :
    Regular R (fun p => (north R a c s).n p i)
      (fun p => (north R a c s).dx p i) (fun p => (north R a c s).dy p i) := by
  have hc := slopeFactor_cont ha hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [north, spin] <;> fun_prop
  · fin_cases i <;> simp [north, spin] <;> fun_prop
  · fin_cases i <;> simp [north, spin] <;> fun_prop
  intro p hp v
  have hg := gain_deriv p v (gain_pos ha hb (Metric.ball_subset_closedBall hp))
  have hx := hg.mul (line_deriv p v 0)
  have hy := hg.mul (line_deriv p v 1)
  simp only [line_zero] at hx hy
  fin_cases i
  · simp [north, spin]
    convert! (hx.const_mul c).sub (hy.const_mul s) using 1
    ring
  · simp [north, spin]
    convert! (hx.const_mul s).add (hy.const_mul c) using 1
    ring
  · simp [north, spin]
    convert! ((radiusSq_deriv p v).const_mul a).const_sub 1 using 1
    ring

theorem spin_sq {c s : ℝ} (h : c^2 + s^2 = 1) (u : Coord) :
    (spin c s u 0)^2 + (spin c s u 1)^2 = u 0^2 + u 1^2 := by
  simp [spin]
  linear_combination (u 0^2 + u 1^2) * h

theorem spin_det {c s : ℝ} (h : c^2 + s^2 = 1) (u v t : Coord) :
    spin c s u ⬝ᵥ (spin c s v ⨯₃ spin c s t) = u ⬝ᵥ (v ⨯₃ t) := by
  calc
    _ = (c^2 + s^2) * (u ⬝ᵥ (v ⨯₃ t)) := by
      simp [spin, dotProduct, Fin.sum_univ_three, cross_apply]
      ring
    _ = _ := by rw [h, one_mul]

theorem north_unit {R a c s : ℝ} (ha : 0 < a) (hb : a * R^2 ≤ 1)
    (hcs : c^2 + s^2 = 1) {p : Plane} (hp : p ∈ Metric.closedBall 0 R) :
    (north R a c s).n p 0 ^ 2 + (north R a c s).n p 1 ^ 2 +
      (north R a c s).n p 2 ^ 2 = 1 := by
  simp only [north, spin_sq hcs]
  simp [spin]
  have hg := gain_sq ha hb hp
  unfold radiusSq at *
  linear_combination (p 0^2 + p 1^2) * hg

theorem north_sobolev {R a c s : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : a * R^2 ≤ 1)
    (hcs : c^2 + s^2 = 1) : (north R a c s).Sobolev R := by
  refine ⟨fun i => (north_regular ha hb c s i).h1 hR, ?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) (s := disk R)
    measurableSet_ball] with p hp
  exact north_unit ha hb hcs (Metric.ball_subset_closedBall hp)

/-- The boundary restriction, pointwise on the entire circle. -/
theorem north_trace {R a w : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hw : 0 ≤ w) (h : a * R^2 = 1 - w) (c s : ℝ) :
    (north R a c s).tr = latitude w c s := by
  funext p
  have hr : radiusSq (rim R p) = R^2 := by rw [radiusSq_eq, rim_norm hR]
  have hp : rim R p ∈ Metric.closedBall 0 R := mem_closedBall_zero_iff.mpr (rim_norm hR p).le
  have hb : a * R^2 ≤ 1 := by linarith
  have he : gain a (rim R p) * R = √(1-w^2) := by
    have hsq : (gain a (rim R p) * R)^2 = 1-w^2 := by
      rw [mul_pow, gain_sq ha hb hp, hr, h, mul_right_comm a, h]
      ring
    rw [← hsq, Real.sqrt_sq (mul_nonneg (gain_pos ha hb hp).le hR.le)]
  have hy (i : Fin 2) : gain a (rim R p) * rim R p i = √(1-w^2) * p.val i := by
    change gain a (rim R p) * (R * p.val i) = _
    rw [← mul_assoc, he]
  funext i
  fin_cases i <;> simp [north, latitude, spin, hy, hr, h] <;> ring

/-- Constant positive Jacobian for the equal-area comparison. -/
theorem north_jac {R a c s : ℝ} (ha : 0 < a) (hb : a * R^2 ≤ 1)
    (hcs : c^2 + s^2 = 1) {p : Plane} (hp : p ∈ Metric.closedBall 0 R) :
    (north R a c s).jac p = 2*a := by
  have he : gain a p * slopeFactor a p = -(a^2) :=
    mul_div_cancel₀ _ (gain_pos ha hb hp).ne'
  calc
    _ = (1 - a*radiusSq p) * (gain a p ^ 2 + gain a p*slopeFactor a p*radiusSq p) +
        2*a*gain a p ^ 2*radiusSq p := by
      simp only [DiskMap.jac, north, spin_det hcs]
      simp [dotProduct, Fin.sum_univ_three, cross_apply, radiusSq]
      ring
    _ = _ := by rw [he, gain_sq ha hb hp]; ring

theorem north_pull {R a w c s : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hw : 0 ≤ w) (h : a * R^2 = 1 - w) (hcs : c^2 + s^2 = 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (north R a c s).pull R (fun n => f (n 2)) = 2 * π * ∫ t in w..1, f t := by
  rw [← quadratic_integral hR h hf]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) (s := disk R)
    measurableSet_ball] with p hp
  rw [north_jac ha (by linarith) hcs (Metric.ball_subset_closedBall hp), ← radiusSq_eq]
  rfl

/-- In particular the explicit reference has finite Dirichlet energy. -/
theorem north_energy {R a c s : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : a * R^2 ≤ 1)
    (hcs : c^2 + s^2 = 1) :
    Integrable (fun p => ∑ i, ((north R a c s).dx p i ^ 2 + (north R a c s).dy p i ^ 2))
      (area R) := by
  apply integrable_finsetSum
  intro i _
  obtain ⟨_, _, _, _, _, hx, hy, _⟩ := (north_sobolev hR ha hb hcs).1 i
  exact hx.1.integrable_sq.add hy.1.integrable_sq

/-- Subtract a northern cap with exactly the given trace. The closed degree
k is fixed before choosing the continuous test, so every weight gives the
same signed multiplicities k+1 and k. -/
theorem disk_degree (hd : GluedDegree) {R w c s : ℝ} (hR : 0 < R)
    (hw : 0 ≤ w) (hw' : w < 1) (hcs : c^2 + s^2 = 1)
    {u : DiskMap} (hu : u.Sobolev R) (ht : u.tr =ᵐ[arc] latitude w c s) :
    ∃ k : ℤ, ∀ f : ℝ → ℝ, Continuous f →
      u.pull R (fun n => f (n 2)) =
        2*π*(((k+1 : ℤ) : ℝ)*(∫ t in w..1, f t) + (k:ℝ)*(∫ t in (-1:ℝ)..w, f t)) := by
  let a := (1-w) / R^2
  have ha : 0 < a := div_pos (sub_pos.mpr hw') (by positivity)
  have h : a * R^2 = 1 - w := div_mul_cancel₀ _ (by positivity)
  have hb : a * R^2 ≤ 1 := by linarith
  have he : u.tr =ᵐ[arc] (north R a c s).tr := by
    rw [north_trace hR ha hw h]
    exact ht
  obtain ⟨k, hk⟩ := hd R hR u (north R a c s) hu (north_sobolev hR ha hb hcs) he
  refine ⟨k, fun f hf => ?_⟩
  have H := hk (fun n => f (n 2)) (hf.comp (continuous_apply 2))
  have harea : (∫ p : Sphere.Point, f (p.val.ofLp 2) ∂Sphere.area) =
      2 * π * ∫ t in (-1:ℝ)..1, f t := height_area hf
  rw [north_pull hR ha hw h hcs hf, harea,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) w)
      (hf.intervalIntegrable w 1)] at H
  push_cast
  linarith only [H]

/-- Step 2.1, relative degree for a constant phase shift of the winding-one
latitude. No constancy in the longitudinal variable is used. -/
theorem slice_degree (hs : TraceSlicing) (hg : GluedDegree)
    {R L w c s : ℝ} {d : Director} (hR : 0 < R) (hL : 0 < L)
    (hw : 0 ≤ w) (hw' : w < 1) (hcs : c^2 + s^2 = 1)
    (hd : d.H1 (body R L)) (ht : WallTrace R L w c s d) : SliceDegree R L w d := by
  filter_upwards [slice_sobolev hs hR hL hd, ht] with z hz htr
  obtain ⟨k, hk⟩ := disk_degree hg hR hw hw' hcs hz htr
  refine ⟨k+1, k, by omega, fun f hf => ?_⟩
  rw [← slice_pull]
  exact hk f hf

/-- Weak homeotropic anchoring with a constant meridional tilt. -/
theorem tilted_radial (hs : TraceSlicing) (hg : GluedDegree)
    {R L w : ℝ} {d : Director} (hR : 0 < R) (hL : 0 < L)
    (hw : 0 ≤ w) (hw' : w < 1) (hd : d.H1 (body R L))
    (ht : ∀ᵐ z ∂dz L, ∀ᵐ p ∂arc, d.tr (wallPoint R z p) =
      ![√(1-w^2)*p.val 0, √(1-w^2)*p.val 1, w]) :
    SliceDegree R L w d := by
  apply slice_degree hs hg hR hL hw hw' (c := 1) (s := 0) (by norm_num) hd
  simpa [WallTrace, latitude] using ht

/-- Strong radial anchoring. -/
theorem radial (hs : TraceSlicing) (hg : GluedDegree)
    {R L : ℝ} {d : Director} (hR : 0 < R) (hL : 0 < L) (hd : d.H1 (body R L))
    (ht : ∀ᵐ z ∂dz L, ∀ᵐ p ∂arc, d.tr (wallPoint R z p) =
      ![p.val 0, p.val 1, 0]) :
    SliceDegree R L 0 d := by
  apply tilted_radial hs hg hR hL le_rfl zero_lt_one hd
  simpa using ht

/-- Strong circular anchoring. The quarter-turn preserves orientation. -/
theorem circular (hs : TraceSlicing) (hg : GluedDegree)
    {R L : ℝ} {d : Director} (hR : 0 < R) (hL : 0 < L) (hd : d.H1 (body R L))
    (ht : ∀ᵐ z ∂dz L, ∀ᵐ p ∂arc, d.tr (wallPoint R z p) =
      ![-p.val 1, p.val 0, 0]) :
    SliceDegree R L 0 d := by
  apply slice_degree hs hg hR hL le_rfl zero_lt_one (c := 0) (s := 1) (by norm_num) hd
  simpa [WallTrace, latitude] using ht

/-- Pass from the product parametrization of the lateral wall to the
iterated almost-everywhere statement used by the slice theorem. -/
theorem WallTrace.of_prod {R L w c s : ℝ} {d : Director}
    (h : ∀ᵐ q ∂(dz L).prod arc, d.tr (wallPoint R q.1 q.2) = latitude w c s q.2) :
    WallTrace R L w c s d :=
  Measure.ae_ae_of_ae_prod h

end Nematic.RelativeDegree
