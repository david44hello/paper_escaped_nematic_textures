-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.ColloidSphere
public import Nematic.Connections

@[expose] public section

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Real Topology ContDiff
namespace Nematic
namespace Colloid

/-! Theorem 2(b) of Escaped nematic textures and calibrations.
See `theorem2b`, `sphere_bounds` and `satellite`. -/

def sphereFlux (d : Director) (c : Space) (r : ℝ) :=
  r^2 * ∫ u : Direction, inner ℝ (current d (ray c r u)) (u : Space) ∂area

variable {deg : Degree} {P : Surface} {d : Director} {A : Finset Space}
  {charge : Space → ℤ} {g : ℕ} {c a : Space} {R D r s t k q : ℝ}

theorem sphere_regular (hs : P.body.region = ball c R) (hR : 0 < R)
    (he : ClearAnnulus A c R D) (hr : r ∈ Ioo R D) {x : Space} (hx : x ∈ sphere c r) :
    x ∈ P.ext.region \ (A : Set Space) := by
  rw [mem_sphere] at hx
  refine ⟨?_, fun ha => he x ha (hx.symm ▸ hr)⟩
  change x ∉ closure P.body.region
  rw [hs, closure_ball c hR.ne', mem_closedBall, hx]
  exact not_le.mpr hr.1

theorem intermediate_flux (hdeg : DegreeFormula deg) (hn : Texture P d A)
    (hs : P.body.region = ball c R) (hR : 0 < R) (he : ClearAnnulus A c R D)
    (hr : r ∈ Ioo R D) : sphereFlux d c r = 4 * π := by
  have hr0 := hR.trans hr.1
  have hreg {x : Space} (hx : x ∈ sphere c r) := sphere_regular hs hR he hr hx
  have ho : IsOpen (P.ext.region \ (A : Set Space)) :=
    isClosed_closure.isOpen_compl.sdiff A.finite_toSet.isClosed
  have hunit (x : Space) : ‖(WithLp.toLp 2 (d.n x) : Space)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2]
    simpa [Fin.sum_univ_succ, Real.norm_eq_abs, add_assoc] using unit d x
  have hf := hdeg d.n c r hr0 (fun x _ => hunit x) (fun _ hx =>
    hn.smooth.contDiffAt (ho.mem_nhds (hreg hx)))
  rw [intermediate_degree hdeg hn hs hR he hr, Int.cast_one, mul_one] at hf
  rw [← hf, sphereFlux]
  apply congrArg (r^2 * ·)
  apply integral_congr_ae
  filter_upwards with u
  rw [current_eq_bcl hn (hreg (mem_sphere.mpr (ray_dist c hr0 u)))]

/-- Flux through a sphere is bounded by its integrated current mass. -/
theorem sphere_flux_le (c : Space) (r : ℝ) (d : Director)
    (hi : Integrable (fun u => ‖current d (ray c r u)‖) area) :
    sphereFlux d c r ≤ r^2 * ∫ u, ‖current d (ray c r u)‖ ∂area := by
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  apply le_trans (Real.le_norm_self _)
  apply le_trans (norm_integral_le_integral_norm _)
  refine integral_mono_of_nonneg (.of_forall (fun _ => norm_nonneg _)) hi ?_
  filter_upwards with u
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (by rw [direction_norm, mul_one])

theorem length_bound (hdeg : DegreeFormula deg) (hn : Texture P d A)
    (hs : P.body.region = ball c R) (hR : 0 < R) (hD : R < D)
    (he : ClearAnnulus A c R D) : D - R ≤ lengthExt P d := by
  let F := P.ext.region.indicator (fun x => ‖current d x‖)
  have hm : MeasurableSet P.ext.region := isClosed_closure.measurableSet.compl
  have hf : Integrable F := by
    apply (integrable_indicator_iff hm).mpr
    simp only [norm_current]
    exact mass_integrable hn.finite
  rw [lengthExt, le_div_iff₀ (by positivity), mul_comm, Body.μ, ← integral_indicator hm]
  refine polar_lower hf (fun x => indicator_nonneg (fun _ _ => norm_nonneg _) x)
    (c := c) hR hD (by positivity) ?_
  intro r hr hi
  have h : (fun u => F (ray c r u)) = fun u => ‖current d (ray c r u)‖ := by
    funext u
    exact indicator_of_mem (sphere_regular hs hR he hr
      (mem_sphere.mpr (ray_dist c (hR.trans hr.1) u))).1 _
  rw [h] at hi
  rw [h, ← intermediate_flux hdeg hn hs hR he hr]
  exact sphere_flux_le c r d hi

/-- Theorem 2(b), arbitrary genus. The argument works for every real
saddle-splay constant q, with the comparison parameter in the Ericksen
interval. The ratio hypothesis has precisely the pointwise 6D form. -/
theorem theorem2b (hn : Texture P d A) (hl : LocalDegrees deg d A charge)
    (hg : GaussBonnet deg P g) (ht : NullTrace P d)
    (hs : 0 < s) (htw : 0 < t) (hk : 0 < k) (q : ℝ) :
    (∑ a ∈ A, charge a) = (g : ℤ) - 1 ∧
    q * P.meanIntegral ≤ d.elastic P.ext s t k q ∧
    sSup (comparison P d s t k q '' Icc 0 (2 * min s t)) ≤ d.elastic P.ext s t k q :=
  ⟨charge_sum hn hl hg, curvature_bound hn.finite hn.anchored ht hs htw hk q,
    envelope hn.finite hn.anchored ht hs htw q (fun r hr => (ratio_exact s t k r hs htw hk hr).1)⟩

theorem sphere_energy (hdeg : DegreeFormula deg) (hg : GaussBonnet deg P g) (hn : Texture P d A)
    (ht : NullTrace P d) (hs : 0 < s) (htw : 0 < t) (hk : 0 < k) (q : ℝ)
    (hb : P.body.region = ball c R) (hR : 0 < R) :
    4 * π * q * R ≤ d.elastic P.ext s t k q := by
  have h := curvature_bound hn.finite hn.anchored ht hs htw hk q
  rw [ball_meanIntegral hdeg hg hb hR] at h
  linarith only [h]

/-- Theorem 2(b), round particle. Defects on the outer sphere and
arbitrary additional defects farther out are allowed. -/
theorem sphere_bounds (hdeg : DegreeFormula deg) (hg : GaussBonnet deg P g)
    (hn : Texture P d A) (ht : NullTrace P d)
    (hs : 0 < s) (htw : 0 < t) (hk : 0 < k) (q : ℝ)
    (hb : P.body.region = ball c R) (hR : 0 < R) (hD : R < D)
    (he : ClearAnnulus A c R D) :
    4 * π * q * R ≤ d.elastic P.ext s t k q ∧ D - R ≤ lengthExt P d :=
  ⟨sphere_energy hdeg hg hn ht hs htw hk q hb hR, length_bound hdeg hn hb hR hD he⟩

/-- A single satellite necessarily has charge -1. Its distance from
the center supplies the outer radius, without any extra annulus input. -/
theorem satellite (hdeg : DegreeFormula deg) (hg : GaussBonnet deg P g)
    (hn : Texture P d {a}) (hl : LocalDegrees deg d {a} charge) (ht : NullTrace P d)
    (hs : 0 < s) (htw : 0 < t) (hk : 0 < k) (q : ℝ)
    (hb : P.body.region = ball c R) (hR : 0 < R) :
    charge a = -1 ∧ R < dist a c ∧
    4 * π * q * R ≤ d.elastic P.ext s t k q ∧ dist a c - R ≤ lengthExt P d := by
  have hout : a ∉ closure P.body.region := hn.defects a (by simp)
  rw [hb, closure_ball c hR.ne', mem_closedBall, not_le] at hout
  have hcharge := charge_sum hn hl hg
  rw [ball_genus hdeg hg hb hR] at hcharge
  refine ⟨by simpa using hcharge, hout, sphere_bounds hdeg hg hn ht hs htw hk q hb hR hout ?_⟩
  intro b h
  rw [Finset.mem_singleton.mp h]
  exact fun hmem => lt_irrefl _ hmem.2

end Colloid
end Nematic
