-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SurfaceTraceSphere

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Matrix ContDiff Real
namespace Nematic.SurfaceTrace
open Colloid Global

/-! Theorem 2(b), Step 2.2, with a smooth particle and normalized degree.
The results include the integrability and nondegeneracy assertions separately
from the numerical bounds. For a sphere, its degree fixes the total curvature. -/

variable {P : Surface} {d : Director} {deg : Degree} {A : Finset Space}
  {charge : Space → ℤ} {g : ℕ} {c a : Space} {R D s t k : ℝ}

theorem facts (hp : Particle P) (hd : ZeroDensity P.ext.region)
    (hdeg : DegreeFormula deg) (hn : Texture P d A) (hl : LocalDegrees deg d A charge)
    (hz : ∀ a ∈ A, charge a ≠ 0) : Facts deg P d A charge := by
  have ht := nullTrace hp hd hn
  refine ⟨fun z _ hr => radial_degree hdeg z hr, hl, hz, hp.finite, hp.area_pos,
    hp.gauss_integrable, hp.mean_integrable, hp.normal_integrable,
    hp.trace_integrable hn.anchored, flux_integrable hp hn.anchored, null_integrable hn,
    hn.finite.energy, ?_, ?_, ht, null_integral hn.anchored ht⟩
  · simp only [norm_current]
    exact mass_integrable hn.finite
  · obtain ⟨K, hk, v, hv⟩ := hn.far
    exact ⟨v, K, hk, hv, sobolev hp hn hd hk hv⟩

/-- General connected closed particle of genus g. -/
theorem theorem2b (hp : Particle P) (hd : ZeroDensity P.ext.region)
    (hdeg : DegreeFormula deg) (hb : BoundaryDegree deg P.body) (hg : TotalCurvature P g)
    (hn : Texture P d A) (hl : LocalDegrees deg d A charge) (hz : ∀ a ∈ A, charge a ≠ 0)
    (hs : 0 < s) (htw : 0 < t) (hk : 0 < k) (q : ℝ) :
    Facts deg P d A charge ∧
    (∑ a ∈ A, charge a) = (g : ℤ) - 1 ∧
    q * P.meanIntegral ≤ d.elastic P.ext s t k q ∧
    sSup (comparison P d s t k q '' Icc 0 (2 * min s t)) ≤ d.elastic P.ext s t k q := by
  have hf := facts hp hd hdeg hn hl hz
  exact ⟨hf, Colloid.theorem2b hn hl (gaussBonnet hp hb hg) hf.null hs htw hk q⟩

/-- Any number of genuine defects, allowing defects on the outer sphere.
The genus and the sum of the local degrees require no extra hypotheses. -/
theorem sphere_bounds (ha : P.body.σ = surfaceArea P.body.region)
    (hgreen : ExteriorGauss P.body.region P.body.ν) (hd : ZeroDensity P.ext.region)
    (hdeg : DegreeFormula deg)
    (hn : Texture P d A) (hl : LocalDegrees deg d A charge) (hz : ∀ a ∈ A, charge a ≠ 0)
    (hs : 0 < s) (htw : 0 < t) (hk : 0 < k) (q : ℝ)
    (hball : P.body.region = Metric.ball c R) (hR : 0 < R) (hD : R < D)
    (he : ClearAnnulus A c R D) :
    Facts deg P d A charge ∧ (∑ a ∈ A, charge a) = -1 ∧
    4 * π * q * R ≤ d.elastic P.ext s t k q ∧ D - R ≤ lengthExt P d := by
  have hp := Particle.of_ball hball hR ha hgreen
  have hf := facts hp hd hdeg hn hl hz
  have hg := sphere_gaussBonnet hp hdeg hball hR
  exact ⟨hf, by simpa using charge_sum hn hl hg,
    Colloid.sphere_bounds hdeg hg hn hf.null hs htw hk q hball hR hD he⟩

/-- With one satellite its nonzero charge is itself a conclusion. -/
theorem satellite (ha : P.body.σ = surfaceArea P.body.region)
    (hgreen : ExteriorGauss P.body.region P.body.ν) (hd : ZeroDensity P.ext.region)
    (hdeg : DegreeFormula deg)
    (hn : Texture P d {a}) (hl : LocalDegrees deg d {a} charge)
    (hs : 0 < s) (htw : 0 < t) (hk : 0 < k) (q : ℝ)
    (hball : P.body.region = Metric.ball c R) (hR : 0 < R) :
    Facts deg P d {a} charge ∧ charge a = -1 ∧ R < dist a c ∧
    4 * π * q * R ≤ d.elastic P.ext s t k q ∧ dist a c - R ≤ lengthExt P d := by
  have hp := Particle.of_ball hball hR ha hgreen
  have hg := sphere_gaussBonnet hp hdeg hball hR
  have h := Colloid.satellite hdeg hg hn hl (nullTrace hp hd hn) hs htw hk q hball hR
  refine ⟨facts hp hd hdeg hn hl ?_, h⟩
  intro b hb'
  rw [Finset.mem_singleton.mp hb', h.1]
  norm_num

end Nematic.SurfaceTrace
