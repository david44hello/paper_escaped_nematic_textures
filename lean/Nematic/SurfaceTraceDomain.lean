-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SurfaceTraceMixed

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Matrix ContDiff Real
namespace Nematic.SurfaceTrace
open Colloid Global

/-! The geometry of a genuine smooth inclusion. The signed defining
function may be chosen to be signed distance in a collar and cut off to
nonzero constants on the two sides. Its gradient need only be normalized
on the boundary. -/

/-- Smooth lift of the shifted normal. It need not be sphere-valued away
from the particle. -/
structure Lift (P : Surface) (c : Coord) (F : Space → Coord) : Prop where
  test : ∀ i, Test (fun x => F x i)
  eq : ∀ x ∈ frontier P.body.region, ∀ i, F x i + c i = P.body.ν x i

variable {P : Surface} {d : Director} {A : Finset Space} {c : Coord} {F : Space → Coord}

theorem Lift.smooth (h : Lift P c F) : ContDiff ℝ ∞ F :=
  contDiff_pi.mpr fun i => (h.test i).smooth

theorem Particle.lift (h : Particle P) (c : Coord) : ∃ F, Lift P c F := by
  obtain ⟨ρ, hρ, -, hν⟩ := h.defining
  obtain ⟨χ, hχ, hone⟩ := cutoff P.bounded.isCompact_closure
  refine ⟨fun x i => (diff i ρ x - c i) * χ x, ?_, ?_⟩
  · intro i
    have hs : ContDiff ℝ ∞ (diff i ρ) :=
      (hρ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact ⟨(hs.sub contDiff_const).mul hχ.smooth, hχ.compact.mul_left⟩
  · intro x hx i
    have h₁ : χ x = 1 := (hone x hx.1).self_of_nhds
    simp [h₁, hν x hx]

theorem Particle.green (h : Particle P) : Green P.ext := by
  intro φ hp i
  have hh := (h.gauss φ hp i).2
  rw [← h.area] at hh
  exact hh

theorem Particle.integrable_normal_test (h : Particle P) {φ : Space → ℝ} (hp : Test φ)
    (i : Fin 3) : Integrable (fun x => φ x * P.ext.ν x i) P.body.σ := by
  rw [h.area]
  exact (h.gauss φ hp i).1

/-- Test the scalar surface measures against the opposite unit normal.
Summing gives the constant one, hence finite surface area. -/
theorem Particle.finite (h : Particle P) : IsFiniteMeasure P.body.σ := by
  obtain ⟨N, hN⟩ := h.lift 0
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
  have hi (i : Fin 3) := h.integrable_normal_test (hN.test i) i
  apply ((integrable_finsetSum Finset.univ (fun i _ => hi i)).neg).congr
  filter_upwards [P.supported] with x hx
  have he (i : Fin 3) : N x i = (P.basis x).axis i := by
    simpa [P.axis x hx] using hN.eq x hx i
  simp [Surface.ext, P.axis x hx, he, Fin.sum_univ_succ, ← sq, ← add_assoc, (P.basis x).unit]

theorem Particle.integrable (h : Particle P) {f : Space → ℝ} (hf : Continuous f) :
    Integrable f P.body.σ := by
  let _ := h.finite
  obtain ⟨χ, hχ, hone⟩ := cutoff P.bounded.isCompact_closure
  refine ((hf.mul hχ.smooth.continuous).integrable_of_hasCompactSupport
    hχ.compact.mul_left).congr ?_
  filter_upwards [P.supported] with x hx
  simp [(hone x hx.1).self_of_nhds]

theorem Particle.edge_term (h : Particle P) (hF : Lift P c F) (i j a b : Fin 3) :
    Integrable (fun x => (F x j + c j) * diff a (fun y => F y i) x * P.ext.ν x b)
      P.body.σ :=
  h.integrable_normal_test
    ⟨((hF.test j).smooth.add contDiff_const).mul ((hF.test i).partial a).smooth,
      ((hF.test i).partial a).compact.mul_left⟩ b

theorem exterior_open (P : Surface) : IsOpen P.ext.region :=
  isClosed_closure.isOpen_compl

theorem regular_open (P : Surface) (A : Finset Space) :
    IsOpen (P.ext.region \ (A : Set Space)) :=
  (exterior_open P).sdiff A.finite_toSet.isClosed

theorem derivative_lp (hn : Texture P d A) (i j : Fin 3) :
    MemLp (fun x => d.G x i j) 2 P.ext.μ := by
  have hm : AEStronglyMeasurable (fun x => d.G x i j) P.ext.μ := by
    apply (measurable_fderiv_apply_const ℝ (fun x => d.n x i) (axisVector j)).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (μ := volume) (exterior_open P).measurableSet,
      ae_restrict_of_ae (A.finite_toSet.countable.ae_notMem volume)] with x hx ha
    exact (hn.gradient x ⟨hx, ha⟩ i j).symm
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine hn.finite.grad.mono' (hm.pow 2) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← (d.frame x).lab_grad]
  change (d.G x i j) ^ 2 ≤ ∑ a, ∑ b, (d.G x a b) ^ 2
  exact (Finset.single_le_sum (f := fun b => (d.G x i b) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, (d.G x a b) ^ 2)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i))

theorem shifted_lp (hn : Texture P d A) {K : Set Space}
    (hk : IsCompact K) (hc : ∀ x ∉ K, d.n x = c) (i : Fin 3) :
    MemLp (shifted d c i) 2 P.ext.μ := by
  have hmeas : AEStronglyMeasurable (shifted d c i) P.ext.μ := by
    have he : P.ext.region =ᵐ[volume] P.ext.region \ (A : Set Space) := by
      filter_upwards [A.finite_toSet.countable.ae_notMem volume] with x hx
      simp [hx]
    rw [Body.μ, Measure.restrict_congr_set he]
    exact (((continuous_apply i).comp_continuousOn hn.smooth.continuousOn).sub
      continuousOn_const).aestronglyMeasurable (regular_open P A).measurableSet
  have hs : HasCompactSupport (shifted d c i) := by
    apply HasCompactSupport.of_support_subset_isCompact hk
    intro x hx
    exact Classical.byContradiction fun h => hx (sub_eq_zero.mpr (congrFun (hc x h) i))
  refine hs.memLp_of_bound (μ := volume.restrict P.ext.region) hmeas (1 + ‖c i‖) ?_
  filter_upwards with x
  apply (norm_sub_le _ _).trans
  rw [Real.norm_eq_abs]
  exact add_le_add_left (Pullback.component_le (d.frame x).unit i) _

/-- Continuity up to the particle gives the actual zero trace of the
difference. No condition is imposed on the separate field d.tr. -/
theorem trace_zero (hn : Texture P d A) (hF : Lift P c F) (i : Fin 3)
    {x : Space} (hx : x ∈ frontier P.ext.region) :
    Tendsto (shifted d c i - (fun y => F y i)) (𝓝[P.ext.region] x) (𝓝 0) := by
  have h : x ∈ frontier P.body.region := by
    change x ∈ frontier (closure P.body.region)ᶜ at hx
    rw [frontier_compl] at hx
    exact frontier_closure_subset hx
  have hA : x ∉ (A : Set Space) := fun ha => hn.defects x ha h.1
  have hc : x ∉ P.body.region := by
    rw [frontier, P.open_region.interior_eq] at h
    exact h.2
  have hsub : 𝓝[P.ext.region] x ≤ 𝓝[P.body.regionᶜ \ (A : Set Space)] x := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (A.finite_toSet.isClosed.isOpen_compl.mem_nhds hA)] with y hy hy'
    exact ⟨fun he => hy (subset_closure he), hy'⟩
  have hlim : Tendsto (fun y => d.n y i) (𝓝[P.ext.region] x) (𝓝 (d.n x i)) :=
    ((continuous_apply i).comp_continuousOn hn.continuous x ⟨hc, hA⟩).mono_left hsub
  have h0 : d.n x i - c i - F x i = 0 := by
    rw [hn.anchored h, ← hF.eq x h i]
    ring
  rw [← h0]
  exact (hlim.sub_const (c i)).sub ((hF.test i).smooth.continuous.continuousWithinAt)

theorem component_approx (hn : Texture P d A) (hd : ZeroDensity P.ext.region)
    {K : Set Space} (hk : IsCompact K) (hc : ∀ x ∉ K, d.n x = c)
    (hF : Lift P c F) (i : Fin 3) :
    ∃ u, Approx P.ext (shifted d c i) (fun j x => d.G x i j) (fun x => F x i) u := by
  have hm : ∀ᵐ x ∂P.ext.σ, x ∉ P.ext.region :=
    P.supported.mono fun _ hx he => he hx.1
  refine approximate hd hm (hF.test i) ?_ (fun _ hx => trace_zero hn hF i hx)
  have hs {x : Space} (hx : x ∈ P.ext.region \ (A : Set Space)) :
      DifferentiableAt ℝ (fun y => d.n y i) x :=
    ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp_contDiffOn hn.smooth).differentiableOn
      (by simp) |>.differentiableAt ((regular_open P A).mem_nhds hx)
  have he := (hF.test i).smooth.differentiable (by simp)
  refine interior_of_smooth_off (exterior_open P) A.finite_toSet.countable
    ((shifted_lp hn hk hc i).sub ((hF.test i).lp _))
    (fun j => (derivative_lp hn i j).sub (((hF.test i).partial j).lp _))
    (fun x hx => ((hs hx).sub_const (c i)).sub (he x)) ?_
  intro x hx j
  have hdiff : DifferentiableAt ℝ (shifted d c i) x := (hs hx).sub_const (c i)
  simp only [Pi.sub_apply, diff, fderiv_sub hdiff (he x),
    hn.gradient x hx i j, axisVector]
  unfold shifted
  simp [fderiv_sub_const]

/-- The exterior Sobolev statement uses n minus its far constant. Its
boundary trace is n minus the same constant, evaluated on the actual rim. -/
theorem sobolev (hp : Particle P) (hn : Texture P d A) (hd : ZeroDensity P.ext.region)
    {K : Set Space} (hk : IsCompact K) (hc : ∀ x ∉ K, d.n x = c) (i : Fin 3) :
    (Scalar.mk (shifted d c i) (fun x j => d.G x i j) (shifted d c i)).H1 P.ext := by
  obtain ⟨F, hF⟩ := hp.lift c
  obtain ⟨u, hu⟩ := component_approx hn hd hk hc hF i
  have he : (fun x => F x i) =ᵐ[P.ext.σ] shifted d c i := by
    filter_upwards [P.supported] with x hx
    rw [shifted, hn.anchored hx, ← hF.eq x hx i, add_sub_cancel_right]
  let _ := hp.finite
  have hmem : MemLp (fun x => F x i) 2 P.body.σ :=
    (hF.test i).smooth.continuous.memLp_of_hasCompactSupport (hF.test i).compact
  obtain ⟨hv, -, hg, ht⟩ := hu.h1 hp.green hmem
  refine ⟨hv, hmem.ae_eq he, hg, fun φ hφ hs j => (ht φ hφ hs j).trans ?_⟩
  apply integral_congr_ae
  filter_upwards [he] with x hx
  exact congrArg (fun z => z * φ x * P.ext.ν x j) hx

end Nematic.SurfaceTrace
