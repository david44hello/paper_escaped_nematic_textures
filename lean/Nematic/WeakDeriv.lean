-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Slices

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Nematic.Cylinder

/-- A smooth test of integral zero has a smooth primitive compactly supported
in the same open interval. -/
theorem WeakDeriv.exists_primitive {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ht : tsupport f ⊆ Ioo 0 L)
    (hzero : (∫ t, f t) = 0) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Ioo 0 L ∧ deriv η = f := by
  let η := fun z : ℝ => ∫ t in (0 : ℝ)..z, f t
  have hd : deriv η = f := by
    funext z
    exact intervalIntegral.deriv_integral_right (hf.continuous.intervalIntegrable 0 z)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have hs : ContDiff ℝ ∞ η := by
    rw [contDiff_infty_iff_deriv, hd]
    exact ⟨intervalIntegral.differentiable_integral_of_continuous hf.continuous, hf⟩
  -- Adjoin an interior point so that the extrema exist even for the zero test.
  obtain ⟨p, hp⟩ := Set.nonempty_Ioo.mpr hL
  let K := insert p (tsupport f)
  have hK : IsCompact K := hc.isCompact.insert p
  have hKL : K ⊆ Ioo 0 L := insert_subset hp ht
  have hFK : Function.support f ⊆ K := (subset_tsupport f).trans (subset_insert _ _)
  obtain ⟨a, ha⟩ := hK.exists_isLeast ⟨p, mem_insert _ _⟩
  obtain ⟨b, hb⟩ := hK.exists_isGreatest ⟨p, mem_insert _ _⟩
  have hsub : Function.support η ⊆ Icc a b := by
    intro z hz
    constructor
    · by_contra! hza
      have hzL : Function.support f ⊆ Ioc z L := fun t ht' =>
        ⟨hza.trans_le (ha.2 (hFK ht')), (hKL (hFK ht')).2.le⟩
      have h0L : Function.support f ⊆ Ioc 0 L := hFK.trans (hKL.trans Ioo_subset_Ioc_self)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hf.continuous.intervalIntegrable 0 z (μ := volume))
        (hf.continuous.intervalIntegrable z L)
      rw [intervalIntegral.integral_eq_integral_of_support_subset hzL,
        intervalIntegral.integral_eq_integral_of_support_subset h0L, add_eq_right] at hadd
      exact hz hadd
    · by_contra! hbz
      have h0z : Function.support f ⊆ Ioc 0 z := fun t ht' =>
        ⟨(hKL (hFK ht')).1, (hb.2 (hFK ht')).trans hbz.le⟩
      exact hz ((intervalIntegral.integral_eq_integral_of_support_subset h0z).trans hzero)
  refine ⟨η, hs, HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub,
    (closure_minimal hsub isClosed_Icc).trans ?_, hd⟩
  exact fun _ hz => ⟨(hKL ha.1).1.trans_le hz.1, hz.2.trans_lt (hKL hb.1).2⟩

/-- An integrable function whose distributional derivative vanishes on
the open cylinder axis is almost everywhere constant there. -/
theorem weak_constancy (L : ℝ) (hL : 0 < L) : WeakConstancy L := by
  intro g hg hweak
  -- Fix a unit-mass test supported strictly inside the interval.
  let B : ContDiffBump (L / 2) := ⟨L / 8, L / 4, by positivity, by linarith⟩
  let ρ := B.normed volume
  have hρ : ContDiff ℝ ∞ ρ := B.contDiff_normed
  have hρc : HasCompactSupport ρ := B.hasCompactSupport_normed
  have hρt : tsupport ρ ⊆ Ioo 0 L := by
    unfold ρ
    rw [B.tsupport_normed_eq, Real.closedBall_eq_Icc]
    change Icc (L / 2 - L / 4) (L / 2 + L / 4) ⊆ Ioo 0 L
    intro z hz
    constructor <;> linarith [hz.1, hz.2]
  have hρ1 : (∫ z, ρ z) = 1 := B.integral_normed
  let c := ∫ z, ρ z * g z ∂dz L
  refine ⟨c, ?_⟩
  have hc : Integrable (fun _ => c) (dz L) := by
    unfold dz
    exact integrable_const c
  have hgc : Integrable (fun z => g z - c) (dz L) := hg.sub hc
  have hvan : ∀ᵐ z ∂dz L, z ∈ Ioo (0 : ℝ) L → g z - c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hgc.locallyIntegrable.locallyIntegrableOn _)
    intro φ hφ hφc hφt
    -- Subtract the mass of φ times ρ to obtain a test that is a derivative.
    let m := ∫ z, φ z
    let f := fun z => φ z - m * ρ z
    have hf : ContDiff ℝ ∞ f := hφ.sub (contDiff_const.mul hρ)
    have hfc : HasCompactSupport f := hφc.sub (hρc.mul_left (f := fun _ => m))
    have hft : tsupport f ⊆ Ioo 0 L :=
      (tsupport_sub φ (fun z => m * ρ z)).trans
        (union_subset hφt (tsupport_mul_subset_right.trans hρt))
    have hφi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφc
    have hρi : Integrable ρ volume := B.integrable_normed
    have hzero : (∫ z, f z) = 0 := by
      unfold f
      rw [integral_sub hφi (hρi.const_mul m), integral_const_mul, hρ1, mul_one]
      exact sub_self m
    obtain ⟨η, hη, hηc, hηt, hd⟩ := WeakDeriv.exists_primitive hL hf hfc hft hzero
    have h := hweak η hη hηc hηt
    have hφg : Integrable (fun z => φ z * g z) (dz L) :=
      hg.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have hρg : Integrable (fun z => ρ z * g z) (dz L) :=
      hg.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hρ.continuous hρc
    simp only [hd, f, sub_mul, mul_assoc] at h
    rw [integral_sub hφg (hρg.const_mul m), integral_const_mul] at h
    have hmass : (∫ z, φ z ∂dz L) = m :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
        image_eq_zero_of_notMem_tsupport (mt (@hφt z) hz)
    have hφdz : Integrable φ (dz L) := hφi.restrict
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub hφg (hφdz.mul_const c), integral_mul_const, hmass]
    exact h
  filter_upwards [hvan, ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ioo (0 : ℝ) L) measurableSet_Ioo] with z hz hzL
  exact sub_eq_zero.mp (hz hzL)

end Nematic.Cylinder
