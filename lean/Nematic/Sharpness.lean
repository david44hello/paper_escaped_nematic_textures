-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Minimizers
public import Nematic.SharpnessTrials
public import Nematic.SharpnessDomain
public import Nematic.SharpnessCylinder
public import Nematic.SharpnessSlab

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology

namespace Nematic.Sharpness

/-- Continuity for each fixed competitor includes the critical field in the
stable range, even when the subcritical result is stated with strict inequality. -/
theorem negativeFields_eq {D : Body} {A : Set Director} {K W b : ℝ}
    (hb : 0 ≤ b)
    (below : ∀ h < b, IsLeast (fieldValues D A K K K K W h) 0)
    (above : ∀ h > b, ∃ d ∈ A, d.total D K K K K W h < 0) :
    negativeFields D A K W = Ioi b := by
  ext h
  constructor
  · rintro ⟨_, d, hd, he⟩
    change b < h
    by_contra! hle
    have hc : Continuous (fun r => d.total D K K K K W r) := by
      unfold Director.total
      fun_prop
    have hn := (hc.continuousWithinAt (s := Iio h) (x := h)).eventually
      (gt_mem_nhds he)
    obtain ⟨r, hr, hneg⟩ := (Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[<] h, r < h) hn).exists
    exact (not_lt_of_ge ((below r (hr.trans_le hle)).2 ⟨d, hd, rfl⟩)) hneg
  · intro hh
    exact ⟨hb.trans (le_of_lt hh), above h hh⟩

theorem onset_of_interval {D : Body} {A : Set Director} {K W b : ℝ}
    (he : negativeFields D A K W = Ioi b) :
    onset D A K W = b := by
  rw [onset, he, csInf_Ioi]

section

variable {D : Body} [NeZero D.σ] {K W : ℝ}

private theorem intervals_of_trials (hc : Published.Chain D) (hr : Published.Rigidity D)
    (hg : Published.ConstantTraceMinors D) (hd : Published.DirichletBound D)
    (hk : 0 < K) (hW : 0 < W)
    (high : ∀ h : ℝ,
      (K * firstDirichlet D.region < h →
        ∃ d ∈ strongClass D, d.total D K K K K 0 h < 0) ∧
      (K * firstRobin D (W/K) < h →
        ∃ d ∈ weakClass D, d.total D K K K K W h < 0)) :
    negativeFields D (strongClass D) K 0 = Ioi (K * firstDirichlet D.region) ∧
    negativeFields D (weakClass D) K W = Ioi (K * firstRobin D (W/K)) := by
  have low (h : ℝ) := field_minimizers D hc hr hg hd K K K K W h hk hk hk hk
    (by rw [min_self]; linarith) hW
  simp only [kmin_equal, kpw_equal] at low
  have hd0 : 0 ≤ firstDirichlet D.region :=
    HubbardCoexistence.Phys.FreeDomain.dirichletEig_nonneg le_rfl _
  exact ⟨negativeFields_eq (mul_nonneg hk.le hd0)
      (fun h hh => ((low h).1 hh).1) (fun h => (high h).1),
    negativeFields_eq (mul_nonneg hk.le (robin_nonneg D (div_nonneg hW.le hk.le)))
      (fun h hh => ((low h).2 hh).1) (fun h => (high h).2)⟩

/-- Theorem 3(a) for equal constants. The set of fields giving strict
improvement is open at the threshold in both anchoring regimes. -/
theorem sharp_intervals (hc : Published.Chain D) (hr : Published.Rigidity D)
    (hg : Published.ConstantTraceMinors D) (hd : Published.DirichletBound D)
    (hk : 0 < K) (hW : 0 < W)
    (ed : Published.Eigenmode D 0 (firstDirichlet D.region) True)
    (er : Published.Eigenmode D (W/K) (firstRobin D (W/K)) False) :
    negativeFields D (strongClass D) K 0 = Ioi (K * firstDirichlet D.region) ∧
    negativeFields D (weakClass D) K W = Ioi (K * firstRobin D (W/K)) := by
  exact intervals_of_trials hc hr hg hd hk hW (fun h => sharp_thresholds D K W h hk hc ed er)

/-- The nonlinear onset, defined by the actual total energies. -/
theorem sharp_onsets (hc : Published.Chain D) (hr : Published.Rigidity D)
    (hg : Published.ConstantTraceMinors D) (hd : Published.DirichletBound D)
    (hk : 0 < K) (hW : 0 < W)
    (ed : Published.Eigenmode D 0 (firstDirichlet D.region) True)
    (er : Published.Eigenmode D (W/K) (firstRobin D (W/K)) False) :
    onset D (strongClass D) K 0 = K * firstDirichlet D.region ∧
    onset D (weakClass D) K W = K * firstRobin D (W/K) := by
  obtain ⟨hs, hw⟩ := sharp_intervals hc hr hg hd hk hW ed er
  exact ⟨onset_of_interval hs, onset_of_interval hw⟩

/-- The unit scalar and its trace follow by applying cosine to zero. -/
def oneScalar : Scalar := ⟨fun _ => 1, fun _ _ => 0, fun _ => 1⟩

omit [NeZero D.σ] in
theorem oneScalar_H1 (hc : Published.Chain D) : oneScalar.H1 D := by
  simpa [oneScalar, Scalar.cosine] using (hc _ (zero_scalar D) 0).2

/-- Half a turn in the tilt plane gives the opposite unit vector in a
positively oriented frame. -/
def downward : Director := tilted oneScalar π

theorem downward_uniform (D : Body) : downward.uniform D (-1) := by
  constructor
  · filter_upwards with x
    constructor
    · funext i
      fin_cases i <;> simp [Director.n, downward, tilted, oneScalar, tiltFrame, Frame.axis, axial]
    · simp [downward, tilted, oneScalar, tiltJet, Jet.grad]
  · filter_upwards with x
    simp [downward, tilted, oneScalar, axial]

omit [NeZero D.σ] in
theorem vertical_admissible (hc : Published.Chain D) :
    vertical ∈ strongClass D ∧ vertical ∈ weakClass D ∧ downward ∈ weakClass D := by
  have hu : vertical.H1 D := by
    constructor
    · intro i
      fin_cases i <;>
        simp [Director.component, vertical, Director.n, Frame.axis, Director.G, Frame.lab,
          Jet.matrix, axial, Matrix.mul_apply, Fin.sum_univ_succ] <;>
        first | exact zero_scalar D | exact oneScalar_H1 hc
    · filter_upwards with x
      simp [vertical, axial]
  have hj : FiniteJet D.μ vertical.jet := by
    constructor <;> exact MemLp.zero'
  exact ⟨⟨hu, hj, (vertical_uniform D).2⟩, ⟨hu, hj⟩,
    tilt_H1 (oneScalar_H1 hc) hc π, tilt_finite (oneScalar_H1 hc) hc π⟩

theorem downward_not_strong (D : Body) [NeZero D.σ] : ¬ downward.strong D := by
  intro hs
  obtain ⟨x, hx, hy⟩ := ((downward_uniform D).2.and hs).exists
  have h := congrFun (hx.symm.trans hy) 2
  norm_num [axial] at h

/-- Explicit minimizing directors for the full anisotropic range of Theorem 3(a).
The downward state is excluded by the strong boundary condition. -/
theorem vertical_minimizers (hc : Published.Chain D) (hr : Published.Rigidity D)
    (hg : Published.ConstantTraceMinors D) (hd : Published.DirichletBound D)
    (s t k q W h : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hq : 0 < q) (hqt : q < 2*min s t) (hW : 0 < W) :
    (h < kmin s t k * firstDirichlet D.region →
      vertical ∈ strongClass D ∧
      IsMinOn (fun d : Director => d.total D s t k q 0 h) (strongClass D) vertical) ∧
    (h < kpw s t k q * firstRobin D (W/kpw s t k q) →
      vertical ∈ weakClass D ∧ downward ∈ weakClass D ∧
      IsMinOn (fun d : Director => d.total D s t k q W h) (weakClass D) vertical ∧
      IsMinOn (fun d : Director => d.total D s t k q W h) (weakClass D) downward) := by
  obtain ⟨vs, vw, dw⟩ := vertical_admissible hc
  obtain ⟨lowD, lowR⟩ := field_minimizers D hc hr hg hd s t k q W h hs ht hk hq hqt hW
  constructor
  · intro hlt
    refine ⟨vs, fun d hd' => ?_⟩
    simp only [Set.mem_ofPred_eq, ((lowD hlt).2 vertical vs).mpr (vertical_uniform D)]
    exact (lowD hlt).1.2 ⟨d, hd', rfl⟩
  · intro hlt
    obtain ⟨hl, he⟩ := lowR hlt
    refine ⟨vw, dw, fun d hd' => ?_, fun d hd' => ?_⟩
    · simp only [Set.mem_ofPred_eq, (he vertical vw).mpr (Or.inl (vertical_uniform D))]
      exact hl.2 ⟨d, hd', rfl⟩
    · simp only [Set.mem_ofPred_eq, (he downward dw).mpr (Or.inr (downward_uniform D))]
      exact hl.2 ⟨d, hd', rfl⟩

/-- On a nonempty open domain the upper bounds follow from the defining
infima, without either eigenfunction-existence input. -/
theorem variational_intervals (ho : IsOpen D.region) (hne : D.region.Nonempty)
    (hc : Published.Chain D) (hr : Published.Rigidity D)
    (hg : Published.ConstantTraceMinors D) (hd : Published.DirichletBound D)
    (hk : 0 < K) (hW : 0 < W) :
    negativeFields D (strongClass D) K 0 = Ioi (K * firstDirichlet D.region) ∧
    negativeFields D (weakClass D) K W = Ioi (K * firstRobin D (W/K)) := by
  exact intervals_of_trials hc hr hg hd hk hW (variational_trials ho hne hc hk W)

theorem variational_onsets (ho : IsOpen D.region) (hne : D.region.Nonempty)
    (hc : Published.Chain D) (hr : Published.Rigidity D)
    (hg : Published.ConstantTraceMinors D) (hd : Published.DirichletBound D)
    (hk : 0 < K) (hW : 0 < W) :
    onset D (strongClass D) K 0 = K * firstDirichlet D.region ∧
    onset D (weakClass D) K W = K * firstRobin D (W/K) := by
  obtain ⟨hs, hw⟩ := variational_intervals ho hne hc hr hg hd hk hW
  exact ⟨onset_of_interval hs, onset_of_interval hw⟩

end

variable {D B : Body}

/-- For each anchoring class there is a negative-energy director exactly
above the critical value, with no strict improvement at equality. -/
theorem physical_intervals (hD : Genuine D) (a : ScalarInputs D) {K W : ℝ}
    (hk : 0 < K) (hW : 0 < W) :
    negativeFields D (strongClass D) K 0 = Ioi (K * dirichletLambda D.region D.ν) ∧
    negativeFields D (weakClass D) K W = Ioi (K * robinLambda D.region D.ν (W/K)) := by
  have := hD.area_ne_zero
  rw [hD.dirichlet_eq a.dirichlet, hD.robin_eq]
  exact variational_intervals hD.isOpen hD.connected.nonempty a.chain hD.rigidity hD.minors
    a.dirichlet hk hW

/-- Theorem 3(a), exact infima in the physical variable h = χₐ H² for
equal elastic constants, using normalized surface area. -/
theorem physical_onsets (hD : Genuine D) (a : ScalarInputs D) {K W : ℝ}
    (hk : 0 < K) (hW : 0 < W) :
    onset D (strongClass D) K 0 = K * dirichletLambda D.region D.ν ∧
    onset D (weakClass D) K W = K * robinLambda D.region D.ν (W/K) := by
  obtain ⟨hs, hw⟩ := physical_intervals hD a hk hW
  exact ⟨onset_of_interval hs, onset_of_interval hw⟩

/-- The same equal-volume ball minimizes both nonlinear onset fields for
equal constants. Neither part assumes existence of a first eigenmode. -/
theorem ball_onsets (hD : Genuine D) (hB : Genuine B) (aD : ScalarInputs D)
    (aB : ScalarInputs B) (h : BosselDaners)
    {r : ℝ} (hr : 0 < r) (hball : B.region = Metric.ball (0 : Space) r)
    (hv : volume B.region = volume D.region)
    {K W : ℝ} (hk : 0 < K) (hW : 0 < W) :
    onset B (strongClass B) K 0 ≤ onset D (strongClass D) K 0 ∧
    onset B (weakClass B) K W ≤ onset D (weakClass D) K W := by
  obtain ⟨ds, dw⟩ := physical_onsets hD aD hk hW
  obtain ⟨bs, bw⟩ := physical_onsets hB aB hk hW
  rw [ds, dw, bs, bw]
  exact ball_bounds hD hB aD.dirichlet aB.dirichlet h hr hball hv hk hk hW

end Nematic.Sharpness
