-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SharpnessTrials
public import Nematic.RelativeDegreeData

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.Sharpness

open Cylinder RelativeDegree

/-- A bump reaches the horizontal direction at one interior point while
leaving a second point vertical. Continuity distinguishes the two even
modulo volume-null sets. -/
theorem interior_tilt {D : Body} (ho : IsOpen D.region) (hc : Published.Chain D)
    {x y : Space} (hx : x ∈ D.region) (hy : y ∈ D.region) (hxy : x ≠ y) :
    ∃ d ∈ strongClass D, d.n x 0 = 1 ∧ d.n y 0 = 0 ∧
      (∀ c : Coord, ¬ ∀ᵐ z ∂D.μ, d.n z = c) ∧ 0 < (d.component 0).mass D := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (ho.sdiff (isClosed_singleton (x := y)))
    x ⟨hx, hxy⟩
  let φ : ContDiffBump x := ⟨r/4, r/2, by positivity, by linarith⟩
  have hs : tsupport φ ⊆ D.region \ {y} := by
    rw [φ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show r/2 < r by linarith)).trans hsub
  have hx' : φ x = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hy' : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).2 rfl)
  let f := testScalar φ
  have hf : f.H1 D := testScalar_H1 ⟨φ.contDiff, φ.hasCompactSupport,
    fun _ hz => (hs hz).1⟩
  let d := tilted f (π/2)
  have ha : d ∈ strongClass D :=
    ⟨tilt_H1 hf hc _, tilt_finite hf hc _, tilt_strong (Eventually.of_forall fun _ => rfl) _⟩
  have hn (z : Space) : d.n z 0 = Real.sin (π/2 * φ z) := rfl
  have h1 : d.n x 0 = 1 := by simp [hn, hx']
  have h0 : d.n y 0 = 0 := by simp [hn, hy']
  have hcont : Continuous fun z => d.n z 0 :=
    Real.continuous_sin.comp ((continuous_const (y := π/2)).mul φ.continuous)
  have hnc (c : ℝ) (he : ∀ᵐ z ∂D.μ, d.n z 0 = c) : False := by
    have he' : EqOn (fun z => d.n z 0) (fun _ => c) D.region :=
      Measure.eqOn_open_of_ae_eq he ho hcont.continuousOn continuousOn_const
    exact one_ne_zero (h1.symm.trans ((he' hx).trans ((he' hy).symm.trans h0)))
  refine ⟨d, ha, h1, h0, fun c he => hnc (c 0) ?_, ?_⟩
  · filter_upwards [he] with z hz
    exact congrFun hz 0
  · refine lt_of_le_of_ne ((d.component 0).mass_nonneg D) ?_
    intro hz
    have ha' : d.H1 D := ha.1
    have he : ∀ᵐ z ∂D.μ, (d.n z 0)^2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun _ => sq_nonneg _))
        (ha'.1 0).1.integrable_sq).mp hz.symm
    exact hnc 0 (he.mono fun _ h => sq_eq_zero_iff.mp h)

/-- A single actual director in both classes wins at all sufficiently large
fields. The only analytic hypothesis is the scalar chain rule with trace. -/
theorem cylinder_witness {R L : ℝ} (hr : 0 < R) (hl : 0 < L)
    (hc : Published.Chain (body R L)) (K W : ℝ) :
    ∃ d ∈ strongClass (body R L), d ∈ weakClass (body R L) ∧
      (∀ c : Coord, ¬ ∀ᵐ z ∂(body R L).μ, d.n z = c) ∧
      0 < (d.component 0).mass (body R L) ∧
      ∃ b : ℝ, 0 ≤ b ∧ ∀ h > b, d.total (body R L) K K K K 0 h < 0 ∧
        d.total (body R L) K K K K W h < 0 := by
  let D := body R L
  have ho : IsOpen D.region := by
    have hp : Continuous (fun z : Space => (!₂[z 0, z 1] : Plane)) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
        (f := fun z : Space => (![z 0, z 1] : Fin 2 → ℝ))
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    exact (isOpen_Ioo.preimage (show Continuous (fun z : Space => z 2) by fun_prop)).inter
      (Metric.isOpen_ball.preimage hp)
  have haxis (a : ℝ) (ha : a ∈ Ioo 0 L) : embed (a, 0) ∈ D.region := by
    refine ⟨ha, ?_⟩
    have hz : (!₂[(embed (a, 0)) 0, (embed (a, 0)) 1] : Plane) = 0 := by
      ext i
      fin_cases i <;> rfl
    rw [hz]
    exact Metric.mem_ball_self hr
  have hxy : embed (L/3, 0) ≠ embed (2*L/3, 0) := by
    intro he
    have he' : L/3 = 2*L/3 := congrArg (fun z : Space => z 2) he
    linarith
  obtain ⟨d, hd, _, _, hn, hm⟩ := interior_tilt ho hc
    (haxis _ (by constructor <;> linarith)) (haxis _ (by constructor <;> linarith)) hxy
  have hw : d.wall D = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hd.2.2] with z hz
    simp [hz, axial]
  refine ⟨d, hd, ⟨hd.1, hd.2.1⟩, hn, hm,
    max 0 (2*d.elastic D K K K K / (d.component 0).mass D), le_max_left _ _, ?_⟩
  intro h hh
  have he := (div_lt_iff₀ hm).mp ((le_max_right _ _).trans_lt hh)
  change d.total D K K K K 0 h < 0 ∧ d.total D K K K K W h < 0
  unfold Director.total
  rw [hw]
  constructor <;> linarith

end Nematic.Sharpness
