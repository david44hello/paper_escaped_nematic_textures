-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.EscapeCartesian

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.Escape

variable {m b R L : ℝ} {twist : Bool} {u : ℝ → ℝ}

/-- Radius-zero polar angle for the northern cap. -/
def northern (u : ℝ → ℝ) (R r : ℝ) : ℝ :=
  if r = 0 then 0 else angle u (logRadius R r)

theorem Half.northern_continuous (h : Half m b twist u) (hR : 0 < R) :
    Continuous (fun x => northern u R (rho x)) := by
  have hc : ContinuousOn (northern u R) (Ici 0) := by
    intro r hr
    rcases (mem_Ici.mp hr).eq_or_lt with rfl | hp
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
      have hz : northern u R 0 = 0 := by simp [northern]
      rw [hz]
      apply (h.angles.1.comp (logRadius_axis hR)).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [northern, (mem_Ioi.mp ht).ne']
    · have ha : ContinuousAt (fun z => angle u (logRadius R z)) r :=
        Real.continuous_arccos.continuousAt.comp
          (h.continuous.continuousAt.comp (logRadius_deriv hR hp).continuousAt)
      apply ContinuousAt.continuousWithinAt
      apply ha.congr
      filter_upwards [lt_mem_nhds hp] with t ht
      simp [northern, (show 0 < t from ht).ne']
  exact hc.comp_continuous rho_continuous (fun x => rho_nonneg x)

theorem direction_bound (twist : Bool) (x : Space) (i : Fin 3) :
    ‖direction twist x i‖ ≤ 1 := by
  rcases (rho_nonneg x).eq_or_lt with hz | hp
  · cases twist <;> fin_cases i <;> simp [direction, cx, cy, ← hz]
  have hs := direction_sq hp
  have hx : |cx x| ≤ 1 := by rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; nlinarith
  have hy : |cy x| ≤ 1 := by rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; nlinarith
  cases twist <;> fin_cases i <;> simp [direction, Real.norm_eq_abs, hx, hy]

theorem field_north (twist : Bool) (u : ℝ → ℝ) (R : ℝ) (x : Space) :
    (field twist u R).n x =
      ![Real.sin (northern u R (rho x)) * direction twist x 0,
        Real.sin (northern u R (rho x)) * direction twist x 1,
        Real.cos (northern u R (rho x))] := by
  rcases (rho_nonneg x).eq_or_lt with hz | hp
  · rw [field_axis twist u R hz.symm]
    simp [northern, ← hz, axial]
  · simp [field_off twist u R hp, northern, hp.ne', tilt]

/-- A continuous ambient representative, including the axis. -/
theorem Half.continuous_field (h : Half m b twist u) (hR : 0 < R) :
    Continuous (field twist u R).n := by
  have hc := h.northern_continuous hR
  have hsin : Continuous (fun x => Real.sin (northern u R (rho x))) := Real.continuous_sin.comp hc
  have hxy (i : Fin 3) :
      Continuous (fun x => Real.sin (northern u R (rho x)) * direction twist x i) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rcases (rho_nonneg x).eq_or_lt with hz | hp
    · rw [ContinuousAt]
      have he : Real.sin (northern u R (rho x)) = 0 := by simp [← hz, northern]
      rw [he, zero_mul]
      have hv := hsin.tendsto x
      simp only [he] at hv
      apply hv.zero_mul_isBoundedUnder_le (g := fun y => direction twist y i)
      exact isBoundedUnder_of_eventually_le (a := 1)
        (Eventually.of_forall fun y => direction_bound twist y i)
    · have hcx : ContinuousAt cx x :=
        (show Continuous (fun y : Space => y 0) by fun_prop).continuousAt.div
          rho_continuous.continuousAt hp.ne'
      have hcy : ContinuousAt cy x :=
        (show Continuous (fun y : Space => y 1) by fun_prop).continuousAt.div
          rho_continuous.continuousAt hp.ne'
      apply hsin.continuousAt.mul
      cases twist <;> fin_cases i <;> simp [direction] <;> fun_prop
  rw [funext (field_north twist u R)]
  apply continuous_pi
  intro i
  fin_cases i
  · exact hxy 0
  · exact hxy 1
  · exact Real.continuous_cos.comp hc

theorem Half.zero_z (h : Half m b twist u) (hR : 0 < R) {x : Space} (hx : rho x ≤ R)
    (i : Fin 3) : (field twist u R).G x i 2 = 0 := by
  rcases (rho_nonneg x).eq_or_lt with hz | hp
  · have hj : (field twist u R).jet x = ⟨0,0,0,0,0,0⟩ := by
      change radialJet twist u R (rho x) = _
      cases twist <;> simp [radialJet, jet, axisJet, ← hz]
    rw [Director.G, Frame.lab, hj]
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Jet.matrix]
  · rw [h.lab hR ⟨hp,hx⟩]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
    cases twist <;> fin_cases i <;> simp [turn, gradient]

theorem Half.jet_measurable (h : Half m b twist u) (R : ℝ) :
    Measurable (fun x => ((field twist u R).jet x).a) ∧
    Measurable (fun x => ((field twist u R).jet x).b) ∧
    Measurable (fun x => ((field twist u R).jet x).c) ∧
    Measurable (fun x => ((field twist u R).jet x).d) ∧
    Measurable (fun x => ((field twist u R).jet x).x) ∧
    Measurable (fun x => ((field twist u R).jet x).y) := by
  have hr := rho_continuous.measurable
  have hs : Measurable (fun x => logRadius R (rho x)) :=
    Real.measurable_log.comp (hr.div_const R)
  have hu := h.continuous.measurable
  have hd := measurable_deriv u
  cases twist <;> simp only [field, radialJet, jet, axisJet, Bool.false_eq_true, ↓reduceIte] <;>
    repeat' first | constructor | fun_prop

private theorem matrix_meas_mul {M N : Space → Mat}
    (hM : ∀ i j, Measurable (fun x => M x i j)) (hN : ∀ i j, Measurable (fun x => N x i j))
    (i j : Fin 3) : Measurable (fun x => (M x * N x) i j) := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ (fun k _ => (hM i k).mul (hN k j))

theorem Half.measurable_G (h : Half m b twist u) (R : ℝ) (i j : Fin 3) :
    Measurable (fun x => (field twist u R).G x i j) := by
  have hr := rho_continuous.measurable
  have hc : Measurable cx := (show Measurable (fun x : Space => x 0) by fun_prop).div hr
  have hs : Measurable cy := (show Measurable (fun x : Space => x 1) by fun_prop).div hr
  have ht : Measurable (tilt u R) := Real.continuous_arccos.measurable.comp
    (h.continuous.measurable.comp (Real.measurable_log.comp (hr.div_const R)))
  have ho : ∀ i j, Measurable (fun x => ((field twist u R).frame x).O i j) := by
    have hp : MeasurableSet {x | 0 < rho x} := measurableSet_lt measurable_const hr
    have hm := matrix_meas_mul (M := turn) (N := fun x =>
        rotation twist (Real.sin (tilt u R x)) (Real.cos (tilt u R x)))
      (by intro a b; fin_cases a <;> fin_cases b <;> simp [turn] <;> fun_prop)
      (by intro a b; cases twist <;> fin_cases a <;> fin_cases b <;> simp [rotation] <;> fun_prop)
    intro a b
    classical
    convert (hm a b).ite hp (measurable_const (a := (1 : Mat) a b)) using 1
    ext x
    by_cases hx : 0 < rho x <;> simp [field, cylFrame, liftFrame, hx, frame]
    exact fun x => inferInstanceAs (Decidable (0 < rho x))
  have hj : ∀ a b, Measurable (fun x => ((field twist u R).jet x).matrix a b) := by
    obtain ⟨ha,hb,hc',hd,hx,hy⟩ := h.jet_measurable R
    intro a b
    fin_cases a <;> fin_cases b <;> simp [Jet.matrix] <;> fun_prop
  exact matrix_meas_mul (M := fun x => ((field twist u R).frame x).O * ((field twist u R).jet x).matrix)
    (N := fun x => ((field twist u R).frame x).O.transpose)
    (matrix_meas_mul ho hj) (fun a b => ho b a) i j

theorem Half.memLp_G (h : Half m b twist u) {μ : Measure Space}
    (hg : Integrable (fun x => ((field twist u R).jet x).grad) μ) (i j : Fin 3) :
    MemLp (fun x => (field twist u R).G x i j) 2 μ := by
  have hm := h.measurable_G R i j
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine hg.mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← Frame.lab_grad ((field twist u R).frame x)]
  unfold frob Director.G
  exact (Finset.single_le_sum (f := fun k => (((field twist u R).frame x).lab
      ((field twist u R).jet x) i k)^2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.mem_univ i))

theorem Half.memLp_n (h : Half m b twist u) (hR : 0 < R) (μ : Measure Space)
    [IsFiniteMeasure μ] (i : Fin 3) : MemLp (fun x => (field twist u R).n x i) 2 μ := by
  have hc := (continuous_pi_iff.mp (h.continuous_field hR)) i
  refine MemLp.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
  have hu := ((field twist u R).frame x).unit
  change ((field twist u R).frame x).axis i ^ 2 ≤ 1^2
  have ht : ∑ j, ((field twist u R).frame x).axis j ^ 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hu
  exact (Finset.single_le_sum (f := fun j => ((field twist u R).frame x).axis j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (ht.trans (one_pow 2).symm)

end Nematic.Escape
