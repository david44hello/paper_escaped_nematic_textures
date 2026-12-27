-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.GlobalFrame
public import Nematic.GlobalWeak

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic.CompactSystem

open Global Flux

/-! Reframing and current integrability use the lab fields alone.
All estimates apply to volume on the whole space as well as on a region. -/

private theorem rotation_measurable (i j : Fin 3) :
    Measurable (fun v => Global.rotation v i j) := by
  have hr : Measurable radius := by unfold radius; fun_prop
  have ha : Measurable first := by
    exact Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const
      ((measurable_pi_apply 1).neg.div hr)
  have hb : Measurable second := (measurable_pi_apply 0).div hr
  fin_cases i <;> fin_cases j <;> simp [Global.rotation] <;> fun_prop

private theorem entry_bound (e : Frame) (i j : Fin 3) : ‖e.O i j‖ ≤ 1 := by
  have h := congrArg (fun M : Mat => M j j) e.ortho
  rw [Real.norm_eq_abs]
  apply Pullback.component_le (v := fun l => e.O l j) _ i
  simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h

variable {d : Director} {v : Coord} {μ : Measure Space}

/-- The frame can be chosen measurably given only the director and the
lab gradient. The stored frame and trace need no regularity. -/
theorem reframe_finite (hn : AEMeasurable d.n μ)
    (hG : ∀ i j, MemLp (fun x => d.G x i j) 2 μ) :
    FiniteJet μ (reframe d).jet := by
  have ht (i j : Fin 3) : AEStronglyMeasurable (fun x => (basis d x).O i j) μ :=
    ((rotation_measurable i j).comp_aemeasurable hn).aestronglyMeasurable
  have left (i j : Fin 3) {f : Space → ℝ} (hf : MemLp f 2 μ) :
      MemLp (fun x => (basis d x).O i j * f x) 2 μ := by
    apply hf.of_le ((ht i j).mul hf.aestronglyMeasurable)
    filter_upwards with x
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (entry_bound _ _ _)
  have hB (i j : Fin 3) : MemLp (fun x => adapted d x i j) 2 μ := by
    simp only [adapted, Matrix.mul_apply, Matrix.transpose_apply]
    refine memLp_finsetSum _ fun l _ => ?_
    simp_rw [mul_comm _ ((basis d _).O l j)]
    exact left l j (memLp_finsetSum _ fun a _ => left a i (hG a l))
  exact ⟨hB 0 0, hB 0 1, hB 1 0, hB 1 1, (hB 0 2).neg, (hB 1 2).neg⟩

theorem measurable_n (hd : Sobolev d v) : AEMeasurable d.n volume := by
  refine aemeasurable_pi_iff.mpr fun i => ?_
  have h : AEMeasurable (fun x => (d.n x i - v i) + v i) volume :=
    (hd.value i).aemeasurable.add aemeasurable_const
  simpa only [sub_add_cancel] using h

/-- Measurability follows from the adjugate in the lab frame. The norm
agrees with the mass in the measurable frame. -/
theorem current_integrable (hd : Sobolev d v) : Integrable (current d) := by
  have hn := measurable_n hd
  have hG : AEMeasurable (fun x => fun i j => d.G x i j) volume :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
      (hd.grad i j).aemeasurable
  have hcont : Continuous (fun p : (Fin 3 → Fin 3 → ℝ) × Coord =>
      (WithLp.toLp 2 ((Matrix.of p.1).adjugate *ᵥ p.2) : Space)) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_fst.matrixOf.matrix_adjugate.matrix_mulVec continuous_snd)
  have heq : (fun x => WithLp.toLp 2 ((d.G x).adjugate *ᵥ d.n x)) = current d := by
    funext x
    rw [Pullback.adj_lab, Pullback.unit_dot, one_smul]
  have hm : AEStronglyMeasurable (current d) volume := by
    rw [← heq]
    exact (hcont.measurable.comp_aemeasurable (hG.prodMk hn)).aestronglyMeasurable
  apply (integrable_norm_iff hm).mp
  rw [← reframe_current]
  simpa only [norm_current] using mass_integrable (reframe_finite hn hd.grad)

end Nematic.CompactSystem
