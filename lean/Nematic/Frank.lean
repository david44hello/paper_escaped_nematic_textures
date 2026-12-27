-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Geometry

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

variable {D : Body} {d : Director}

theorem Scalar.grad_integrable {f : Scalar} (h : f.H1 D) :
    Integrable f.grad D.μ := by
  exact integrable_finsetSum _ (fun i _ => (h.2.2.1 i).integrable_sq)

theorem Scalar.mass_nonneg (f : Scalar) (D : Body) : 0 ≤ f.mass D :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem Scalar.cost_nonneg (f : Scalar) (D : Body) : 0 ≤ f.cost D :=
  integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem Scalar.wall_nonneg (f : Scalar) (D : Body) : 0 ≤ f.wall D :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem Director.cost_le (hd : d.H1 D) (hj : FiniteJet D.μ d.jet) (i : Fin 3) :
    (d.component i).cost D ≤ d.grad D := by
  apply integral_mono (Scalar.grad_integrable (hd.1 i)) hj.grad
  intro x
  change (∑ l, (d.G x i l)^2) ≤ (d.jet x).grad
  rw [← (d.frame x).lab_grad]
  exact Finset.single_le_sum (f := fun k => ∑ l, (d.G x k l)^2)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i)

theorem Director.wall_eq (hd : d.H1 D) :
    d.wall D = (d.component 0).wall D + (d.component 1).wall D := by
  unfold wall Scalar.wall
  rw [← integral_add (hd.1 0).2.1.integrable_sq (hd.1 1).2.1.integrable_sq]
  apply integral_congr_ae
  filter_upwards [hd.2] with x hx
  change 1 - (d.tr x 2)^2 = (d.tr x 0)^2 + (d.tr x 1)^2
  linarith

theorem Director.grad_nonneg (d : Director) (D : Body) : 0 ≤ d.grad D :=
  integral_nonneg (fun _ => Jet.grad_nonneg _)

theorem Director.elastic_bound (hj : FiniteJet D.μ d.jet) (s t k q : ℝ) :
    kpw s t k q / 2 * d.grad D ≤ d.elastic D s t k q := by
  unfold grad elastic
  rw [← integral_const_mul]
  exact integral_mono (hj.grad.const_mul _) (hj.energy _ _ _ _)
    (fun _ => Jet.coercive _ _ _ _ _)

theorem energy_shift {X : Type*} [MeasurableSpace X] {μ : Measure X} {j : X → Jet}
    (hj : FiniteJet μ j) (s t k q r : ℝ) :
    (∫ x, (j x).energy s t k q ∂μ) =
      (∫ x, (j x).energy s t k r ∂μ) + (r-q)*(∫ x, (j x).det ∂μ) := by
  rw [← integral_const_mul, ← integral_add (hj.energy _ _ _ _) (hj.det.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  unfold Jet.energy
  ring

theorem Director.uniform_energy (c : ℝ) (h : d.uniform D c) (hc : c^2 = 1)
    (s t k q W H : ℝ) : d.total D s t k q W H = 0 := by
  have he : d.elastic D s t k q = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h.1] with x hx
    have hj := hx.2
    generalize d.jet x = j at *
    change j.energy s t k q = 0
    have hsq (a b c u v w : ℝ) (hv : a^2+b^2+c^2+u^2+v^2+w^2=0) :
        a = 0 ∧ b = 0 ∧ c = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0 := by
      have ha := sq_nonneg a
      have hb := sq_nonneg b
      have hc := sq_nonneg c
      have hu := sq_nonneg u
      have hv' := sq_nonneg v
      have hw := sq_nonneg w
      repeat' first | constructor | apply sq_eq_zero_iff.mp; linarith
    obtain ⟨ha,hb,hc,hu,hv,hw⟩ := hsq _ _ _ _ _ _ hj
    simp [Jet.energy, Jet.det, ha,hb,hc,hu,hv,hw]
  have ham : (d.component 0).mass D = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h.1] with x hx
    change (d.n x 0)^2 = 0
    simp [hx.1, axial]
  have haw : d.wall D = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h.2] with x hx
    change 1 - (d.tr x 2)^2 = 0
    simp [hx, axial, hc]
  simp [total, he, ham, haw]

theorem vertical_uniform (D : Body) : vertical.uniform D 1 := by
  constructor
  · filter_upwards with x
    constructor
    · funext i
      fin_cases i <;> simp [Director.n, Frame.axis, vertical, axial, Matrix.one_apply]
    · simp [vertical, Jet.grad]
  · exact Eventually.of_forall (fun _ => rfl)

end Nematic
