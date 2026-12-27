-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Pullback

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic.Global

open Flux

/-! A Borel choice of an oriented frame with a prescribed third column.
The first column is horizontal, and at either pole it is the first
coordinate vector. No measurability of the original frame is needed. -/

def radius (v : Coord) := √(v 0 ^ 2 + v 1 ^ 2)
def first (v : Coord) : ℝ := if radius v = 0 then 1 else -v 1 / radius v
def second (v : Coord) : ℝ := v 0 / radius v

private theorem tangent (v : Coord) :
    first v ^ 2 + second v ^ 2 = 1 ∧ v 0 * first v + v 1 * second v = 0 := by
  have hr : radius v ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt (by positivity)
  unfold first second
  split
  · rename_i he
    rw [he] at hr ⊢
    have hx : v 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 1)])
    simp [hx]
  · rename_i he
    constructor
    · rw [div_pow, div_pow, ← add_div, neg_sq, add_comm, ← hr, div_self (pow_ne_zero _ he)]
    · ring

def rotation (v : Coord) : Mat :=
  !![first v, -(v 2 * second v), v 0;
     second v, v 2 * first v, v 1;
     0, v 0 * second v - v 1 * first v, v 2]

theorem rotation_ortho (v : Coord) (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    (rotation v)ᵀ * rotation v = 1 := by
  obtain ⟨ht, ho⟩ := tangent v
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | assumption | ring1 | linear_combination ht | linear_combination ho | linear_combination h |
      linear_combination (first v ^ 2 + second v ^ 2) * h + ht -
        (v 0 * first v + v 1 * second v) * ho

theorem rotation_det (v : Coord) (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    (rotation v).det = 1 := by
  obtain ⟨ht, ho⟩ := tangent v
  simp [rotation, Matrix.det_fin_three]
  linear_combination (first v ^ 2 + second v ^ 2) * h + ht -
    (v 0 * first v + v 1 * second v) * ho

private theorem rotation_measurable (i j : Fin 3) :
    Measurable (fun v => rotation v i j) := by
  have hr : Measurable radius := by unfold radius; fun_prop
  have ha : Measurable first := by
    exact Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const
      ((measurable_pi_apply 1).neg.div hr)
  have hb : Measurable second := (measurable_pi_apply 0).div hr
  fin_cases i <;> fin_cases j <;> simp [rotation] <;> fun_prop

def basis (d : Director) (x : Space) : Frame where
  O := rotation (d.n x)
  ortho := rotation_ortho _ (d.frame x).unit
  orient := rotation_det _ (d.frame x).unit

private theorem basis_axis (d : Director) (x : Space) : (basis d x).axis = d.n x := by
  funext i
  fin_cases i <;> rfl

def adapted (d : Director) (x : Space) : Mat :=
  (basis d x).Oᵀ * d.G x * (basis d x).O

private theorem adapted_zero (d : Director) (x : Space) (i : Fin 3) :
    adapted d x 2 i = 0 := by
  have hz (l : Fin 3) : ((basis d x).Oᵀ * d.G x) 2 l = 0 := by
    have h : ((basis d x).Oᵀ * d.G x) 2 l = ((d.frame x).Oᵀ * d.G x) 2 l := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun a _ => congrArg (· * d.G x a l) (congrFun (basis_axis d x) a)
    rw [h, Director.G, Frame.lab, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Frame.ortho, one_mul]
    simp [Matrix.mul_apply, Fin.sum_univ_three, Jet.matrix]
  rw [adapted, Matrix.mul_apply]
  simp [hz]

/-- Keep both lab fields, replacing the auxiliary tangent basis. -/
def reframe (d : Director) : Director where
  frame := basis d
  jet x := let B := adapted d x
           ⟨B 0 0, B 0 1, B 1 0, B 1 1, -B 0 2, -B 1 2⟩
  tr := d.tr

theorem reframe_n (d : Director) : (reframe d).n = d.n := funext (basis_axis d)

private theorem adapted_matrix (d : Director) (x : Space) :
    ((reframe d).jet x).matrix = adapted d x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Jet.matrix, reframe, adapted_zero]

theorem reframe_G (d : Director) : (reframe d).G = d.G := by
  funext x
  have h := mul_eq_one_comm.mp (basis d x).ortho
  unfold Director.G Frame.lab
  rw [adapted_matrix]
  change (basis d x).O * ((basis d x).Oᵀ * d.G x * (basis d x).O) * (basis d x).Oᵀ = d.G x
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, one_mul, Matrix.mul_assoc, h, mul_one]

theorem reframe_H1 {D : Body} {d : Director} (hd : d.H1 D) : (reframe d).H1 D := by
  refine ⟨fun i => ?_, hd.2⟩
  unfold Director.component
  rw [reframe_n, reframe_G]
  exact hd.1 i

private theorem entry_bound (e : Frame) (i j : Fin 3) : ‖e.O i j‖ ≤ 1 := by
  have h := congrArg (fun M : Mat => M j j) e.ortho
  rw [Real.norm_eq_abs]
  apply Pullback.component_le (v := fun l => e.O l j) _ i
  simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h

theorem reframe_finite {D : Body} {d : Director} (hd : d.H1 D) :
    FiniteJet D.μ (reframe d).jet := by
  have hn : AEMeasurable d.n D.μ :=
    aemeasurable_pi_iff.mpr fun i => (hd.1 i).1.aemeasurable
  have ht (i j : Fin 3) : AEStronglyMeasurable (fun x => (basis d x).O i j) D.μ :=
    ((rotation_measurable i j).comp_aemeasurable hn).aestronglyMeasurable
  have left (i j : Fin 3) {f : Space → ℝ} (hf : MemLp f 2 D.μ) :
      MemLp (fun x => (basis d x).O i j * f x) 2 D.μ := by
    apply hf.of_le ((ht i j).mul hf.aestronglyMeasurable)
    filter_upwards with x
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (entry_bound _ _ _)
  have hG (i l : Fin 3) : MemLp (fun x => d.G x i l) 2 D.μ := (hd.1 i).2.2.1 l
  have hB (i j : Fin 3) : MemLp (fun x => adapted d x i j) 2 D.μ := by
    simp only [adapted, Matrix.mul_apply, Matrix.transpose_apply]
    refine memLp_finsetSum _ fun l _ => ?_
    simp_rw [mul_comm _ ((basis d _).O l j)]
    exact left l j (memLp_finsetSum _ fun a _ => left a i (hG a l))
  exact ⟨hB 0 0, hB 0 1, hB 1 0, hB 1 1, (hB 0 2).neg, (hB 1 2).neg⟩

private theorem current_lab (d : Director) (x : Space) :
    (d.G x).adjugate *ᵥ d.n x = (current d x).ofLp := by
  rw [Pullback.adj_lab, Pullback.unit_dot, one_smul]

theorem reframe_current (d : Director) : current (reframe d) = current d := by
  funext x
  apply WithLp.ofLp_injective
  rw [← current_lab, ← current_lab, reframe_n, reframe_G]

private theorem lab_bend (d : Director) (x : Space) :
    (d.G x *ᵥ d.n x) ⬝ᵥ (d.G x *ᵥ d.n x) = (d.jet x).x ^ 2 + (d.jet x).y ^ 2 := by
  let O := (d.frame x).O
  have h : d.G x *ᵥ d.n x = O *ᵥ ![-(d.jet x).x, -(d.jet x).y, 0] := by
    have hn : d.n x = O *ᵥ ![0,0,1] := by
      ext i
      simp [O, Director.n, Frame.axis, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hn, Matrix.mulVec_mulVec]
    change (O * (d.jet x).matrix * Oᵀ * O) *ᵥ _ = _
    rw [Matrix.mul_assoc, show Oᵀ * O = 1 from (d.frame x).ortho, mul_one,
      ← Matrix.mulVec_mulVec]
    congr 1
    ext i
    fin_cases i <;> simp [Jet.matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [h, ← Matrix.dotProduct_transpose_mulVec O, Matrix.mulVec_mulVec,
    show Oᵀ * O = 1 from (d.frame x).ortho, Matrix.one_mulVec]
  simp [dotProduct, Fin.sum_univ_three, sq]

private theorem lab_trace (d : Director) (x : Space) :
    (d.G x).trace = (d.jet x).a + (d.jet x).d := by
  rw [Director.G, Frame.lab, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Frame.ortho, one_mul]
  simp [Matrix.trace, Fin.sum_univ_three, Jet.matrix]

/-- Reconstruct the four scalar terms of the elastic density from lab data.
Twist squared is obtained by subtracting bend and splay from the shifted
Dirichlet density. -/
theorem energy_lab (d : Director) (x : Space) (s t k q : ℝ) :
    (d.jet x).energy s t k q =
      t / 2 * frob (d.G x) + (s-t) / 2 * (d.G x).trace ^ 2 +
      (k-t) / 2 * ((d.G x *ᵥ d.n x) ⬝ᵥ (d.G x *ᵥ d.n x)) +
      (q-t) / 2 * nullTerm (d.G x) := by
  rw [lab_bend, lab_trace, Director.G, Frame.lab_grad, Frame.lab_null]
  unfold Jet.energy Jet.grad Jet.det
  ring

theorem reframe_energy (d : Director) (x : Space) (s t k q : ℝ) :
    ((reframe d).jet x).energy s t k q = (d.jet x).energy s t k q := by
  rw [energy_lab, energy_lab, reframe_n, reframe_G]

end Nematic.Global
