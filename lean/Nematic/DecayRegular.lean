-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.DecaySpatial

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Real Topology
namespace Nematic
namespace Decay

namespace Rate
variable (r : Rate) (e : Frame) (p : Parameters)

/-- The squared norm of Dn is a quadratic form in the laboratory frame. -/
theorem Dn_sq : contract e.axis ((r.lab e).transpose * r.lab e) = r.x^2 + r.y^2 + r.d^2 := by
  have h : e.O.transpose * (((r.lab e).transpose * r.lab e) * e.O) =
      r.matrix.transpose * r.matrix := by
    simp only [lab, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc e.O.transpose e.O, e.ortho, Matrix.one_mul,
      ← Matrix.mul_assoc e.O.transpose e.O, e.ortho, Matrix.one_mul,
      Matrix.mul_one]
  calc
    _ = (e.O.transpose * (((r.lab e).transpose * r.lab e) * e.O)) 2 2 := by
      generalize (r.lab e).transpose * r.lab e = A
      simp only [contract, Frame.axis, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [h]; simp [Matrix.mul_apply, matrix, Fin.sum_univ_succ]; ring

/-- Evaluate the original viscous density using only the laboratory tensors
and the squared length of the molecular field. -/
def laboratoryPhi (p : Parameters) (n : Coord) (D : Mat) (hSq : ℝ) :=
  let d := contract n D
  let dn := contract n (D.transpose * D)
  p.α₁*d^2 + p.α₄*frob D + (p.α₅+p.α₆)*dn +
    (hSq - p.γ₂^2*(dn-d^2)) / p.γ

theorem phi_eq (hp : p.Positive) :
    laboratoryPhi p e.axis (r.lab e) (r.hSq p) = r.phi p := by
  unfold laboratoryPhi
  rw [longitudinal, Dn_sq, frob_eq]
  unfold phi hSq h₁ h₂
  have := hp.rotational
  field_simp
  ring
end Rate

namespace Slice
variable (s : Slice) (p : Parameters)

def molecular (x : Space) (i : Fin 3) :=
  p.K * (laplacian s.d.n x i + frob (gradient s.d.n x) * s.d.n x i)

variable {s p} {B : Body}

theorem Equations.molecular_eq (h : s.Equations B p) :
    ∀ᵐ x ∂B.μ, s.molecular p x = (s.r x).field (s.d.frame x) p := by
  filter_upwards [h.jet, h.molecular] with x hj hm
  funext i
  rw [Slice.molecular, hm, hj, Director.G, Frame.lab_grad]

theorem Equations.strain_eq (h : s.Equations B p) :
    ∀ᵐ x ∂B.μ, s.strain x = (s.r x).lab (s.d.frame x) :=
  h.strain.mono fun _ hx => hx.symm

theorem power_eq (h : s.Equations B p) :
    s.power B p = ∫ x, p.ζ * Rate.contract (s.d.n x) (s.strain x) ∂B.μ := by
  apply integral_congr_ae
  filter_upwards [h.strain_eq] with x hx
  rw [hx, Director.n, Rate.longitudinal]

theorem dissipation_eq (hp : p.Positive) (h : s.Equations B p) :
    s.dissipation B p =
    ∫ x, Rate.laboratoryPhi p (s.d.n x) (s.strain x) (lengthSq (s.molecular p x)) ∂B.μ := by
  apply integral_congr_ae
  filter_upwards [h.strain_eq, h.molecular_eq] with x hs hm
  rw [hs, hm, Rate.field_norm, Director.n, Rate.phi_eq _ _ _ hp]

theorem energy_lab (h : s.Equations B p) :
    s.energy B p = p.ρ/2 * (∫ x, lengthSq (s.u x) ∂B.μ) +
      p.K/2 * ∫ x, frob (gradient s.d.n x) ∂B.μ := by
  rw [energy_eq, U_sq, G_sq]
  congr 2
  apply integral_congr_ae
  filter_upwards [h.jet] with x hx
  rw [hx, Director.G, Frame.lab_grad]

/-- C² director and C¹ velocity, in the sense of smooth extensions at
each point of the closure. No continuity of the moving frame is needed. -/
structure Regular (s : Slice) (B : Body) : Prop where
  bounded : Bornology.IsBounded B.region
  director : ∀ x ∈ closure B.region, ∀ i, ContDiffAt ℝ 2 (fun y => s.d.n y i) x
  velocity : ∀ x ∈ closure B.region, ∀ i, ContDiffAt ℝ 1 (fun y => s.u y i) x

namespace Regular

theorem n_cont (h : s.Regular B) (i : Fin 3) :
    ContinuousOn (fun y => s.d.n y i) (closure B.region) :=
  fun x hx => (h.director x hx i).continuousAt.continuousWithinAt

theorem u_cont (h : s.Regular B) (i : Fin 3) :
    ContinuousOn (fun y => s.u y i) (closure B.region) :=
  fun x hx => (h.velocity x hx i).continuousAt.continuousWithinAt

theorem director_deriv (h : s.Regular B) (x : Space) (hx : x ∈ closure B.region)
    (i j : Fin 3) : ContDiffAt ℝ 1 (fun y => gradient s.d.n y i j) x :=
  ((h.director x hx i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem n_grad (h : s.Regular B) (i j : Fin 3) :
    ContinuousOn (fun y => gradient s.d.n y i j) (closure B.region) :=
  fun x hx => (h.director_deriv x hx i j).continuousAt.continuousWithinAt

theorem u_grad (h : s.Regular B) (i j : Fin 3) :
    ContinuousOn (fun y => gradient s.u y i j) (closure B.region) :=
  fun x hx => (((h.velocity x hx i).continuousAt_fderiv (by norm_num)).clm_apply
    (continuousAt_const (y := basis j))).continuousWithinAt

theorem n_lap (h : s.Regular B) (i : Fin 3) :
    ContinuousOn (fun y => laplacian s.d.n y i) (closure B.region) := by
  apply continuousOn_finsetSum
  intro j _
  exact fun x hx => (((h.director_deriv x hx i j).continuousAt_fderiv (by norm_num)).clm_apply
    (continuousAt_const (y := basis j))).continuousWithinAt

theorem length_cont {v : Space → Coord} {C : Set Space}
    (hv : ∀ i, ContinuousOn (fun x => v x i) C) : ContinuousOn (fun x => lengthSq (v x)) C :=
  continuousOn_finsetSum _ fun i _ => (hv i).pow 2

theorem frob_cont {A : Space → Mat} {C : Set Space}
    (hA : ∀ i j, ContinuousOn (fun x => A x i j) C) : ContinuousOn (fun x => frob (A x)) C :=
  continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => (hA i j).pow 2

theorem contract_cont {v : Space → Coord} {A : Space → Mat} {C : Set Space}
    (hv : ∀ i, ContinuousOn (fun x => v x i) C)
    (hA : ∀ i j, ContinuousOn (fun x => A x i j) C) :
    ContinuousOn (fun x => Rate.contract (v x) (A x)) C :=
  continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((hv i).mul (hv j)).mul (hA i j)

theorem D_cont (h : s.Regular B) (i j : Fin 3) :
    ContinuousOn (fun x => s.strain x i j) (closure B.region) :=
  ((h.u_grad i j).add (h.u_grad j i)).div_const 2

theorem h_cont (h : s.Regular B) (p : Parameters) (i : Fin 3) :
    ContinuousOn (fun x => s.molecular p x i) (closure B.region) :=
  continuousOn_const.mul ((h.n_lap i).add ((frob_cont h.n_grad).mul (h.n_cont i)))

theorem phi_cont (h : s.Regular B) (p : Parameters) :
    ContinuousOn (fun x => Rate.laboratoryPhi p (s.d.n x) (s.strain x)
      (lengthSq (s.molecular p x))) (closure B.region) := by
  have dd := contract_cont h.n_cont h.D_cont
  have dn : ContinuousOn
      (fun x => Rate.contract (s.d.n x) ((s.strain x).transpose * s.strain x))
      (closure B.region) := by
    apply contract_cont h.n_cont
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuousOn_finsetSum _ fun l _ => (h.D_cont l i).mul (h.D_cont l j)
  exact (((continuousOn_const.mul (dd.pow 2)).add
    (continuousOn_const.mul (frob_cont h.D_cont))).add (continuousOn_const.mul dn)).add
    (((length_cont (h.h_cont p)).sub (continuousOn_const.mul (dn.sub (dd.pow 2)))).div_const _)

/-- Integrability of all thirteen densities from regularity of the two physical
fields. All conversions out of the adapted frame are almost-everywhere equalities. -/
theorem finite (hp : p.Positive) (eqs : s.Equations B p) (h : s.Regular B) :
    s.Finite B p := by
  have hi {f : Space → ℝ} (hf : ContinuousOn f (closure B.region)) : Integrable f B.μ :=
    (hf.integrableOn_compact (μ := volume) h.bounded.isCompact_closure).mono_set subset_closure
  constructor
  · exact hi (continuousOn_const.sub ((h.n_cont 2).pow 2))
  · exact hi (length_cont (v := fun x => s.d.n x - axial 1)
      (fun i => (h.n_cont i).sub continuousOn_const))
  · apply (hi (frob_cont h.n_grad)).congr
    filter_upwards [eqs.jet] with x hx
    rw [hx, Director.G, Frame.lab_grad]
  · exact hi (h.n_lap 2)
  · apply (hi (length_cont (h.h_cont p))).congr
    filter_upwards [eqs.molecular_eq] with x hx
    rw [hx, Rate.field_norm]
  · apply (hi (h.h_cont p 2)).congr
    filter_upwards [eqs.molecular_eq] with x hx
    exact congrFun hx 2
  · apply (hi (frob_cont h.D_cont)).congr
    filter_upwards [eqs.strain_eq] with x hx
    rw [hx, Rate.frob_eq]
  · apply (hi (contract_cont h.n_cont h.D_cont)).congr
    filter_upwards [eqs.strain_eq] with x hx
    rw [hx, Director.n, Rate.longitudinal]
  · apply (hi (h.D_cont 2 2)).congr
    filter_upwards [eqs.strain_eq] with x hx
    rw [hx, Dzz]
  · apply (hi (h.phi_cont p)).congr
    filter_upwards [eqs.strain_eq, eqs.molecular_eq] with x hs hm
    rw [hs, hm, Rate.field_norm, Director.n, Rate.phi_eq _ _ _ hp]
  · exact hi (length_cont h.u_cont)
  · exact hi (frob_cont h.u_grad)
  · apply hi
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (h.u_grad i j).mul (h.u_grad j i)

end Regular
end Slice
end Decay
end Nematic
