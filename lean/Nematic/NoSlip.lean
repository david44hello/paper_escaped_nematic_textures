-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TimeAverage
public import Nematic.Mixed
public import Nematic.Tilt

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Stationary

variable {D : Body} {v : Velocity}

theorem NoSlip.exchange (h : NoSlip D v) (ho : MeasurableSet D.region)
    (hb : Bornology.IsBounded D.region) :
    (∫ x, (v.grad x * v.grad x).trace ∂D.μ) = 0 := by
  letI domain : Mixed.Domain := ⟨D.region,ho,hb⟩
  have hz (i : Fin 3) : Box.Dirichlet D.region (v.u i).val (v.u i).g 0 :=
    Mixed.dirichlet (h.sobolev i) (zero_scalar D) (h.wall i)
  have hi (i j k l : Fin 3) : Integrable (fun x => v.grad x i j * v.grad x k l) D.μ :=
    memLp_one_iff_integrable.mp (((h.sobolev i).2.2.1 j).mul ((h.sobolev k).2.2.1 l))
  have eq (i j : Fin 3) :
      (∫ x, v.grad x i j * v.grad x j i ∂D.μ) =
      (∫ x, v.grad x i i * v.grad x j j ∂D.μ) :=
    Mixed.mixed_ibp (hz i) (hz j) j i
  have zero : (∫ x, (v.grad x).trace ^ 2 ∂D.μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h.div] with x hx
    simp [hx]
  refine Eq.trans ?_ zero
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j j i)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i i j j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j j i), integral_finsetSum _ (fun j _ => hi i i j j)]
  exact Finset.sum_congr rfl fun j _ => eq i j

theorem gradient_split (G : Mat) :
    curlSq G = 2*frob (symPart G) - 2*(G*G).trace := by
  simp [curlSq, symPart, frob, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- The integrated no-slip strain and curl identity, using the actual weak
velocity derivatives, on every bounded domain with the specified zero trace. -/
theorem NoSlip.temam (h : NoSlip D v) (ho : MeasurableSet D.region)
    (hb : Bornology.IsBounded D.region) :
    Integrable (fun x => curlSq (v.grad x)) D.μ ∧
    (∫ x, curlSq (v.grad x) ∂D.μ) = 2*(∫ x, frob (symPart (v.grad x)) ∂D.μ) := by
  have hg (i j : Fin 3) : MemLp (fun x => v.grad x i j) 2 D.μ := (h.sobolev i).2.2.1 j
  have hi : Integrable (fun x => frob (symPart (v.grad x))) D.μ := by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    simp only [symPart, div_eq_mul_inv]
    exact (((hg i j).add (hg j i)).mul_const (2:ℝ)⁻¹).integrable_sq
  have ht : Integrable (fun x => (v.grad x * v.grad x).trace) D.μ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    exact fun j _ => memLp_one_iff_integrable.mp ((hg i j).mul (hg j i))
  simp_rw [gradient_split]
  refine ⟨(hi.const_mul 2).sub (ht.const_mul 2), ?_⟩
  rw [integral_sub (hi.const_mul 2) (ht.const_mul 2), integral_const_mul, integral_const_mul,
    h.exchange ho hb, mul_zero, sub_zero]

theorem strain_in_frame (Q : Frame) (G : Mat) :
    frob (Q.O.transpose * G * Q.O) = frob G := by
  have hh := mul_eq_one_comm.mp Q.ortho
  rw [tr_gram, tr_gram, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  calc
    _ = (Q.O.transpose * (G*G.transpose) * Q.O).trace := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q.O Q.O.transpose, hh, one_mul]
    _ = _ := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hh, one_mul]

end Stationary

end Nematic
