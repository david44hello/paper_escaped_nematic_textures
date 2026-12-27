-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.PointDefects

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic
namespace Pullback
open Flux

theorem adj_frame (f : Frame) : f.O.adjugate = f.Oᵀ := by
  calc
    _ = f.O.adjugate * (f.O * f.Oᵀ) := by rw [mul_eq_one_comm.mp f.ortho, mul_one]
    _ = f.Oᵀ := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, f.orient, one_smul, one_mul]

/-- The adjugate of the adapted gradient has only its third column. -/
theorem adj_jet (j : Jet) (v : Coord) : j.matrix.adjugate *ᵥ v = v 2 • minors j := by
  funext i
  fin_cases i <;>
    simp [Matrix.adjugate_fin_three, Jet.matrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, minors, Jet.dx, Jet.dy, Jet.det] <;> ring

/-- The cross product of two transformed gradients is the adjugate applied
to their original cross product. This formula also holds for singular matrices. -/
theorem cross_transpose (A : Mat) (v w : Coord) :
    (Aᵀ *ᵥ v) ⨯₃ (Aᵀ *ᵥ w) = A.adjugate *ᵥ (v ⨯₃ w) := by
  funext i
  fin_cases i <;>
    simp [cross_apply, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring

/-- In laboratory coordinates the adjugate is the outer product of the
topological current and the director. Both frame rotations matter here. -/
theorem adj_lab (d : Director) (x : Space) (v : Coord) :
    (d.G x).adjugate *ᵥ v = (d.n x ⬝ᵥ v) • (current d x).ofLp := by
  unfold Director.G Frame.lab
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    ← Matrix.adjugate_transpose, adj_frame, Matrix.transpose_transpose,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, adj_jet, Matrix.mulVec_smul]
  rfl

theorem cross_gradient (d : Director) (x : Space) (v w : Coord) :
    ((d.G x)ᵀ *ᵥ v) ⨯₃ ((d.G x)ᵀ *ᵥ w) =
      (d.n x ⬝ᵥ (v ⨯₃ w)) • (current d x).ofLp := by
  rw [cross_transpose, adj_lab]

theorem unit_dot (d : Director) (x : Space) : d.n x ⬝ᵥ d.n x = 1 := by
  simpa [Director.n, dotProduct, Fin.sum_univ_succ, sq, add_assoc] using (d.frame x).unit

theorem dot_axis (d : Director) (e x : Space) :
    d.n x ⬝ᵥ e.ofLp = d.u e x := rfl

theorem dot_ax (d : Director) (e x : Space) :
    (current d x).ofLp ⬝ᵥ e.ofLp = d.ax e x := by
  simp [Director.ax, EuclideanSpace.inner_eq_star_dotProduct]

theorem dot_det (d : Director) (x : Space) :
    d.n x ⬝ᵥ (current d x).ofLp = (d.jet x).det := by
  change ((d.frame x).Oᵀ *ᵥ ((d.frame x).O *ᵥ minors (d.jet x))) 2 = _
  rw [Matrix.mulVec_mulVec, (d.frame x).ortho, Matrix.one_mulVec]
  rfl

theorem axis_mem (d : Director) (e x : Space) (he : ‖e‖ = 1) :
    d.u e x ∈ Icc (-1 : ℝ) 1 := by
  have h := (projection_parts d e x he).1
  have hle : d.u e x ^ 2 ≤ 1 := by
    linarith only [h, sq_nonneg ((d.frame x).proj e 0), sq_nonneg ((d.frame x).proj e 1)]
  constructor <;> nlinarith [sq_nonneg (d.u e x + 1), sq_nonneg (d.u e x - 1)]

/-- The two statements we need from each exact differential. -/
def Vanishes (D : Body) (h : Space → ℝ) : Prop :=
  Integrable h D.μ ∧ (∫ x, h x ∂D.μ) = 0

variable {D : Body} {d : Director} {c : Coord}

theorem Vanishes.congr {h g : Space → ℝ} (hh : Vanishes D h) (he : ∀ x, h x = g x) :
    Vanishes D g := funext he ▸ hh

theorem Vanishes.mul (a : ℝ) {h : Space → ℝ} (hh : Vanishes D h) :
    Vanishes D (fun x => a * h x) :=
  ⟨hh.1.const_mul a, by rw [integral_const_mul, hh.2, mul_zero]⟩

theorem Vanishes.sum (h : Fin 3 → Space → ℝ) (hh : ∀ i, Vanishes D (h i)) :
    Vanishes D (fun x => ∑ i, h i x) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (hh i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hh i).1)]
  exact Finset.sum_eq_zero fun i _ => (hh i).2

/-- Green's identity on the actual lab coordinate minors. -/
theorem cross_integral (hg : Published.ConstantTraceMinors D) (f g : Scalar)
    (hf : f.H1 D) (hk : g.H1 D) (tf : ∃ a, ∀ᵐ x ∂D.σ, f.tr x = a)
    (tg : ∃ b, ∀ᵐ x ∂D.σ, g.tr x = b) (i : Fin 3) :
    Vanishes D (fun x => (f.g x ⨯₃ g.g x) i) := by
  have hi (a b : Fin 3) : Integrable (fun x => f.g x a * g.g x b) D.μ :=
    memLp_one_iff_integrable.mp ((hf.2.2.1 a).mul (hk.2.2.1 b))
  have hv (a b : Fin 3) :
      Vanishes D (fun x => f.g x a * g.g x b - f.g x b * g.g x a) := by
    refine ⟨(hi a b).sub (hi b a), ?_⟩
    rw [integral_sub (hi a b) (hi b a), hg _ _ hf hk tf tg, sub_self]
  fin_cases i
  · exact hv 1 2
  · exact hv 2 0
  · exact hv 0 1

end Pullback
end Nematic
