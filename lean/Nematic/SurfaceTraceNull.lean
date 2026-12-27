-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SurfaceTraceFrame

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Matrix ContDiff Real
namespace Nematic.SurfaceTrace
open Colloid Global

/-! Sum the nine scalar mixed formulas before passing to principal
coordinates. All terms on both sides are integrable. -/

variable {P : Surface} {d : Director} {A : Finset Space} {c : Coord} {F : Space → Coord}

def minor (d : Director) (i j : Fin 3) (x : Space) :=
  d.G x i j * d.G x j i - d.G x i i * d.G x j j

def rim (P : Surface) (F : Space → Coord) (c : Coord) (i j : Fin 3) :=
  edge P.ext (fun x => F x i) (fun x => F x j + c j) i j

theorem minor_integrable (hn : Texture P d A) (i j : Fin 3) :
    Integrable (minor d i j) P.ext.μ :=
  ((derivative_lp hn i j).integrable_mul (derivative_lp hn j i)).sub
    ((derivative_lp hn i i).integrable_mul (derivative_lp hn j j))

theorem rim_integrable (hp : Particle P) (hF : Lift P c F) (i j : Fin 3) :
    Integrable (rim P F c i j) P.body.σ :=
  (hp.edge_term hF i j j i).sub (hp.edge_term hF i j i j)

theorem minor_sum (d : Director) (x : Space) :
    nullTerm (d.G x) = ∑ i, ∑ j, minor d i j x := by
  simp only [minor, nullTerm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    sq, Finset.sum_mul_sum, Finset.sum_sub_distrib]

theorem edge_sum (v : Coord) (M : Mat) (ν : Coord) :
    (∑ i, ∑ j, (v j * M i j * ν i - v j * M i i * ν j)) = saddle v M ⬝ᵥ ν := by
  simp [saddle, Matrix.trace, Matrix.diag_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem rim_sum (hF : Lift P c F) (ha : Anchored P d) {x : Space}
    (hx : x ∈ frontier P.body.region) :
    (∑ i, ∑ j, rim P F c i j x) = boundaryFlux P d x := by
  rw [boundary_density ha hx, ← mean_contraction hF hx, ← edge_sum]
  simp only [rim, edge, hF.eq x hx]
  rfl

theorem null_integrable (hn : Texture P d A) :
    Integrable (fun x => nullTerm (d.G x)) P.ext.μ := by
  simp_rw [minor_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => minor_integrable hn i j

theorem flux_integrable (hp : Particle P) (ha : Anchored P d) :
    Integrable (boundaryFlux P d) P.body.σ := by
  obtain ⟨F, hF⟩ := hp.lift 0
  have h : Integrable (fun x => ∑ i, ∑ j, rim P F 0 i j x) P.body.σ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => rim_integrable hp hF i j
  exact h.congr (P.supported.mono fun _ hx => rim_sum hF ha hx)

/-- Exterior null trace, including defects and arbitrary constant far
value. The normal derivative of the texture is never evaluated on the rim. -/
theorem nullTrace (hp : Particle P) (hd : ZeroDensity P.ext.region) (hn : Texture P d A) :
    NullTrace P d := by
  obtain ⟨K, hk, c, hc⟩ := hn.far
  obtain ⟨F, hF⟩ := hp.lift c
  have he (i j : Fin 3) : (∫ x, minor d i j x ∂P.ext.μ) =
      ∫ x, rim P F c i j x ∂P.body.σ := by
    obtain ⟨u, hu⟩ := component_approx hn hd hk hc hF i
    obtain ⟨v, hv⟩ := component_approx hn hd hk hc hF j
    exact mixed hp.green hu hv (c j) i j (hp.edge_term hF i j)
  unfold NullTrace
  simp_rw [minor_sum]
  refine Eq.trans ?_ (integral_congr_ae
    (P.supported.mono fun _ hx => rim_sum hF hn.anchored hx))
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => minor_integrable hn i j)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => rim_integrable hp hF i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => minor_integrable hn i j),
    integral_finsetSum _ (fun j _ => rim_integrable hp hF i j)]
  exact Finset.sum_congr rfl fun j _ => he i j

end Nematic.SurfaceTrace
