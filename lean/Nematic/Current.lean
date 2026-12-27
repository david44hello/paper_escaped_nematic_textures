-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Frank

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology Matrix
namespace Nematic
namespace Flux

/-- The three oriented minors of the adapted gradient. -/
def minors (j : Jet) : Coord := ![j.dx, j.dy, j.det]

/-- The topological current in laboratory coordinates. -/
def current (d : Director) (x : Space) : Space :=
  WithLp.toLp 2 ((d.frame x).O *ᵥ minors (d.jet x))

theorem norm_minors (j : Jet) : ‖(WithLp.toLp 2 (minors j) : Space)‖ = j.mass := by
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp [minors, Jet.mass, Fin.sum_univ_succ, Real.norm_eq_abs, add_assoc]

theorem norm_current (d : Director) (x : Space) : ‖current d x‖ = (d.jet x).mass := by
  rw [← norm_minors, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [current, WithLp.ofLp_toLp, star_trivial]
  rw [← Matrix.dotProduct_transpose_mulVec (d.frame x).O, Matrix.mulVec_mulVec,
    (d.frame x).ortho, Matrix.one_mulVec]

theorem mass_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} {j : X → Jet}
    (h : FiniteJet μ j) : Integrable (fun x => (j x).mass) μ := by
  have hvec : Integrable (fun x => (WithLp.toLp 2 (minors (j x)) : Space)) μ := by
    apply integrable_piLp_iff.mpr
    intro i
    fin_cases i
    · exact (memLp_one_iff_integrable.mp (h.d.mul h.x)).sub (memLp_one_iff_integrable.mp (h.b.mul h.y))
    · exact (memLp_one_iff_integrable.mp (h.a.mul h.y)).sub (memLp_one_iff_integrable.mp (h.c.mul h.x))
    · exact h.det
  simpa only [norm_minors] using hvec.norm

end Flux
end Nematic
