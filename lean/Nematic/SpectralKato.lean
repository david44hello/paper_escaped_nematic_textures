-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SpectralCurve

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic
namespace Spectral

def rotate (O A : Mat) : Entries := entries (O * A * O.transpose)

/-- The local branch represents the same single-valued projector F in
laboratory coordinates, with the base frame O held fixed. -/
def Branch (F : Entries → Entries) (O : Mat) (d : Coord) (H : Mat)
    (e : ℝ → Coord) (r : ℝ → ℝ) : Prop :=
  Curve d H e r ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), F (rotate O (path d H t)) = rotate O (projector (e t))

/-- External Kato input on a simple leading eigenspace. U and F can be
extended from the symmetric subspace using the symmetric part. Only the
undifferentiated factorization is required, for arbitrary symmetric H. -/
structure Kato (U : Set Entries) (F : Entries → Entries) : Prop where
  domain : IsOpen U
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun A => F A i j) U
  simple : ∀ (O : Mat) (d : Coord), O.transpose * O = 1 → d 2 ≤ d 1 → d 1 < d 0 →
    rotate O (Matrix.diagonal d) ∈ U ∧
    ∀ H : Mat, (∀ a b, H a b = H b a) → ∃ e r, Branch F O d H e r

def Lift (F : Entries → Entries) (J : CoreJet) : Prop :=
  ∀ k, ∃ e r, Branch F J.O J.eig (J.q k) e r ∧ J.v k = velocity e ∧ J.p k = variation e

variable {U : Set Entries} {F : Entries → Entries} {J : CoreJet}

theorem Lift.realized (h : Lift F J) : Realized J := by
  intro k
  obtain ⟨e, r, hb, hv, hp⟩ := h k
  exact ⟨e, r, hb.1, hv, hp⟩

theorem Lift.projection (h : Lift F J) : F (entries J.Q) = entries J.P := by
  obtain ⟨e, r, hb, _⟩ := h 0
  have he := hb.2.self_of_nhds
  rw [path, zero_smul, add_zero] at he
  refine he.trans ?_
  funext i j
  simp [rotate, entries, Matrix.mul_apply, projector, hb.1.base, CoreJet.P]

theorem rotate_path (O : Mat) (d : Coord) (H : Mat) (t : ℝ) :
    rotate O (path d H t) = rotate O (Matrix.diagonal d) + t • rotate O H := by
  simp only [rotate, path, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem Curve.rotate_derivative {d : Coord} {H : Mat} {e : ℝ → Coord} {r : ℝ → ℝ}
    (h : Curve d H e r) (O : Mat) (i j : Fin 3) :
    HasDerivAt (fun t => rotate O (projector (e t)) i j) (rotate O (variation e) i j) 0 := by
  have hp (a b : Fin 3) :
      HasDerivAt (fun t => projector (e t) a b) (variation e a b) 0 :=
    (h.product a b).differentiableAt.hasDerivAt
  simp only [rotate, entries, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun b _ =>
    (HasDerivAt.fun_sum fun a _ => (hp a b).const_mul (O i a)).mul_const (O.transpose b j)

/-- Identify the laboratory derivative with the Fréchet derivative used
in the Sobolev chain rule. This also proves independence of local sign. -/
theorem Lift.derivative (h : Lift F J) (hk : Kato U F) (hg : 0 < J.gap)
    (k i j : Fin 3) :
    J.dP k i j = fderiv ℝ (fun A => F A i j) (entries J.Q) (entries (J.dQ k)) := by
  obtain ⟨e, r, hb, _, hp⟩ := h k
  have hu : entries J.Q ∈ U :=
    (hk.simple J.O J.eig J.ortho J.order₂₃ (sub_pos.mp hg)).1
  have hf := ((hk.smooth i j).contDiffAt (hk.domain.mem_nhds hu)).differentiableAt
    (by simp)
  have hd : HasDerivAt (fun t : ℝ => entries J.Q + t • entries (J.dQ k))
      (entries (J.dQ k)) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (entries (J.dQ k))).const_add
      (entries J.Q))
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  rw [CoreJet.dP, hp]
  apply (hb.1.rotate_derivative J.O i j).unique
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hb.2] with t ht
  rw [rotate_path] at ht
  exact congrFun (congrFun ht.symm i) j

/-- Complete arbitrary spectral and gradient data. No measurable selection
of the other two eigenvectors or of the local curves is needed. -/
theorem Kato.complete (hk : Kato U F) (J : CoreJet) :
    ∃ (p : Fin 3 → Mat) (v : Fin 3 → Coord),
      0 < J.gap → Lift F { J with p := p, v := v } := by
  by_cases hg : 0 < J.gap
  · have h := (hk.simple J.O J.eig J.ortho J.order₂₃ (sub_pos.mp hg)).2
    choose e r hb using fun k => h (J.q k) (J.symm k)
    exact ⟨fun k => variation (e k), fun k => velocity (e k),
      fun _ k => ⟨e k, r k, hb k, rfl, rfl⟩⟩
  · exact ⟨0, 0, fun h => (hg h).elim⟩

end Spectral
end Nematic
