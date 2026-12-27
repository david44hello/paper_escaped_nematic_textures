-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.ColloidDegree

@[expose] public section

noncomputable section
open Filter Set MeasureTheory Matrix
open scoped Real Topology
namespace Nematic
namespace Colloid

/-! Identification with the Brezis–Coron–Lieb current. This lets the
classical degree formula be stated for ordinary smooth maps, independently
of director frames and of any energy. -/

theorem rotated_triple (e : Frame) (u v w : Coord) :
    (e.O *ᵥ u) ⬝ᵥ ((e.O *ᵥ v) ⨯₃ (e.O *ᵥ w)) = u ⬝ᵥ (v ⨯₃ w) := by
  have hm : Matrix.of ![e.O *ᵥ u, e.O *ᵥ v, e.O *ᵥ w] = Matrix.of ![u,v,w] * e.Oᵀ := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [triple_product_eq_det, triple_product_eq_det]
  have hh := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_transpose, e.orient, mul_one] at hh
  exact hh

theorem rotated_cross (e : Frame) (u v : Coord) :
    (e.O *ᵥ u) ⨯₃ (e.O *ᵥ v) = e.O *ᵥ (u ⨯₃ v) := by
  have he : e.O * e.Oᵀ = 1 := mul_eq_one_comm.mp e.ortho
  have ht (z : Coord) : z ⬝ᵥ ((e.O *ᵥ u) ⨯₃ (e.O *ᵥ v)) = z ⬝ᵥ (e.O *ᵥ (u ⨯₃ v)) := by
    have h := rotated_triple e (e.Oᵀ *ᵥ z) u v
    rw [Matrix.mulVec_mulVec, he, Matrix.one_mulVec] at h
    rw [h, dotProduct_comm (e.Oᵀ *ᵥ z), Matrix.dotProduct_transpose_mulVec]
  funext i
  simpa using ht (Pi.single i 1)

theorem frame_component (e : Frame) (j : Jet) (i l : Fin 3) :
    e.axis ⬝ᵥ ((e.lab j)ᵀ i ⨯₃ (e.lab j)ᵀ l) =
    (e.O *ᵥ j.matrix 0) i * (e.O *ᵥ j.matrix 1) l -
    (e.O *ᵥ j.matrix 0) l * (e.O *ᵥ j.matrix 1) i := by
  have he : e.O *ᵥ axial 1 = e.axis := by
    funext m
    simp [Frame.axis, axial, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hc (m : Fin 3) : (e.lab j)ᵀ m = e.O *ᵥ ((j.matrix * e.Oᵀ)ᵀ m) := by
    funext p
    rw [Frame.lab, Matrix.mul_assoc]
    rfl
  rw [hc, hc, ← he, rotated_triple]
  simp [cross_apply, axial, dotProduct, Fin.sum_univ_succ, Matrix.mul_apply, Matrix.mulVec,
    mul_comm]

theorem frame_current (e : Frame) (j : Jet) :
    topVector e.axis (e.lab j) = e.O *ᵥ minors j := by
  have h : j.matrix 0 ⨯₃ j.matrix 1 = minors j := by
    funext i
    fin_cases i <;> simp [cross_apply, Jet.matrix, minors, Jet.dx, Jet.dy, Jet.det] <;> ring
  rw [← h, ← rotated_cross]
  rw [topVector, frame_component, frame_component, frame_component, cross_apply]

theorem current_eq_bcl {P : Surface} {d : Director} {A : Finset Space}
    (hn : Texture P d A) {x : Space} (hx : x ∈ P.ext.region \ (A : Set Space)) :
    current d x = bcl d.n x := by
  have hg : derivativeMatrix d.n x = d.G x := by
    ext i j
    exact (hn.gradient x hx i j).symm
  rw [bcl, hg, Director.n, Director.G, frame_current]
  rfl

end Colloid
end Nematic
