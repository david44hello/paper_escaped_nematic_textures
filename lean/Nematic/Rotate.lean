-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Axes

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped InnerProductSpace Matrix
open Flux

/-- Rotation of both coordinates of the tangential block, with the corresponding
rotation of the bend. The director is fixed. -/
def Jet.spin (j : Jet) (r s : ℝ) : Jet :=
  ⟨(r*j.a+s*j.c)*r + (r*j.b+s*j.d)*s,
   -(r*j.a+s*j.c)*s + (r*j.b+s*j.d)*r,
   (-s*j.a+r*j.c)*r + (-s*j.b+r*j.d)*s,
   -(-s*j.a+r*j.c)*s + (-s*j.b+r*j.d)*r,
   r*j.x+s*j.y, -s*j.x+r*j.y⟩

theorem Jet.spin_det (j : Jet) {r s : ℝ} (h : r^2+s^2 = 1) :
    (j.spin r s).det = j.det := by
  calc
    _ = (r^2+s^2)^2*j.det := by unfold spin det; ring
    _ = _ := by rw [h]; ring

theorem Jet.spin_dx (j : Jet) {r s : ℝ} (h : r^2+s^2 = 1) :
    (j.spin r s).dx = r*j.dx + s*j.dy := by
  calc
    _ = (r^2+s^2)*(r*j.dx+s*j.dy) := by unfold dx dy spin; ring
    _ = _ := by rw [h, one_mul]

theorem Jet.spin_energy (j : Jet) {r s : ℝ} (h : r^2+s^2 = 1) (S T k q : ℝ) :
    (j.spin r s).energy S T k q = j.energy S T k q := by
  have h1 : (j.spin r s).a + (j.spin r s).d = j.a+j.d := by
    unfold spin
    linear_combination (j.a+j.d)*h
  have h2 : (j.spin r s).c - (j.spin r s).b = j.c-j.b := by
    unfold spin
    linear_combination (j.c-j.b)*h
  have h3 : (j.spin r s).x^2 + (j.spin r s).y^2 = j.x^2+j.y^2 := by
    unfold spin
    linear_combination (j.x^2+j.y^2)*h
  unfold energy
  rw [h1, h2, h3, spin_det _ h]

theorem planar_alignment (x y : ℝ) :
    ∃ r s v : ℝ, r^2+s^2=1 ∧ v^2=x^2+y^2 ∧ -v*r=x ∧ -v*s=y := by
  rcases (show 0 ≤ x^2+y^2 by positivity).eq_or_lt with h|h
  · exact ⟨1,0,0,by norm_num,by linarith,by nlinarith [sq_nonneg y],by nlinarith [sq_nonneg x]⟩
  let v := √(x^2+y^2)
  have hv : v ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have hv2 : v^2 = x^2+y^2 := Real.sq_sqrt h.le
  refine ⟨-x/v,-y/v,v,?_,hv2,?_,?_⟩
  · rw [div_pow, div_pow, ← add_div, neg_sq, neg_sq, hv2, div_self h.ne']
  · field_simp
  · field_simp

theorem projection_parts (d : Director) (e x : Space) (he : ‖e‖ = 1) :
    let a := (d.frame x).proj e 0
    let b := (d.frame x).proj e 1
    a^2+b^2+d.u e x^2 = 1 ∧
    ⟪e, current d x⟫_ℝ = a*(d.jet x).dx + b*(d.jet x).dy + d.u e x*(d.jet x).det := by
  intro a b
  constructor
  · let f := d.frame x
    have hn : ‖(WithLp.toLp 2 (f.proj e) : Space)‖^2 = ‖e‖^2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Frame.proj, WithLp.ofLp_toLp, star_trivial]
      rw [← Matrix.dotProduct_transpose_mulVec f.Oᵀ, Matrix.mulVec_mulVec,
        Matrix.transpose_transpose, mul_eq_one_comm.mp f.ortho, Matrix.one_mulVec]
    rw [he, PiLp.norm_sq_eq_of_L2] at hn
    simpa [a, b, f, Director.u, Frame.u, Fin.sum_univ_succ, add_assoc] using hn
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [current, WithLp.ofLp_toLp, star_trivial]
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec (d.frame x).O, dotProduct_comm]
    change (d.frame x).proj e ⬝ᵥ minors (d.jet x) = _
    simp [dotProduct, Fin.sum_univ_succ, minors, a, b, Director.u, Frame.u, add_assoc]

def Director.ax (d : Director) (e x : Space) := ⟪e,current d x⟫_ℝ
def Director.trans (d : Director) (e x : Space) := (d.jet x).det - d.u e x * d.ax e x

theorem general_calibration (d : Director) (e x : Space) (he : ‖e‖ = 1)
    (S T k q ε : ℝ) (hS : 0 < S) (hT : 0 < T) (hk : 0 < k) (hs : ε=1 ∨ ε= -1) :
    transverseCoeff (min S T) k q (ε*d.u e x)*d.trans e x +
    (ε*weightW (min S T) k (d.u e x)+(min S T-q)*d.u e x)*d.ax e x ≤
      (d.jet x).energy S T k q := by
  obtain ⟨hn, hx⟩ := projection_parts d e x he
  obtain ⟨r,s,v,hr,hv,ha,hb⟩ := planar_alignment ((d.frame x).proj e 0) ((d.frame x).proj e 1)
  have hp : d.u e x ^ 2 + v^2 = 1 := by linarith
  have hax : ((d.jet x).spin r s).axialFlux (d.u e x) v = d.ax e x := by
    unfold Jet.axialFlux Director.ax
    rw [Jet.spin_det _ hr, Jet.spin_dx _ hr, hx, ← ha, ← hb]
    ring
  have h := calibration_both S T k q (d.u e x) v ε hS hT hk hp hs ((d.jet x).spin r s)
  unfold Jet.transverse at h
  rw [Jet.spin_det _ hr, hax, Jet.spin_energy _ hr] at h
  exact h

end Nematic
