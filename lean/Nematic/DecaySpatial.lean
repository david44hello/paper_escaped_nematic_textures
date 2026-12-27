-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.DecayTensor

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Real Topology
namespace Nematic
namespace Decay

/-- Cauchy–Schwarz for a contraction dominated pointwise in squared form.
Integrate a nonnegative quadratic before taking its discriminant. -/
theorem integral_cs {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f a b : X → ℝ} (hf : Integrable f μ) (ha : Integrable a μ) (hb : Integrable b μ)
    (hna : ∀ x, 0 ≤ a x) (hnb : ∀ x, 0 ≤ b x)
    (h : ∀ x, (f x)^2 ≤ a x * b x) :
    |∫ x, f x ∂μ| ≤ √(∫ x, a x ∂μ) * √(∫ x, b x ∂μ) := by
  have q (t : ℝ) : 0 ≤ (∫ x, a x ∂μ) * (t*t) + (2 * ∫ x, f x ∂μ) * t + ∫ x, b x ∂μ := by
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
      ← integral_add (ha.mul_const _) ((hf.const_mul _).mul_const _),
      ← integral_add (show Integrable (fun x => a x * (t*t) + 2 * f x * t) μ from
        (ha.mul_const _).add ((hf.const_mul _).mul_const _)) hb]
    apply integral_nonneg
    intro x
    change 0 ≤ a x * (t*t) + 2 * f x * t + b x
    rcases (hna x).eq_or_lt with hx|hx
    · have hx2 := h x
      rw [← hx, zero_mul] at hx2
      have hz : f x = 0 := by nlinarith [sq_nonneg (f x)]
      rw [← hx, hz]
      simpa using hnb x
    · apply nonneg_of_mul_nonneg_right _ hx
      linarith only [sq_nonneg (a x * t + f x), h x]
  have hq := discrim_le_zero q
  unfold discrim at hq
  rw [← Real.sqrt_mul (integral_nonneg hna)]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  linarith only [hq]

def laplacian (v : Space → Coord) (x : Space) (i : Fin 3) :=
  ∑ j, fderiv ℝ (fun y => gradient v y i j) x (basis j)

theorem strain_identity (A : Mat) :
    2 * frob (symmPart A) = frob A + (A * A).trace := by
  simp [symmPart, frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem Rate.tr (r : Rate) (e : Frame) (A : Mat) (hs : r.lab e = symmPart A)
    (ht : A.trace = 0) : r.a + r.b + r.d = 0 := by
  have h : (r.lab e).trace = r.matrix.trace := by
    unfold lab
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, e.ortho, one_mul]
  rw [hs] at h
  simp [symmPart, Rate.matrix, Matrix.trace, Matrix.diag, Fin.sum_univ_succ] at h ht
  linarith

/-- In a sphere-valued extension the vertical component has a maximum
at every anchored point. Thus its entire gradient vanishes there. -/
theorem wall_row (d : Director) (x : Space) (h : d.n x = axial 1) (l : Fin 3) :
    gradient d.n x 2 l = 0 := by
  have hm : IsLocalMax (fun y => d.n y 2) x := by
    apply Eventually.of_forall
    intro y
    change d.n y 2 ≤ d.n x 2
    rw [h]
    change (d.frame y).axis 2 ≤ 1
    have hs := sinSq_nonneg (d.frame y)
    unfold sinSq at hs
    nlinarith
  simp [gradient, hm.fderiv_eq_zero]

namespace Slice
variable (s : Slice) (B : Body) (p : Parameters)

def Dzz (x : Space) := (s.r x).lab (s.d.frame x) 2 2
def Hz (x : Space) := (s.r x).field (s.d.frame x) p 2
def S := √(∫ x, sinSq (s.d.frame x) ∂B.μ)
def G := √(s.d.grad B)
def U := √(∫ x, lengthSq (s.u x) ∂B.μ)
def D := √(∫ x, (s.r x).sq ∂B.μ)
def H := √(∫ x, (s.r x).hSq p ∂B.μ)

def power := ∫ x, p.ζ * (s.r x).d ∂B.μ

/-- Pointwise equations and boundary data used in Step 4.3. -/
structure Equations : Prop where
  noSlip : ∀ᵐ x ∂B.σ, s.u x = 0
  anchored : s.d.strong B
  trace : ∀ᵐ x ∂B.σ, s.d.n x = s.d.tr x
  jet : ∀ᵐ x ∂B.μ, gradient s.d.n x = s.d.G x
  strain : ∀ᵐ x ∂B.μ, (s.r x).lab (s.d.frame x) = symmPart (gradient s.u x)
  incompressible : ∀ᵐ x ∂B.μ, (gradient s.u x).trace = 0
  cone : ∀ᵐ x ∂B.μ, p.c ≤ s.d.n x 2
  molecular : ∀ᵐ x ∂B.μ, ∀ i, (s.r x).field (s.d.frame x) p i =
    p.K * (laplacian s.d.n x i + (s.d.jet x).grad * s.d.n x i)

/-- Integrability of the densities for the smooth solution. -/
structure Finite : Prop where
  sin : Integrable (fun x => sinSq (s.d.frame x)) B.μ
  distance : Integrable (fun x => tilt (s.d.frame x)) B.μ
  grad : Integrable (fun x => (s.d.jet x).grad) B.μ
  lap : Integrable (fun x => laplacian s.d.n x 2) B.μ
  field : Integrable (fun x => (s.r x).hSq p) B.μ
  vertical : Integrable (s.Hz p) B.μ
  strain : Integrable (fun x => (s.r x).sq) B.μ
  longitudinal : Integrable (fun x => (s.r x).d) B.μ
  zz : Integrable s.Dzz B.μ
  phi : Integrable (fun x => (s.r x).phi p) B.μ
  velocity : Integrable (fun x => lengthSq (s.u x)) B.μ
  gradient : Integrable (fun x => frob (Decay.gradient s.u x)) B.μ
  cross : Integrable (fun x => (Decay.gradient s.u x * Decay.gradient s.u x).trace) B.μ

/-- Divergence theorem for the vertical components, and the two integrations
by parts exchanging the derivative indices for a no-slip velocity. -/
structure IntegrationByParts : Prop where
  director : (∫ x, laplacian s.d.n x 2 ∂B.μ) =
    ∫ x, ∑ j, gradient s.d.n x 2 j * B.ν x j ∂B.σ
  velocity : (∫ x, gradient s.u x 2 2 ∂B.μ) = ∫ x, s.u x 2 * B.ν x 2 ∂B.σ
  exchange : (∀ᵐ x ∂B.σ, s.u x = 0) →
    (∫ x, (gradient s.u x * gradient s.u x).trace ∂B.μ) =
    ∫ x, (gradient s.u x).trace^2 ∂B.μ

/-- Dirichlet Poincaré applied to a vector field with constant boundary value. -/
def Dirichlet (B : Body) (lam : ℝ) (v : Space → Coord) (b : Coord) : Prop :=
  (∀ᵐ x ∂B.σ, v x = b) →
    lam * (∫ x, lengthSq (v x - b) ∂B.μ) ≤ ∫ x, frob (gradient v x) ∂B.μ

structure Poincare : Prop where
  director : Dirichlet B p.lam s.d.n (axial 1)
  velocity : Dirichlet B p.lam s.u 0

theorem S_sq : s.S B ^ 2 = ∫ x, sinSq (s.d.frame x) ∂B.μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sinSq_nonneg _)

theorem G_sq : s.G B ^ 2 = s.d.grad B :=
  Real.sq_sqrt (integral_nonneg fun _ => Jet.grad_nonneg _)

theorem U_sq : s.U B ^ 2 = ∫ x, lengthSq (s.u x) ∂B.μ :=
  Real.sq_sqrt (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem D_sq : s.D B ^ 2 = ∫ x, (s.r x).sq ∂B.μ :=
  Real.sq_sqrt (integral_nonneg fun _ => Rate.sq_nonnegative _)

theorem H_sq : s.H B p ^ 2 = ∫ x, (s.r x).hSq p ∂B.μ :=
  Real.sq_sqrt (integral_nonneg fun _ => Rate.hSq_nonnegative _ _)

theorem energy_eq : s.energy B p = p.ρ/2 * (s.U B)^2 + p.K/2 * (s.G B)^2 := by
  unfold energy kinetic Director.elastic
  simp_rw [Jet.equal_energy]
  rw [integral_const_mul, s.U_sq, s.G_sq]
  rfl

variable {s B p}

theorem Equations.wall (h : s.Equations B p) : ∀ᵐ x ∂B.σ, s.d.n x = axial 1 := by
  filter_upwards [h.trace, h.anchored] with x hx ht
  exact hx.trans ht

theorem laplacian_integral (h : s.Equations B p) (ibp : s.IntegrationByParts B) :
    (∫ x, laplacian s.d.n x 2 ∂B.μ) = 0 := by
  rw [ibp.director]
  apply integral_eq_zero_of_ae
  filter_upwards [h.wall] with x hn
  change ∑ j, gradient s.d.n x 2 j * B.ν x j = 0
  exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (wall_row s.d x hn j) _

theorem director_poincare (hp : p.Positive) (h : s.Equations B p) (fin : s.Finite B p)
    (pc : s.Poincare B p) : √p.lam * s.S B ≤ s.G B := by
  have he : (∫ x, frob (gradient s.d.n x) ∂B.μ) = s.d.grad B := by
    apply integral_congr_ae
    filter_upwards [h.jet] with x hx
    rw [hx]
    exact (s.d.frame x).lab_grad _
  have hsin := integral_mono fin.sin fin.distance fun x => sinSq_le_tilt (s.d.frame x)
  have h1 := (mul_le_mul_of_nonneg_left hsin hp.dirichlet.le).trans
    ((pc.director h.wall).trans_eq he)
  unfold S G
  rw [← Real.sqrt_mul hp.dirichlet.le]
  exact Real.sqrt_le_sqrt h1

theorem velocity_poincare (h : s.Equations B p) (fin : s.Finite B p)
    (ibp : s.IntegrationByParts B) (pc : s.Poincare B p) :
    p.lam * (s.U B)^2 ≤ 2 * (s.D B)^2 := by
  have hc : (∫ x, (gradient s.u x * gradient s.u x).trace ∂B.μ) = 0 := by
    rw [ibp.exchange h.noSlip]
    apply integral_eq_zero_of_ae
    filter_upwards [h.incompressible] with x hx
    simp [hx]
  rw [U_sq, D_sq]
  calc
    _ ≤ ∫ x, frob (gradient s.u x) ∂B.μ := by simpa using pc.velocity h.noSlip
    _ = ∫ x, frob (gradient s.u x) + (gradient s.u x * gradient s.u x).trace ∂B.μ := by
      rw [integral_add fin.gradient fin.cross, hc, add_zero]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [h.strain] with x hx
      rw [← strain_identity, ← hx, Rate.frob_eq]

theorem dissipation_floor (hp : p.Positive) (h : s.Equations B p) (fin : s.Finite B p) :
    (1/p.γ) * (s.H B p)^2 + 2 * p.η * (s.D B)^2 ≤ s.dissipation B p := by
  rw [H_sq, D_sq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (fin.field.const_mul _) (fin.strain.const_mul _)]
  apply integral_mono_ae ((fin.field.const_mul _).add (fin.strain.const_mul _)) fin.phi
  filter_upwards [h.strain, h.incompressible] with x hx hu
  exact (s.r x).floor p hp ((s.r x).tr _ _ hx hu)

/-- The lower bound from the vertical molecular field equation. -/
theorem cone_integral (hp : p.Positive) (h : s.Equations B p) (fin : s.Finite B p)
    (ibp : s.IntegrationByParts B) :
    p.K * p.c * (s.G B)^2 ≤ ∫ x, s.Hz p x ∂B.μ := by
  calc
    _ = ∫ x, p.K * laplacian s.d.n x 2 + p.K * p.c * (s.d.jet x).grad ∂B.μ := by
      rw [integral_add (fin.lap.const_mul _) (fin.grad.const_mul _),
        integral_const_mul, integral_const_mul, laplacian_integral h ibp, mul_zero, zero_add, G_sq]
      rfl
    _ ≤ _ := by
      apply integral_mono_ae ((fin.lap.const_mul _).add (fin.grad.const_mul _)) fin.vertical
      filter_upwards [h.molecular, h.cone] with x hm hc
      change p.K * laplacian s.d.n x 2 + p.K * p.c * (s.d.jet x).grad ≤
        (s.r x).field (s.d.frame x) p 2
      rw [hm]
      linarith only [mul_le_mul_of_nonneg_left hc
        (mul_nonneg hp.elastic.le (s.d.jet x).grad_nonneg)]

theorem cone_coercivity (hp : p.Positive) (h : s.Equations B p) (fin : s.Finite B p)
    (ibp : s.IntegrationByParts B) (pc : s.Poincare B p) :
    p.K * p.c * √p.lam * s.G B ≤ s.H B p := by
  have hi : p.K * p.c * (s.G B)^2 ≤ s.H B p * s.S B :=
    (cone_integral hp h fin ibp).trans ((le_abs_self _).trans
      (integral_cs fin.vertical fin.field fin.sin (fun _ => Rate.hSq_nonnegative _ _)
        (fun _ => sinSq_nonneg _) (fun _ => Rate.field_bound _ _ _)))
  rcases (show 0 ≤ s.G B from Real.sqrt_nonneg _).eq_or_lt with hg|hg
  · rw [← hg, mul_zero]
    exact Real.sqrt_nonneg _
  apply le_of_mul_le_mul_right _ hg
  calc
    _ = √p.lam * (p.K * p.c * (s.G B)^2) := by ring
    _ ≤ √p.lam * (s.H B p * s.S B) := mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)
    _ = s.H B p * (√p.lam * s.S B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (director_poincare hp h fin pc) (Real.sqrt_nonneg _)

theorem vertical_strain_integral (h : s.Equations B p) (ibp : s.IntegrationByParts B) :
    (∫ x, s.Dzz x ∂B.μ) = 0 := by
  calc
    _ = ∫ x, gradient s.u x 2 2 ∂B.μ := by
      apply integral_congr_ae
      filter_upwards [h.strain] with x hx
      simp [Dzz, hx, symmPart]
    _ = 0 := by
      rw [ibp.velocity]
      apply integral_eq_zero_of_ae
      filter_upwards [h.noSlip] with x hx
      simp [hx]

theorem active_bound (h : s.Equations B p) (fin : s.Finite B p)
    (ibp : s.IntegrationByParts B) :
    |s.power B p| ≤ |p.ζ| * √2 * s.S B * s.D B := by
  have hi := integral_cs (fin.longitudinal.sub fin.zz) (fin.sin.const_mul 2) fin.strain
    (fun _ => mul_nonneg (by norm_num) (sinSq_nonneg _))
    (fun _ => Rate.sq_nonnegative _) (fun _ => Rate.active_tensor _ _)
  simp only [Pi.sub_apply, integral_sub fin.longitudinal fin.zz, vertical_strain_integral h ibp,
    sub_zero, integral_const_mul, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hi
  unfold power S D
  rw [integral_const_mul, abs_mul, mul_assoc |p.ζ|, mul_assoc |p.ζ|]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

end Slice
end Decay
end Nematic
