-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted HubbardCoexistence definitions retain the Apache-2.0 license. See NOTICE.
module
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Hausdorff
@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff Matrix InnerProductSpace ENNReal
namespace Nematic
abbrev Space := EuclideanSpace ℝ (Fin 3)
noncomputable def weightW (Kmin K₃ u : ℝ) : ℝ := Real.sqrt (Kmin * (K₃ + (Kmin - K₃) * u ^ 2))
def keff (m b : ℝ) := ∫ u in (0:ℝ)..1, weightW m b u
def cap (m b u : ℝ) := ∫ t in u..1, weightW m b t
def gap (m b q u : ℝ) := (2 * cap m b u + (m-q)*(1-u^2))/(1-u^2)
def ratio (m b q : ℝ) : ℝ :=
  if b < m ∧ |m-q| < m-b then Real.sqrt (m*b*(1-(m-q)^2/(m*(m-b))))
  else min (2*m-q) q
/-- In a frame with third axis n, the first two rows of the gradient are (a,b,−x) and (c,d,−y). -/
structure Jet where (a b c d x y : ℝ)
def Jet.det (j : Jet) := j.a*j.d - j.b*j.c
def Jet.dx (j : Jet) := j.d*j.x - j.b*j.y
def Jet.dy (j : Jet) := j.a*j.y - j.c*j.x
def Jet.mass (j : Jet) := Real.sqrt (j.dx^2 + j.dy^2 + j.det^2)
def Jet.grad (j : Jet) := j.a^2+j.b^2+j.c^2+j.d^2+j.x^2+j.y^2
/-- Oseen–Frank density with splay s, twist t, bend k and saddle-splay q in the paper’s convention. -/
def Jet.energy (j : Jet) (s t k q : ℝ) := s/2*(j.a+j.d)^2 + t/2*(j.c-j.b)^2 + k/2*(j.x^2+j.y^2) - q*j.det
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Coord := Fin 3 → ℝ
def axial (c : ℝ) : Coord := ![0,0,c]
def Jet.matrix (j : Jet) : Mat := !![j.a, j.b, -j.x; j.c, j.d, -j.y; 0, 0, 0]
structure Frame where (O : Mat) (ortho : O.transpose * O = 1) (orient : O.det = 1)
def Frame.axis (e : Frame) : Coord := fun i => e.O i 2
def Frame.lab (e : Frame) (j : Jet) := e.O * j.matrix * e.O.transpose
def frob (M : Mat) := ∑ i, ∑ l, (M i l)^2
def nullTerm (M : Mat) := (M * M).trace - M.trace^2
def kpw (s t k q : ℝ) := min (2*s-q) (min (2*t-q) (min q k))
def kmin (s t k : ℝ) := min (min s t) k
structure Body where (region : Set Space) (σ : Measure Space) (ν : Space → Coord)
def Body.μ (D : Body) := volume.restrict D.region
structure Scalar where (val : Space → ℝ) (g : Space → Coord) (tr : Space → ℝ)
def Scalar.grad (f : Scalar) (x : Space) := ∑ i, (f.g x i)^2
def Scalar.mass (f : Scalar) (D : Body) := ∫ x, (f.val x)^2 ∂D.μ
def Scalar.cost (f : Scalar) (D : Body) := ∫ x, f.grad x ∂D.μ
def Scalar.H1 (f : Scalar) (D : Body) : Prop :=
  MemLp f.val 2 D.μ ∧ MemLp f.tr 2 D.σ ∧ (∀ i, MemLp (fun x => f.g x i) 2 D.μ) ∧
  ∀ (φ : Space → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i : Fin 3,
    (∫ x, f.val x * fderiv ℝ φ x (EuclideanSpace.single i 1) + f.g x i * φ x ∂D.μ) =
    (∫ x, f.tr x * φ x * D.ν x i ∂D.σ)
structure Director where (frame : Space → Frame) (jet : Space → Jet) (tr : Space → Coord)
def Director.n (d : Director) (x : Space) := (d.frame x).axis
def Director.G (d : Director) (x : Space) := (d.frame x).lab (d.jet x)
def Director.component (d : Director) (i : Fin 3) : Scalar :=
  ⟨fun x => d.n x i, fun x l => d.G x i l, fun x => d.tr x i⟩
def Director.H1 (d : Director) (D : Body) : Prop := (∀ i, (d.component i).H1 D) ∧
    ∀ᵐ x ∂D.σ, d.tr x 0 ^ 2 + d.tr x 1 ^ 2 + d.tr x 2 ^ 2 = 1
def Director.elastic (d : Director) (D : Body) (s t k q : ℝ) := ∫ x, (d.jet x).energy s t k q ∂D.μ
def Director.strong (d : Director) (D : Body) := ∀ᵐ x ∂D.σ, d.tr x = axial 1
def Director.uniform (d : Director) (D : Body) (c : ℝ) := (∀ᵐ x ∂D.μ, d.n x = axial c ∧ (d.jet x).grad = 0) ∧
    ∀ᵐ x ∂D.σ, d.tr x = axial c
def Director.wall (d : Director) (D : Body) := ∫ x, 1-(d.tr x 2)^2 ∂D.σ
def Director.total (d : Director) (D : Body) (s t k q W h : ℝ) :=
  d.elastic D s t k q + W/2 * d.wall D - h/2 * (d.component 0).mass D
structure FiniteJet {X : Type*} [MeasurableSpace X] (μ : Measure X) (j : X → Jet) : Prop where
  (a : MemLp (fun x => (j x).a) 2 μ) (b : MemLp (fun x => (j x).b) 2 μ) (c : MemLp (fun x => (j x).c) 2 μ)
  (d : MemLp (fun x => (j x).d) 2 μ) (x : MemLp (fun x => (j x).x) 2 μ) (y : MemLp (fun x => (j x).y) 2 μ)
def vertical : Director := ⟨fun _ => ⟨1, by simp, by simp⟩, fun _ => ⟨0,0,0,0,0,0⟩, fun _ => axial 1⟩
namespace Flux
def minors (j : Jet) : Coord := ![j.dx, j.dy, j.det]
def current (d : Director) (x : Space) : Space := WithLp.toLp 2 ((d.frame x).O *ᵥ minors (d.jet x))
end Flux
end Nematic
namespace HubbardCoexistence
section ContinuumPart
open scoped BigOperators
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
def IsTest (Ω : Set (Space d)) (u : Space d → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω
def dirichletEnergy (u : Space d → ℝ) : ℝ := ∫ x, ‖fderiv ℝ u x‖ ^ 2
def l2Mass (u : Space d → ℝ) : ℝ := ∫ x, u x ^ 2
def dirichletEig (k : ℕ) (Ω : Set (Space d)) : ℝ :=
  sInf {μ : ℝ | ∃ W : Submodule ℝ (Space d → ℝ), Module.finrank ℝ W = k ∧
    (∀ u ∈ W, IsTest Ω u) ∧ ∀ u ∈ W, dirichletEnergy u ≤ μ * l2Mass u}
end ContinuumPart
end HubbardCoexistence
namespace Nematic
def firstDirichlet (Ω : Set Space) := HubbardCoexistence.dirichletEig 1 Ω
namespace Published
def DirichletBound (D : Body) : Prop := ∀ f : Scalar, f.H1 D → (∀ᵐ x ∂D.σ, f.tr x = 0) →
    firstDirichlet D.region * f.mass D ≤ f.cost D
end Published
open Flux
structure Charges where (size : ℕ) (a : Fin size → Space) (d : Fin size → ℤ)
def Charges.eval (c : Charges) (f : Space → ℝ) : ℝ := ∑ i, (c.d i : ℝ) * f (c.a i)
def Charges.moment (c : Charges) : Space := ∑ i, (c.d i : ℝ) • c.a i
def Charges.length (c : Charges) : ℝ := sSup {v : ℝ | ∃ f : Space → ℝ, LipschitzWith 1 f ∧ v = c.eval f}
end Nematic
namespace Nematic
def wallCost (m b q a u : ℝ) : ℝ := 2*π*cap m b u + π*(m-q)*(1-u^2) + π*a*u^2
open Flux
def Frame.proj (e : Frame) (a : Space) : Coord := e.Oᵀ *ᵥ (WithLp.ofLp a)
def Frame.u (e : Frame) (a : Space) : ℝ := e.proj a 2
def Director.u (d : Director) (e : Space) (x : Space) : ℝ := (d.frame x).u e
/-- **Theorem 1, effective constant.** For m, k > 0, integrating the weight from zero to one gives a formula
with inverse hyperbolic sine for k < m and inverse sine for k > m. The integral equals m for k = m. -/
theorem keff_closed (m k : ℝ) (hm : 0 < m) (hk : 0 < k) :
    keff m k = if k < m then
      1/2 * √m * (√m + k / √(m-k) * Real.arsinh (√((m-k)/k)))
      else if k = m then m else
      1/2 * √m * (√m + k / √(k-m) * Real.arcsin (√((k-m)/k))) := by sorry
end Nematic
namespace Nematic
def speed (m b : ℝ) (twist : Bool) (u : ℝ) :=
  (1-u^2) * (if twist then weightW m b u / m else m / weightW m b u)
open scoped Pointwise RealInnerProductSpace
namespace Sphere
abbrev Point := Metric.sphere (0 : Space) 1
abbrev area : Measure Point := (volume : Measure Space).toSphere
end Sphere
end Nematic
namespace Nematic
open scoped RealInnerProductSpace
namespace Sphere
def axis (i : Fin 3) : Space := EuclideanSpace.single i 1
def positive : Bool → Space
  | false => 0
  | true => axis 0 + axis 1
def negative : Bool → Space
  | false => axis 0
  | true => axis 1
abbrev Matching := Equiv.Perm Bool
def cost (c : Space → ℝ) (σ : Matching) : ℝ := ∑ i, c (negative (σ i) - positive i)
def Lmin : ℝ := ⨅ σ : Matching, cost (fun v => ‖v‖) σ
def gamma (m b : ℝ) (p : Point) (v : Space) : ℝ := √(m^2 * ⟪p.val, v⟫^2 + m*b * (‖v‖^2 - ⟪p.val, v⟫^2))
/-- **Alternating square, order of minimization.** For alternating unit charges on the unit square and fixed
m > 0, the ratio of the sphere integral of the minimum matching cost to the minimum of the sphere
integrals tends to 2 − √2 as bend decreases to zero. -/
theorem fiber_ratio_limit (m : ℝ) (hm : 0 < m) :
    Tendsto (fun b => (∫ p, ⨅ σ : Matching, cost (gamma m b p) σ ∂area) /
      (⨅ σ : Matching, ∫ p, cost (gamma m b p) σ ∂area)) (𝓝[>] 0) (𝓝 (2 - √2)) := by sorry
end Sphere
end Nematic
namespace Nematic
namespace Cylinder
open Flux
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def embed (p : ℝ × Plane) : Space := !₂[p.2 0,p.2 1,p.1]
def disk (R : ℝ) := Metric.ball (0 : Plane) R
def dz (L : ℝ) := volume.restrict (Ioo (0:ℝ) L)
def area (R : ℝ) := volume.restrict (disk R)
end Cylinder
/-- For m and b positive and |u| ≤ 1, this is h_*(u) minus m, with b the bend modulus. -/
def shift (m b u : ℝ) := 2*m*(m-b)*u*∫ s in (0:ℝ)..1, s^2 / weightW m b (u*s)
namespace Cylinder
structure EndTrace where (n : Plane → Coord) (g : Plane → Mat)
def EndTrace.flux (t : EndTrace) (R : ℝ) (h : ℝ → ℝ) :=
  ∫ y, h (t.n y 2) * (t.n y 0*t.g y 2 0+t.n y 1*t.g y 2 1 -
    t.n y 2*(t.g y 0 0+t.g y 1 1)) ∂area R
def matchEnds (R m k q : ℝ) (lo hi : EndTrace) := ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
    hi.flux R (fun u => q - (m + shift m k (ε*u))) = lo.flux R (fun u => q - (m + shift m k (ε*u)))
end Cylinder
namespace Colloid
open Flux
structure Surface where
  (body : Body) (open_region : IsOpen body.region) (bounded : Bornology.IsBounded body.region)
  (supported : ∀ᵐ x ∂body.σ, x ∈ frontier body.region) (basis : Space → Frame)
  axis : ∀ x ∈ frontier body.region, body.ν x = (basis x).axis
  support : Convex ℝ body.region → ∀ x ∈ frontier body.region, ∀ y ∈ closure body.region,
    inner ℝ (WithLp.toLp 2 (body.ν x) : Space) (y - x) ≤ 0
  (curve : Space → Fin 3 → ℝ → Space)
  start : ∀ x ∈ frontier body.region, ∀ i, curve x i 0 = x
  along : ∀ x ∈ frontier body.region, ∀ i, ∀ᶠ t in 𝓝 0, curve x i t ∈ frontier body.region
  velocity : ∀ x ∈ frontier body.region, ∀ i : Fin 3, i ≠ 2 → ∀ l : Fin 3,
    HasDerivAt (fun t => curve x i t l) ((basis x).O l i) 0
  (κ₁ : Space → ℝ) (κ₂ : Space → ℝ)
  principal : ∀ x ∈ frontier body.region, ∀ i : Fin 3, i ≠ 2 → ∀ l : Fin 3,
    HasDerivAt (fun t => body.ν (curve x i t) l)
      ((if i = 0 then κ₁ x else κ₂ x) * (basis x).O l i) 0
def Surface.tang (P : Surface) (f : Space → Coord) (x : Space) : Mat :=
  Matrix.of fun i j => ∑ l, (P.basis x).O l i * deriv (fun t => f (P.curve x j t) l) 0
def Surface.ext (P : Surface) : Body := ⟨(closure P.body.region)ᶜ, P.body.σ, fun x => -P.body.ν x⟩
def Surface.mean (P : Surface) (x : Space) := (P.κ₁ x + P.κ₂ x) / 2
def Surface.gauss (P : Surface) (x : Space) := P.κ₁ x * P.κ₂ x
def Surface.meanIntegral (P : Surface) := ∫ x, P.mean x ∂P.body.σ
def lengthExt (P : Surface) (d : Director) := (∫ x, ‖current d x‖ ∂P.ext.μ) / (4 * π)
def Anchored (P : Surface) (d : Director) := EqOn d.n P.body.ν (frontier P.body.region)
def saddle (v : Coord) (A : Mat) : Coord := A *ᵥ v - A.trace • v
def boundaryFlux (P : Surface) (d : Director) (x : Space) :=
  saddle ((P.basis x).Oᵀ *ᵥ d.n x) (P.tang d.n x) ⬝ᵥ ((P.basis x).Oᵀ *ᵥ P.ext.ν x)
def NullTrace (P : Surface) (d : Director) : Prop :=
  (∫ x, nullTerm (d.G x) ∂P.ext.μ) = ∫ x, boundaryFlux P d x ∂P.body.σ
variable {P : Surface} {d : Director} {s t k q : ℝ}
def comparison (P : Surface) (d : Director) (s t k q r : ℝ) :=
  4 * π * ratio (min s t) k r * lengthExt P d + (q - r) * P.meanIntegral
end Colloid
open Metric
namespace Colloid
def radial (c : Space) (r : ℝ) (x : Space) : Coord := fun i => (x i - c i) / r
def UnitMap (f : Space → Coord) := ∀ x, f x 0 ^ 2 + f x 1 ^ 2 + f x 2 ^ 2 = 1
structure Degree where
  (val : Set Space → (Space → Coord) → ℤ)
  congr : ∀ {U f g}, EqOn f g (frontier U) → val U f = val U g
  (constant : ∀ U v, val U (fun _ => v) = 0)
  add : ∀ {U V f}, IsOpen U → Bornology.IsBounded U → IsOpen V → Bornology.IsBounded V →
    Disjoint (closure U) (closure V) → UnitMap f → ContinuousOn f (frontier (U ∪ V)) →
    val (U ∪ V) f = val U f + val V f
  annulus : ∀ {U V f}, IsOpen U → IsOpen V → Bornology.IsBounded V → closure U ⊆ V →
    UnitMap f → ContinuousOn f (closure V \ U) → val V f = val U f
def LocalDegrees (deg : Degree) (d : Director) (A : Finset Space) (charge : Space → ℤ) :=
  ∀ a ∈ A, ∀ᶠ r in 𝓝[>] (0 : ℝ), deg.val (ball a r) d.n = charge a
structure Texture (P : Surface) (d : Director) (A : Finset Space) : Prop where
  (finite : FiniteJet P.ext.μ d.jet) (defects : ∀ a ∈ A, a ∈ P.ext.region)
  smooth : ContDiffOn ℝ ∞ d.n (P.ext.region \ (A : Set Space))
  gradient : ∀ x ∈ P.ext.region \ (A : Set Space), ∀ i j : Fin 3,
    d.G x i j = fderiv ℝ (fun y => d.n y i) x (EuclideanSpace.single j 1)
  continuous : ContinuousOn d.n (P.body.regionᶜ \ (A : Set Space))
  far : ∃ K : Set Space, IsCompact K ∧ ∃ v : Coord, ∀ x ∉ K, d.n x = v
  (anchored : Anchored P d)
end Colloid
end Nematic
namespace Nematic
open Matrix
namespace Colloid
def topVector (n : Coord) (M : Mat) : Coord :=
  ![n ⬝ᵥ (Mᵀ 1 ⨯₃ Mᵀ 2), n ⬝ᵥ (Mᵀ 2 ⨯₃ Mᵀ 0), n ⬝ᵥ (Mᵀ 0 ⨯₃ Mᵀ 1)]
def derivativeMatrix (f : Space → Coord) (x : Space) : Mat :=
  Matrix.of fun i j => fderiv ℝ (fun y => f y i) x (EuclideanSpace.single j 1)
def bcl (f : Space → Coord) (x : Space) : Space := WithLp.toLp 2 (topVector (f x) (derivativeMatrix f x))
end Colloid
end Nematic
namespace Nematic
open Metric
namespace Colloid
abbrev Direction := sphere (0 : Space) 1
abbrev area := (volume : Measure Space).toSphere
def ray (c : Space) (r : ℝ) (u : Direction) := c + r • (u : Space)
end Colloid
end Nematic
namespace Nematic
open Metric Matrix
namespace Colloid
def scaledPosition (f : Space → ℝ) (x : Space) : Coord := fun i => f x * x i
def hedgehog := scaledPosition (fun x => ‖x‖⁻¹)
def DegreeFormula (deg : Degree) : Prop := ∀ (f : Space → Coord) (c : Space) (r : ℝ), 0 < r →
    (∀ x ∈ sphere c r, ‖(WithLp.toLp 2 (f x) : Space)‖ = 1) → (∀ x ∈ sphere c r, ContDiffAt ℝ ∞ f x) →
    r^2 * (∫ u : Direction, inner ℝ (bcl f (ray c r u)) (u : Space) ∂area) =
      4 * π * (deg.val (ball c r) f : ℝ)
end Colloid
end Nematic
namespace Nematic
open Metric
namespace Colloid
variable {A : Finset Space} {c : Space} {R D r : ℝ}
def ClearAnnulus (A : Finset Space) (c : Space) (R D : ℝ) := ∀ a ∈ A, dist a c ∉ Ioo R D
end Colloid
end Nematic
namespace Nematic
structure CoreJet where
  (O : Mat) (ortho : O.transpose * O = 1) (eig : Coord) (order₁₂ : eig 1 ≤ eig 0) (order₂₃ : eig 2 ≤ eig 1)
  (traceless : ∑ a, eig a = 0) (q : Fin 3 → Mat) (symm : ∀ k i j, q k i j = q k j i) (p : Fin 3 → Mat)
  (v : Fin 3 → Coord)
namespace CoreJet
def lab (J : CoreJet) (A : Mat) : Mat := J.O * A * J.O.transpose
def Q (J : CoreJet) : Mat := J.lab (Matrix.diagonal J.eig)
def P (J : CoreJet) : Mat := Matrix.of fun i j => J.O i 0 * J.O j 0
def gap (J : CoreJet) : ℝ := J.eig 0 - J.eig 1
def dQ (J : CoreJet) (k : Fin 3) : Mat := J.lab (J.q k)
def dP (J : CoreJet) (k : Fin 3) : Mat := J.lab (J.p k)
def gradQ (J : CoreJet) : ℝ := ∑ k, frob (J.dQ k)
def gradP (J : CoreJet) : ℝ := ∑ k, frob (J.dP k)
def gradE (J : CoreJet) : ℝ := ∑ k, ∑ a, (J.v k a)^2
def divSq (J : CoreJet) : ℝ := ∑ k, (∑ i, J.dQ i i k)^2
def mixed (J : CoreJet) : ℝ := ∑ i, ∑ j, ∑ k, J.dQ i j k * J.dQ j i k
structure Differential (J : CoreJet) : Prop where
  (normal : ∀ k, J.v k 0 = 0)
  eigen : ∀ k a, a ≠ 0 → J.q k a 0 = (J.eig 0 - J.eig a) * J.v k a
  projection : ∀ k a b, J.p k a b =
    J.v k a * (if b = 0 then 1 else 0) + (if a = 0 then 1 else 0) * J.v k b
def primary (J : CoreJet) (L₁ : ℝ) (fB : Mat → ℝ) (feq : ℝ) : ℝ := L₁ / 2 * J.gradQ + (fB J.Q - feq)
def secondary (J : CoreJet) (L₂ L₃ : ℝ) : ℝ := L₂ / 2 * J.divSq + L₃ / 2 * J.mixed
def density (J : CoreJet) (L₁ L₂ L₃ : ℝ) (fB : Mat → ℝ) (feq : ℝ) : ℝ :=
  J.primary L₁ fB feq + J.secondary L₂ L₃
end CoreJet
namespace Core
variable {X : Type*} [MeasurableSpace X]
def exterior (J : X → CoreJet) (η S : ℝ) : Set X := {x | η * S ≤ (J x).gap}
def region (J : X → CoreJet) (η S : ℝ) : Set X := (exterior J η S)ᶜ
end Core
namespace Core
abbrev Tensor := Fin 5 → ℝ
def matrix (z : Tensor) : Mat := !![z 0,z 2,z 3; z 2,z 1,z 4; z 3,z 4,-z 0-z 1]
def bulkFloor (fB : Mat → ℝ) (feq : ℝ) (G : Tensor → ℝ) (η S : ℝ) :=
  sInf ((fun z => fB (matrix z) - feq) '' {z | G z ≤ η*S})
end Core
def Scalar.sine (f : Scalar) (a : ℝ) : Scalar := ⟨fun x => Real.sin (a*f.val x),
    fun x i => Real.cos (a*f.val x) * (a*f.g x i), fun x => Real.sin (a*f.tr x)⟩
def Scalar.cosine (f : Scalar) (a : ℝ) : Scalar := ⟨fun x => Real.cos (a*f.val x),
    fun x i => -Real.sin (a*f.val x) * (a*f.g x i), fun x => Real.cos (a*f.tr x)⟩
def Published.Chain (D : Body) : Prop := ∀ f : Scalar, f.H1 D → ∀ a : ℝ, (f.sine a).H1 D ∧ (f.cosine a).H1 D
def strongClass (D : Body) := {d : Director | d.H1 D ∧ FiniteJet D.μ d.jet ∧ d.strong D}
def weakClass (D : Body) := {d : Director | d.H1 D ∧ FiniteJet D.μ d.jet}
def fieldValues (D : Body) (A : Set Director) (s t k q W H : ℝ) :=
  (fun d : Director => d.total D s t k q W H) '' A
namespace Box
def ball : Set Space := Metric.ball 0 1
def Dirichlet (Ω : Set Space) (f : Space → ℝ) (g : Space → Coord) (c : ℝ) : Prop :=
  MemLp f 2 (volume.restrict Ω) ∧ (∀ i, MemLp (fun x => g x i) 2 (volume.restrict Ω)) ∧
  ∀ (φ : Space → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i,
    (∫ x in Ω, (f x - c) * fderiv ℝ φ x (EuclideanSpace.single i 1) + g x i * φ x) = 0
def Anchored (Ω : Set Space) (d : Director) : Prop :=
  ∀ i, Dirichlet Ω (fun x => d.n x i) (fun x => d.G x i) (axial 1 i)
def mass (Ω : Set Space) (d : Director) := ∫ x in Ω, d.n x 0 ^ 2
def elastic (Ω : Set Space) (d : Director) (M : ℝ) := ∫ x in Ω, (d.jet x).energy M 1 M 1
def energy (Ω : Set Space) (M h : ℝ) (d : Director) := elastic Ω d M - h / 2 * mass Ω d
def Stable (Ω : Set Space) (M h : ℝ) : Prop := ∀ d, Anchored Ω d → energy Ω M h vertical ≤ energy Ω M h d
def threshold (Ω : Set Space) (M : ℝ) : ℝ≥0∞ := ⨆ h : ℝ, ⨆ (_ : 0 ≤ h), ⨆ (_ : Stable Ω M h), ENNReal.ofReal h
variable {d : Director} {Ω : Set Space}
def chart : Space ≃L[ℝ] Coord := PiLp.continuousLinearEquiv 2 ℝ _
def region (L : Coord) : Set Space := chart ⁻¹' (univ.pi (fun i => Ioo 0 (L i)))
def wave (a t : ℝ) := Real.sin (π / a * t)
def waveD (a t : ℝ) := π / a * Real.cos (π / a * t)
def mode (L : Coord) (x : Space) := wave (L 0) (x 0) * wave (L 1) (x 1) * wave (L 2) (x 2)
def modeGrad (L : Coord) (x : Space) : Coord := ![waveD (L 0) (x 0) * wave (L 1) (x 1) * wave (L 2) (x 2),
    wave (L 0) (x 0) * waveD (L 1) (x 1) * wave (L 2) (x 2),
    wave (L 0) (x 0) * wave (L 1) (x 1) * waveD (L 2) (x 2)]
def quotient (L : Coord) (M : ℝ) := π ^ 2 * (M / L 0 ^ 2 + 1 / L 1 ^ 2 + M / L 2 ^ 2)
def rotation (a : ℝ) : Frame where
  O := !![Real.cos a, 0, Real.sin a; 0, 1, 0; -Real.sin a, 0, Real.cos a]
  ortho := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ] <;>
      linarith only [Real.sin_sq_add_cos_sq a]
  orient := by
    simp [Matrix.det_fin_three]
    linarith only [Real.sin_sq_add_cos_sq a]
def tiltJet (a t : ℝ) (g : Coord) : Jet := ⟨t * (Real.cos a * g 0 - Real.sin a * g 2), t * g 1, 0, 0,
    -(t * (Real.sin a * g 0 + Real.cos a * g 2)), 0⟩
def trial (L : Coord) (t : ℝ) : Director where
  frame x := rotation (t * mode L x)
  jet x := tiltJet (t * mode L x) t (modeGrad L x)
  tr _ := axial 1
def path (L : Coord) (M h t : ℝ) := energy (region L) M h (trial L t)
def ballScale := (volume.real ball)^(1/3 : ℝ)
def lengths (M : ℝ) : Coord := ![M^(1/6 : ℝ) * ballScale, M^(-1/3 : ℝ) * ballScale, M^(1/6 : ℝ) * ballScale]
def level (M : ℝ) := 3 * π^2 * (volume.real ball)^(-2/3 : ℝ) * M^(2/3 : ℝ)
/-- **Remark 1, anisotropic counterexample.** Set splay and bend to M and twist and saddle-splay to 1. For
all sufficiently large M the stretched box has the volume of the unit ball. Its strong anchoring
threshold is at most the trial quotient, strictly below the ball’s lower bound M/10. Above the quotient,
the trial has negative second variation and the uniform state loses global minimality. -/
theorem remark_one_M :
    ∀ᶠ M : ℝ in atTop, let L := lengths M
      1 < M ∧ volume (region L) = volume ball ∧
      quotient L M = level M ∧
      (threshold (region L) M).toReal ≤ level M ∧ level M < M/10 ∧
      M/10 ≤ (threshold ball M).toReal ∧
      (∀ h, level M < h → deriv (deriv (path L M h)) 0 < 0 ∧ ¬ Stable (region L) M h) := by sorry
end Box
namespace Stationary
structure Leslie where (α₁ α₂ α₃ α₄ α₅ α₆ : ℝ)
namespace Leslie
variable (c : Leslie)
def γ₁ := c.α₃ - c.α₂
def γ₂ := c.α₂ + c.α₃
def M₁ := (c.α₃ + c.α₄ + c.α₆) / 2
def M₂ := (-c.α₂ + c.α₄ + c.α₅) / 2
def M₃ := c.α₄ / 2
def ext := (c.α₁ + (3 / 2) * c.α₄ + c.α₅ + c.α₆) / 3
def bf := (2 * c.α₄ + c.α₅ + c.α₆ - c.γ₂ ^ 2 / c.γ₁) / 4
def perp := min c.M₃ c.bf
def least := min c.perp c.ext
structure Admissible : Prop where
  (parodi : c.α₆ - c.α₅ = c.γ₂) (gamma_pos : 0 < c.γ₁) (plane_pos : 0 < c.M₃) (ext_pos : 0 < c.ext)
  (bf_pos : 0 < c.bf)
end Leslie
structure Strain where (D11 D22 D33 D12 d1 d2 N1 N2 : ℝ) (incompressible : D11 + D22 + D33 = 0)
namespace Strain
variable (s : Strain)
def matrix : Mat := !![s.D11, s.D12, s.d1; s.D12, s.D22, s.d2; s.d1, s.d2, s.D33]
def Dsq := s.D11 ^ 2 + s.D22 ^ 2 + s.D33 ^ 2 + 2 * s.D12 ^ 2 + 2 * s.d1 ^ 2 + 2 * s.d2 ^ 2
def plane := (s.D11 - s.D22) ^ 2 / 2 + 2 * s.D12 ^ 2
def shear := s.d1 ^ 2 + s.d2 ^ 2
variable (c : Leslie)
def h₁ := c.γ₁ * s.N1 + c.γ₂ * s.d1
def h₂ := c.γ₁ * s.N2 + c.γ₂ * s.d2
def hsq := s.h₁ c ^ 2 + s.h₂ c ^ 2
def phi := c.α₁ * s.D33 ^ 2 + c.α₄ * s.Dsq + (c.α₅ + c.α₆) * (s.shear + s.D33 ^ 2) +
  2 * c.γ₂ * (s.N1 * s.d1 + s.N2 * s.d2) + c.γ₁ * (s.N1 ^ 2 + s.N2 ^ 2)
end Strain
variable {c : Leslie}
/-- **Theorem 4(a), viscous modes.** Assume the six Leslie viscosities satisfy Parodi’s relation and
γ₁, η_M3, η_ext, η_bf > 0. For symmetric trace-free strain, the molecular term and five strain
modes give the exact dissipation. Both backflow identities and the lower bound using the smallest
mode viscosity follow. -/
theorem dissipation_modes (hc : c.Admissible) (s : Strain) :
    s.phi c = (1 / c.γ₁) * s.hsq c + 2 * c.M₃ * s.plane +
      3 * c.ext * s.D33 ^ 2 + 4 * c.bf * s.shear ∧ c.bf = c.M₁ - c.α₃ ^ 2 / c.γ₁ ∧
    c.bf = c.M₂ - c.α₂ ^ 2 / c.γ₁ ∧ (1 / c.γ₁) * s.hsq c + 2 * c.least * s.Dsq ≤ s.phi c := by sorry
def dissipationBound (c : Leslie) (ζ : ℝ) := ζ ^ 2 / (3 * c.ext)
def enstrophyBound (c : Leslie) (ζ : ℝ) :=
  if 2 * c.perp ≤ c.ext then ζ ^ 2 / (12 * c.perp * (c.ext - c.perp))
  else ζ ^ 2 / (3 * c.ext ^ 2)
variable {X : Type*} [MeasurableSpace X] {s : X → Strain}
def symPart (G : Mat) : Mat := fun i j => (G i j + G j i) / 2
def curlSq (G : Mat) := (G 2 1 - G 1 2) ^ 2 + (G 0 2 - G 2 0) ^ 2 + (G 1 0 - G 0 1) ^ 2
structure Balanced (c : Leslie) (ζ : ℝ) (t : Strain) : Prop where
  (symmetric : t.matrix.IsSymm) (trace_zero : t.matrix.trace = 0) (h₁ : t.h₁ c = 0) (h₂ : t.h₂ c = 0)
  (balance : t.phi c = ζ * t.D33)
/-- **Theorem 4(b), separate matrix optima.** Assume Parodi’s relation and γ₁, η_M3, η_ext, η_bf > 0.
For any activity ζ, one can choose a constant symmetric trace-free strain with zero tangential
molecular field and Φ = ζD₃₃ to attain either bound separately, for dissipation Φ or twice the
squared strain norm. -/
theorem sharpness (hc : c.Admissible) (ζ : ℝ) :
    (∃ t : Strain, Balanced c ζ t ∧ t.phi c = dissipationBound c ζ) ∧
    (∃ t : Strain, Balanced c ζ t ∧ 2 * frob t.matrix = enstrophyBound c ζ) := by sorry
end Stationary
namespace Decay
structure Parameters where (K ρ c lam ζ α₁ α₂ α₃ α₄ α₅ α₆ : ℝ)
namespace Parameters
variable (p : Parameters)
def γ := p.α₃ - p.α₂
def γ₂ := p.α₂ + p.α₃
def shear := p.α₄ / 2
def extensional := (p.α₁ + 3/2*p.α₄ + p.α₅ + p.α₆) / 3
def backflow := (2*p.α₄ + p.α₅ + p.α₆ - p.γ₂^2/p.γ) / 4
def η := min (min p.shear p.backflow) p.extensional
def critical := 2 * p.K * p.c * p.lam * √(p.η / p.γ)
def rate (ε : ℝ) := ε * min (2*p.η*p.lam / p.ρ) (2*p.K*p.c^2*p.lam / p.γ)
structure Positive : Prop where
  (elastic : 0 < p.K) (mass : 0 < p.ρ) (cone : 0 < p.c) (dirichlet : 0 < p.lam) (rotational : 0 < p.γ)
  (parodi : p.α₆ - p.α₅ = p.γ₂) (shear : 0 < p.shear) (backflow : 0 < p.backflow)
  (extensional : 0 < p.extensional)
end Parameters
structure Rate where (a b d s x y N₁ N₂ : ℝ)
def lengthSq (v : Coord) := ∑ i, (v i)^2
namespace Rate
variable (r : Rate) (e : Frame) (p : Parameters)
def matrix : Mat := !![r.a, r.s, r.x; r.s, r.b, r.y; r.x, r.y, r.d]
def lab := e.O * r.matrix * e.O.transpose
def sq := r.a^2 + r.b^2 + r.d^2 + 2*r.s^2 + 2*r.x^2 + 2*r.y^2
def phi := p.α₁*r.d^2 + p.α₄*r.sq + (p.α₅+p.α₆)*(r.x^2+r.y^2+r.d^2) +
  2*p.γ₂*(r.N₁*r.x+r.N₂*r.y) + p.γ*(r.N₁^2+r.N₂^2)
end Rate
def basis (j : Fin 3) : Space := EuclideanSpace.single j 1
def gradient (v : Space → Coord) (x : Space) : Mat :=
  Matrix.of fun i j => fderiv ℝ (fun y => v y i) x (basis j)
def symmPart (A : Mat) : Mat := Matrix.of fun i j => (A i j + A j i)/2
structure Slice where (d : Director) (u : Space → Coord) (r : Space → Rate)
namespace Slice
variable (s : Slice) (B : Body) (p : Parameters)
def dissipation := ∫ x, (s.r x).phi p ∂B.μ
def kinetic := p.ρ/2 * ∫ x, lengthSq (s.u x) ∂B.μ
def energy := s.kinetic B p + s.d.elastic B p.K p.K p.K p.K
end Slice
namespace Slice
variable (s : Slice)
def strain (x : Space) := symmPart (gradient s.u x)
end Slice
def C1 (B : Body) (f : Space → ℝ) : Prop := ∀ x ∈ closure B.region, ContDiffAt ℝ 1 f x
def C2 (B : Body) (v : Space → Coord) : Prop := ∀ x ∈ closure B.region, ∀ i, ContDiffAt ℝ 2 (fun y => v y i) x
def diff (f : Space → ℝ) (j : Fin 3) (x : Space) := fderiv ℝ f x (basis j)
def Green (B : Body) : Prop := ∀ f g : Space → ℝ, C1 B f → C1 B g → ∀ j : Fin 3,
    (∫ x, diff f j x * g x ∂B.μ) + (∫ x, f x * diff g j x ∂B.μ) = ∫ x, f x * g x * B.ν x j ∂B.σ
def DirichletPoincare (B : Body) (lam : ℝ) : Prop := ∀ f : Space → ℝ, C1 B f → (∀ᵐ x ∂B.σ, f x = 0) →
    lam * (∫ x, (f x)^2 ∂B.μ) ≤ ∫ x, ∑ j, (diff f j x)^2 ∂B.μ
abbrev Flow := ℝ → Slice
def energy (F : Flow) (B : Body) (p : Parameters) (t : ℝ) := (F t).energy B p
def Corotation (F : Flow) (B : Body) (t : ℝ) : Prop :=
  ∀ᵐ x ∂B.μ, ∀ i : Fin 3,
    let s := F t
    let A := gradient s.u x
    let N := (s.r x).N₁ * (s.d.frame x).O i 0 + (s.r x).N₂ * (s.d.frame x).O i 1
    HasDerivAt (fun τ => (F τ).d.n x i)
      (N - (∑ j, s.u x j * s.d.G x i j) + ∑ j, (A i j - A j i)/2 * s.d.n x j) t
end Decay
namespace RelativeDegree
open Cylinder Flux
abbrev Circle := Metric.sphere (0 : Plane) 1
abbrev arc : Measure Circle := (volume : Measure Plane).toSphere
def rim (R : ℝ) (p : Circle) : Plane := R • p.val
def wallPoint (R z : ℝ) (p : Circle) := embed (z, rim R p)
def body (R L : ℝ) : Body where
  region := {x | x 2 ∈ Ioo 0 L ∧ (!₂[x 0, x 1] : Plane) ∈ disk R}
  σ := (ENNReal.ofReal R) • ((dz L).prod arc).map (fun q => wallPoint R q.1 q.2) +
    (area R).map (fun y => embed (0,y)) + (area R).map (fun y => embed (L,y))
  ν := fun x => if x 2 = 0 then axial (-1) else if x 2 = L then axial 1
    else ![x 0 / R, x 1 / R, 0]
def line (p v : Plane) (t : ℝ) : Plane := !₂[p 0 + t * v 0, p 1 + t * v 1]
def Regular (R : ℝ) (u x y : Plane → ℝ) : Prop := ContinuousOn u (Metric.closedBall 0 R) ∧
  ContinuousOn x (Metric.closedBall 0 R) ∧ ContinuousOn y (Metric.closedBall 0 R) ∧
  ∀ p ∈ disk R, ∀ v, HasDerivAt (fun t => u (line p v t)) (v 0 * x p + v 1 * y p) 0
def L2Limit {X : Type} [MeasurableSpace X] (μ : Measure X) (u : ℕ → X → ℝ) (f : X → ℝ) : Prop :=
  MemLp f 2 μ ∧ Tendsto (fun n => eLpNorm (fun p => u n p - f p) 2 μ) atTop (𝓝 0)
def H1 (R : ℝ) (u x y : Plane → ℝ) (tr : Circle → ℝ) : Prop :=
  ∃ a b c : ℕ → Plane → ℝ, (∀ n, Regular R (a n) (b n) (c n)) ∧
    L2Limit (area R) a u ∧ L2Limit (area R) b x ∧ L2Limit (area R) c y ∧ L2Limit arc (fun n => a n ∘ rim R) tr
structure DiskMap where (n : Plane → Coord) (dx : Plane → Coord) (dy : Plane → Coord) (tr : Circle → Coord)
def DiskMap.Sobolev (u : DiskMap) (R : ℝ) : Prop :=
  (∀ i, H1 R (fun p => u.n p i) (fun p => u.dx p i) (fun p => u.dy p i)
    (fun q => u.tr q i)) ∧ ∀ᵐ p ∂area R, u.n p 0 ^ 2 + u.n p 1 ^ 2 + u.n p 2 ^ 2 = 1
def DiskMap.jac (u : DiskMap) (p : Plane) := u.n p ⬝ᵥ (u.dx p ⨯₃ u.dy p)
def DiskMap.pull (u : DiskMap) (R : ℝ) (F : Coord → ℝ) := ∫ p, F (u.n p) * u.jac p ∂area R
def latitude (w c s : ℝ) (p : Circle) : Coord := ![√(1-w^2) * (c * p.val 0 - s * p.val 1),
    √(1-w^2) * (s * p.val 0 + c * p.val 1), w]
def WallTrace (R L w c s : ℝ) (d : Director) : Prop :=
  ∀ᵐ z ∂dz L, ∀ᵐ p ∂arc, d.tr (wallPoint R z p) = latitude w c s p
end RelativeDegree
namespace Cylinder
open RelativeDegree
def Periodic (R L : ℝ) (d : Director) : Prop := ∀ᵐ y ∂area R, d.tr (embed (0,y)) = d.tr (embed (L,y))
variable {R L w s t k q c b W : ℝ} {d : Director}
def surface (R L W : ℝ) (d : Director) :=
  W/2*∫ z, ∫ p : RelativeDegree.Circle, R*(1-((d.tr (wallPoint R z p) 0)*p.val 0 +
    (d.tr (wallPoint R z p) 1)*p.val 1)^2) ∂arc ∂dz L
def perLength (R L s t k q W : ℝ) (d : Director) := (d.elastic (body R L) s t k q + surface R L W d)/L
end Cylinder
namespace Global
open Flux
def axisVector (i : Fin 3) : Space := EuclideanSpace.single i 1
def WeakPartial (f g : Space → ℝ) (j : Fin 3) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, f x * fderiv ℝ φ x (axisVector j) + g x * φ x) = 0
structure Sobolev (d : Director) (v : Coord) : Prop where
  (value : ∀ i, MemLp (fun x => d.n x i - v i) 2) (grad : ∀ i j, MemLp (fun x => d.G x i j) 2)
  weak : ∀ i j, WeakPartial (fun x => d.n x i - v i) (fun x => d.G x i j) j
variable {d : Director} {v : Coord} {K : Set Space}
structure LocalSobolev (d : Director) : Prop where
  value : ∀ K : Set Space, IsCompact K → ∀ i, MemLp (fun x => d.n x i) 2 (volume.restrict K)
  grad : ∀ K : Set Space, IsCompact K → ∀ i j, MemLp (fun x => d.G x i j) 2 (volume.restrict K)
  weak : ∀ i j, WeakPartial (fun x => d.n x i) (fun x => d.G x i j) j
end Global
namespace Global
open Flux
def energy (d : Director) (s t k q : ℝ) := ∫ x, (d.jet x).energy s t k q
def Distributional (d : Director) (c : Charges) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∫ x, fderiv ℝ φ x (current d x)) = -(4*π)*c.eval φ
variable {d : Director}
def Genuine (d : Director) : Prop :=
  ∀ᵐ x, ∀ i j : Fin 3, d.G x i j = fderiv ℝ (fun y => d.n y i) x (EuclideanSpace.single j 1)
end Global
namespace Global
open Flux
variable {d : Director} {v : Coord} {p n : Space} {K : Set Space}
variable {c : Charges}
/-- **Theorem 1(c), optimal calibration.** Let s, t, k > 0 and m = min(s, t). At each shift in [0, 2m], the
ratio of energy density to current magnitude attains the stated minimum over six-component jets with
nonzero current. Take a director n with prescribed distributional charges, n − v in H¹ and n = v almost
everywhere outside a compact set. The largest minimum, min(m, √(mk)), gives the dual length bound for
any saddle-splay, even at zero moment. -/
theorem finite_system (hd : Sobolev d v) (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hc : Distributional d c) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    let m := min s t
    (∀ a ∈ Icc 0 (2*m), IsLeast
      {r : ℝ | ∃ j : Jet, 0 < j.mass ∧ r = j.energy s t k a / j.mass} (ratio m k a)) ∧
    IsGreatest (ratio m k '' Icc 0 (2*m)) (min m (√(m*k))) ∧
    4*π*min m (√(m*k))*c.length ≤ energy d s t k q := by sorry
/-- **Theorem 1(a).** Assume positive bulk moduli. Let a locally H¹ unit director carry prescribed
distributional point charges and be constant almost everywhere outside a compact set. Its energy is
independent of saddle-splay and satisfies the moment and dual connection length lower bounds. -/
theorem point_defects_local (hd : LocalSobolev d) (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v)
    (hc : Distributional d c) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, energy d s t k q = energy d s t k r) ∧ 4*π*keff (min s t) k*‖c.moment‖ ≤ energy d s t k q ∧
    4*π*min (min s t) (√(min s t*k))*c.length ≤ energy d s t k q := by sorry
end Global
namespace Tubes
def UnitVec (v : Coord) := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1
def tip (L : ℝ) : Space := EuclideanSpace.single 2 L
def facePoint (z r φ : ℝ) : Space := WithLp.toLp 2 ![r*Real.cos φ,r*Real.sin φ,z]
def area (m : ℝ → ℝ → Coord) (r φ : ℝ) :=
  let dr := fun i => deriv (fun u => m u φ i) r
  let dp := fun i => deriv (fun v => m r v i) φ
  (!![m r φ 0, m r φ 1, m r φ 2; dr 0, dr 1, dr 2; dp 0, dp 1, dp 2] : Mat).det
def faceFlux (n : Space → Coord) (z a : ℝ) := (∫ r in (0:ℝ)..a, ∫ φ in (0:ℝ)..2*π,
    area (fun u v => n (facePoint z u v)) r φ) / (4*π)
def closedFlux (n : Space → Coord) (z a : ℝ) := faceFlux n (z+a) a - faceFlux n (z-a) a -
    (∫ h in (z-a)..(z+a), ∫ φ in (0:ℝ)..2*π, area (fun u v => n (facePoint u a v)) h φ) / (4*π)
end Tubes
namespace Pair
def chart (Q : Frame) (o y : Space) : Space := (WithLp.toLp 2 (Q.O *ᵥ WithLp.ofLp y) : Space) + o
def inChart (Q : Frame) (o : Space) (n : Space → Coord) (y : Space) := Q.Oᵀ *ᵥ n (chart Q o y)
def Index (n : Space → Coord) (p : Space) (j : ℤ) :=
  ∃ (Q : Frame) (o : Space) (z : ℝ), chart Q o (Tubes.tip z) = p ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, Tubes.closedFlux (inChart Q o n) z a = (j:ℝ)
structure Competitor (p n : Space) (v : Coord) (d : Director) : Prop where
  (smooth : ContDiffOn ℝ ∞ d.n ({p,n} : Set Space)ᶜ) (gradient : Global.Genuine d)
  (finite : Integrable (fun x => (d.jet x).grad)) (far : HasCompactSupport (fun x => d.n x - v))
  (pos : Index d.n p 1) (neg : Index d.n n (-1))
def spectrum (p n : Space) (v : Coord) (s t k q : ℝ) :=
  {r : ℝ | ∃ d, Competitor p n v d ∧ r = Global.energy d s t k q}
def infimum (p n : Space) (v : Coord) (s t k q : ℝ) := sInf (spectrum p n v s t k q)
def Approximation (p n : Space) (v : Coord) (s t k q : ℝ) : Prop := ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ d : Director,
    Competitor p n v d ∧ (¬ ContinuousAt d.n n ∧ ¬ ContinuousAt d.n p) ∧
    (∀ x, R ≤ Metric.infDist x (segment ℝ n p) → d.n x = v) ∧ Integrable (fun x => (d.jet x).energy s t k q) ∧
    |Global.energy d s t k q - 4*π*keff (min s t) k*‖p-n‖| < ε
end Pair
namespace Escape
structure Half (m b : ℝ) (twist : Bool) (u : ℝ → ℝ) : Prop where
  (wall : u 0 = 0) (mem : ∀ s < 0, u s ∈ Ioo (0 : ℝ) 1)
  ode : ∀ s ≤ 0, HasDerivAt u (-speed m b twist (u s)) s
  (axis : Tendsto u atBot (𝓝 1)) (continuous : Continuous u)
def rotation (twist : Bool) (v x : ℝ) : Mat :=
  if twist then !![1, 0, 0; 0, x, v; 0, -v, x]
  else !![x, 0, v; 0, 1, 0; -v, 0, x]
def frame (twist : Bool) (v x : ℝ) (h : v^2 + x^2 = 1) : Frame where
  O := rotation twist v x
  ortho := by
    ext i j
    cases twist <;> fin_cases i <;> fin_cases j <;>
      simp [rotation, Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith
  orient := by
    cases twist <;> simp [rotation, Matrix.det_fin_three] <;> nlinarith
def axisJet (twist : Bool) (r v x d : ℝ) : Jet :=
  if twist then ⟨0, -v*x/r, d/r, 0, v^2/r, 0⟩
  else ⟨x*d/r, 0, 0, v/r, -v*d/r, 0⟩
def jet (twist : Bool) (r x dx : ℝ) : Jet := axisJet twist r (Real.sqrt (1-x^2)) x (-dx / Real.sqrt (1-x^2))
variable {m b R r : ℝ} {u : ℝ → ℝ}
def logRadius (R r : ℝ) := Real.log (r/R)
def angle (u : ℝ → ℝ) (s : ℝ) := Real.arccos (u s)
end Escape
namespace Escape
variable {R m b : ℝ} {twist : Bool} {u : ℝ → ℝ}
def radialJet (twist : Bool) (u : ℝ → ℝ) (R r : ℝ) : Jet :=
  jet twist r (u (logRadius R r)) (deriv u (logRadius R r))
abbrev Plane := EuclideanSpace ℝ (Fin 2)
end Escape
namespace Escape
variable {m b R L : ℝ} {twist : Bool} {u : ℝ → ℝ}
def splitAt (i : Fin 3) : Space ≃ᵐ ℝ × Plane := ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
def xy (x : Space) : Plane := (splitAt 2 x).2
def rho (x : Space) := ‖xy x‖
def cx (x : Space) : ℝ := x 0 / rho x
def cy (x : Space) : ℝ := x 1 / rho x
def turn (x : Space) : Mat := !![cx x, -cy x, 0; cy x, cx x, 0; 0, 0, 1]
def liftFrame (x : Space) (e : Frame) : Frame :=
  if hr : 0 < rho x then
    { O := turn x * e.O
      ortho := by
        have xy_zero (x : Space) : xy x 0 = x 0 := rfl
        have xy_one (x : Space) : xy x 1 = x 1 := rfl
        have rho_sq (x : Space) : rho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
          rw [rho, PiLp.norm_sq_eq_of_L2]
          simp [Fin.sum_univ_succ, xy_zero, xy_one, Real.norm_eq_abs]
        have direction_sq {x : Space} (hr : 0 < rho x) : cx x ^ 2 + cy x ^ 2 = 1 := by
          rw [cx, cy, div_pow, div_pow, ← add_div, ← rho_sq, div_self (by positivity)]
        have ht : (turn x).transpose * turn x = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [turn, Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith [direction_sq hr]
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (turn x),
          ht, one_mul, e.ortho]
      orient := by
        have xy_zero (x : Space) : xy x 0 = x 0 := rfl
        have xy_one (x : Space) : xy x 1 = x 1 := rfl
        have rho_sq (x : Space) : rho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
          rw [rho, PiLp.norm_sq_eq_of_L2]
          simp [Fin.sum_univ_succ, xy_zero, xy_one, Real.norm_eq_abs]
        have direction_sq {x : Space} (hr : 0 < rho x) : cx x ^ 2 + cy x ^ 2 = 1 := by
          rw [cx, cy, div_pow, div_pow, ← add_div, ← rho_sq, div_self (by positivity)]
        rw [Matrix.det_mul, e.orient, mul_one]
        simp [turn, Matrix.det_fin_three]
        nlinarith [direction_sq hr] }
  else ⟨1, by simp, by simp⟩
def tilt (u : ℝ → ℝ) (R : ℝ) (x : Space) := angle u (logRadius R (rho x))
def cylFrame (twist : Bool) (u : ℝ → ℝ) (R : ℝ) (x : Space) :=
  liftFrame x (frame twist (Real.sin (tilt u R x)) (Real.cos (tilt u R x))
    (Real.sin_sq_add_cos_sq _))
def field (twist : Bool) (u : ℝ → ℝ) (R : ℝ) : Director :=
  ⟨cylFrame twist u R, fun x => radialJet twist u R (rho x), fun x => (cylFrame twist u R x).axis⟩
end Escape
namespace Spectral
def projector (e : Coord) : Mat := Matrix.of fun a b => e a * e b
abbrev Entries := Fin 3 → Fin 3 → ℝ
def entries (A : Mat) : Entries := fun i j => A i j
def diff (f : Space → ℝ) (i : Fin 3) (x : Space) := fderiv ℝ f x (EuclideanSpace.single i 1)
structure W12 (D : Body) (f : Space → ℝ) (g : Space → Coord) : Prop where
  (value : MemLp f 2 D.μ) (gradient : ∀ i, MemLp (fun x => g x i) 2 D.μ)
  test : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ D.region → ∀ i,
    (∫ x, g x i * φ x ∂D.μ) = -(∫ x, f x * diff φ i x ∂D.μ)
structure Field (D : Body) (J : Space → CoreJet) : Prop where
  (measurable : Measurable (fun x => entries (J x).Q))
  weak : ∀ i j, W12 D (fun x => (J x).Q i j) (fun x k => (J x).dQ k i j)
variable {D : Body} {φ f : Space → ℝ} {g : Space → Coord}
def Approx (D : Body) (test : (Space → ℝ) → Prop) (g : Space → Coord) : Prop :=
  ∃ u : ℕ → Space → ℝ, (∀ n, ContDiff ℝ ∞ (u n) ∧ test (u n)) ∧ ∀ (w : Space → ℝ), MemLp w 2 D.μ → ∀ i,
      Tendsto (fun n => ∫ x, w x * diff (u n) i x ∂D.μ) atTop
        (𝓝 (∫ x, w x * g x i ∂D.μ))
def interiorTest (D : Body) (u : Space → ℝ) : Prop := HasCompactSupport u ∧ tsupport u ⊆ D.region
def DirichletDensity (D : Body) : Prop :=
  ∀ a : Scalar, a.H1 D → (∃ c, ∀ᵐ x ∂D.σ, a.tr x = c) → Approx D (interiorTest D) a.g
abbrev LatticeBasis := Module.Basis (Fin 3) ℝ Space
def periodicTest (B : LatticeBasis) (u : Space → ℝ) : Prop := ∀ a, Function.Periodic u (B a)
def Periodic (D : Body) (B : LatticeBasis) (f : Space → ℝ) (g : Space → Coord) : Prop :=
  ∀ u, ContDiff ℝ ∞ u → periodicTest B u → ∀ i, (∫ x, g x i * u x ∂D.μ) = -(∫ x, f x * diff u i x ∂D.μ)
def PeriodicDensity (D : Body) (B : LatticeBasis) : Prop :=
  ∀ f g, W12 D f g → Periodic D B f g → Approx D (periodicTest B) g
def Green (D : Body) : Prop := ∀ a b : Scalar, a.H1 D → b.H1 D → ∀ i,
    Integrable (fun x => a.tr x * b.tr x * D.ν x i) D.σ ∧
    (∫ x, a.g x i * b.val x ∂D.μ) + (∫ x, a.val x * b.g x i ∂D.μ) = ∫ x, a.tr x * b.tr x * D.ν x i ∂D.σ
end Spectral
namespace Spectral
def component (J : Space → CoreJet) (T : Space → Mat) (j k : Fin 3) : Scalar :=
  ⟨fun x => (J x).Q j k, fun x i => (J x).dQ i j k, fun x => T x j k⟩
def Dirichlet (D : Body) (J : Space → CoreJet) : Prop :=
  ∃ (T : Space → Mat) (A : Mat), (∀ j k, (component J T j k).H1 D) ∧ ∀ᵐ x ∂D.σ, T x = A
def Cell (D : Body) (J : Space → CoreJet) (B : LatticeBasis) : Prop :=
  ∀ j k, Periodic D B (fun x => (J x).Q j k) (fun x i => (J x).dQ i j k)
def Second (D : Body) (J : Space → CoreJet) (T : Space → Mat) (R : Space → Fin 3 → Mat) : Prop :=
  ∀ j k, (component J T j k).H1 D ∧ ∃ H : Fin 3 → Space → Coord, ∀ i, W12 D (fun x => (J x).dQ i j k) (H i) ∧
    (Scalar.mk (fun x => (J x).dQ i j k) (H i) (fun x => R x i j k)).H1 D
def flux (D : Body) (T : Space → Mat) (R : Space → Fin 3 → Mat) (x : Space) : ℝ :=
  ∑ i, ∑ j, ∑ k, D.ν x i * (T x j k * R x j i k - T x i k * R x j j k)
variable {D : Body} {J : Space → CoreJet} {feq L₂ L₃ : ℝ} {B : LatticeBasis} {T : Space → Mat} {R : Space → Fin 3 → Mat}
def WeakIdentity (D : Body) (J : Space → CoreJet) : Prop := (∫ x, (J x).mixed ∂D.μ) = ∫ x, (J x).divSq ∂D.μ
variable [IsFiniteMeasure D.μ]
inductive Boundary (D : Body) (J : Space → CoreJet) : Prop
  | constant (density : DirichletDensity D) (trace : Dirichlet D J)
  | periodic (B : LatticeBasis) (density : PeriodicDensity D B) (cell : Cell D J B)
  | vanishing (T : Space → Mat) (R : Space → Fin 3 → Mat) (open_region : IsOpen D.region)
      (green : Green D) (second : Second D J T R) (zero : (∫ x, flux D T R x ∂D.σ) = 0)
  | weak (identity : WeakIdentity D J)
def Conditions (D : Body) (J : Space → CoreJet) (L₂ L₃ : ℝ) : Prop :=
  (0 ≤ L₂ ∧ L₃ = 0) ∨ (0 ≤ L₂ + L₃ ∧ Boundary D J)
end Spectral
namespace Spectral
def chart (z : Core.Tensor) : CoreJet :=
  let : Nonempty CoreJet := ⟨⟨1, by simp, 0, le_rfl, le_rfl, by simp, 0, by intros; rfl, 0, 0⟩⟩
  Classical.epsilon (fun J : CoreJet => J.Q = Core.matrix z)
def orderedGap (z : Core.Tensor) : ℝ := (chart z).gap
def uniaxial (S : ℝ) (n : Coord) : Mat := S • (projector n - (1 / 3 : ℝ) • (1 : Mat))
structure Potential (fB : Mat → ℝ) (feq S : ℝ) : Prop where
  (positive : 0 < S)
  continuous : Continuous (fun z => fB (Core.matrix z) - feq)
  coercive : Tendsto (fun z => fB (Core.matrix z) - feq) (Bornology.cobounded Core.Tensor) atTop
  (nonnegative : ∀ z, 0 ≤ fB (Core.matrix z) - feq)
  minima : ∀ z, fB (Core.matrix z) = feq →
    ∃ n : Coord, (∑ a, n a * n a = 1) ∧ Core.matrix z = uniaxial S n
end Spectral
open scoped NNReal
namespace Spectral
def LipschitzChain (D : Body) : Prop := ∀ (u : Space → Entries) (du : Space → Fin 3 → Entries),
    (∀ i j, W12 D (fun x => u x i j) (fun x k => du x k i j)) →
    ∀ (f : Entries → ℝ) (C : ℝ≥0), LipschitzWith C f →
      W12 D (fun x => f (u x)) (fun x k => lineDeriv ℝ f (u x) (du x k))
variable {D : Body} {feq S δ : ℝ}
def ThresholdProjection (D : Body) (J : Space → CoreJet) : Prop := ∀ δ : ℝ, 0 < δ → ∀ i j, ∃ f g, W12 D f g ∧
    ∀ᵐ x ∂D.μ, δ ≤ (J x).gap → f x = (J x).P i j ∧ ∀ k, g x k = (J x).dP k i j
end Spectral
end Nematic
namespace Nematic
namespace Spectral
def extendedIntegral (μ : Measure Space) (u : Space → ℝ) : EReal :=
  ((∫⁻ x, ENNReal.ofReal (u x) ∂μ) : EReal) - ((∫⁻ x, ENNReal.ofReal (-u x) ∂μ) : EReal)
variable {D : Body} [IsFiniteMeasure D.μ] {J : Space → CoreJet} {fB : Mat → ℝ} {feq L₁ L₂ L₃ S η β : ℝ}
structure Estimates (D : Body) (J : Space → CoreJet) (fB : Mat → ℝ)
    (feq L₁ L₂ L₃ S η β : ℝ) : Prop where
  positive : 0 < β
  projection : ThresholdProjection D J
  pointwise : ∀ᵐ x ∂D.μ, 0 < (J x).gap →
    (J x).gradP = 2 * (J x).gradE ∧ (J x).gap^2 * (J x).gradP ≤ (J x).gradQ
  integrable_projection : IntegrableOn (fun x => (J x).gradP) (Core.exterior J η S) D.μ
  secondary_nonneg : 0 ≤ ∫ x, (J x).secondary L₂ L₃ ∂D.μ
  measurable : AEStronglyMeasurable (fun x => (J x).density L₁ L₂ L₃ fB feq) D.μ
  negative_finite : (∫⁻ x, ENNReal.ofReal (-(J x).density L₁ L₂ L₃ fB feq) ∂D.μ) < ⊤
  global_bound : ((L₁ / 2 * η^2 * S^2 * (∫ x in Core.exterior J η S, (J x).gradP ∂D.μ) +
    β * D.μ.real (Core.region J η S) : ℝ) : EReal) ≤
      extendedIntegral D.μ (fun x => (J x).density L₁ L₂ L₃ fB feq)
end Spectral
namespace IdealTube
open Tubes
def gradient (n : Space → Coord) (x : Space) : Mat :=
  Matrix.of fun i l => fderiv ℝ (fun y => n y i) x (EuclideanSpace.single l 1)
def splay (n : Space → Coord) (x : Space) : ℝ := (gradient n x).trace
def axialCurl (v : Coord) (G : Mat) := v 0 * (G 2 1 - G 1 2) + v 1 * (G 0 2 - G 2 0) + v 2 * (G 1 0 - G 0 1)
def twist (n : Space → Coord) (x : Space) : ℝ := axialCurl (n x) (gradient n x)
end IdealTube
def PhiMoment (m k u : ℝ) := ∫ s in (0:ℝ)..1, s^2 / weightW m k (u*s)
def PhiH (m k u : ℝ) := m + shift m k u
def PhiStar (m k u : ℝ) := m^2 / weightW m k u - 2*m*(m-k)*PhiMoment m k u
namespace PhysicalScale
open Global
def scaleJet (a : ℝ) (J : Jet) : Jet := ⟨a * J.a, a * J.b, a * J.c, a * J.d, a * J.x, a * J.y⟩
def dilate (d : Director) (a : ℝ) : Director where
  frame x := d.frame (a • x)
  jet x := scaleJet a (d.jet (a • x))
  tr x := d.tr (a • x)
variable {d : Director} {a : ℝ}
structure Homogeneous (d : Director) : Prop where
  value : ∀ i, AEStronglyMeasurable (fun x => d.n x i) volume
  (grad : ∀ i j, MemLp (fun x => d.G x i j) 2)
  weak : ∀ i j, WeakPartial (fun x => d.n x i) (fun x => d.G x i j) j
end PhysicalScale
namespace PhysicalScale
open Global
def curl (M : Mat) : Coord := ![M 2 1 - M 1 2, M 0 2 - M 2 0, M 1 0 - M 0 1]
def twist (d : Director) (x : Space) : ℝ := d.n x ⬝ᵥ curl (d.G x)
variable {d : Director} {a : ℝ}
def chiral (d : Director) (t q₀ : ℝ) (x : Space) := t * q₀ * twist d x
def aligning (d : Director) (χ H : ℝ) (x : Space) := χ * H^2 / 2 * (1 - d.n x 2 ^ 2)
def E₂ (d : Director) (s t k : ℝ) := Global.energy d s t k 0
def E₁ (d : Director) (t q₀ : ℝ) := ∫ x, chiral d t q₀ x
def E₀ (d : Director) (χ H : ℝ) := ∫ x, aligning d χ H x
def delta (d : Director) (s t k q₀ χ H : ℝ) := E₂ d s t k + E₁ d t q₀ + E₀ d χ H
def radial (d : Director) (s t k q₀ χ H a : ℝ) := delta (dilate d a) s t k q₀ χ H
structure Decay (d : Director) (t q₀ χ H : ℝ) : Prop where
  (chiral_int : Integrable (chiral d t q₀)) (aligning_int : Integrable (aligning d χ H))
  (null_zero : (∫ x, nullTerm (d.G x)) = 0)
end PhysicalScale
namespace Divergence
open Colloid
open Global (axisVector)
def divergence (v : Space → Coord) (x : Space) := (derivativeMatrix v x).trace
def V (n : Space → Coord) (x : Space) := saddle (n x) (derivativeMatrix n x)
def u (n : Space → Coord) (e x : Space) := n x ⬝ᵥ e.ofLp
def bulk (n : Space → Coord) (s t k : ℝ) (x : Space) :=
  let G := derivativeMatrix n x
  s / 2 * G.trace ^ 2 + t / 2 * (n x ⬝ᵥ PhysicalScale.curl G) ^ 2 +
    k / 2 * ∑ i, (-((G *ᵥ n x) i)) ^ 2
variable {n : Space → Coord} {x e : Space}
/-- **Theorem 1, calibration.** Fix positive bulk moduli and a unit axis. For a map that is C² at the point
and has unit length nearby, the bulk density plus half the divergence of the weighted saddle-splay
vector is at least the weighted topological flux along that axis. -/
theorem pointwise_calibration (hn : ContDiffAt ℝ 2 n x) (hunit : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1) (he : ‖e‖ = 1)
    {s t k : ℝ} (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    let m := min s t
    PhiStar m k (u n e x) * ⟪e, bcl n x⟫_ℝ ≤
      bulk n s t k x + divergence (fun y => PhiH m k (u n e y) • V n y) x / 2 := by sorry
end Divergence
namespace Pair
/-- **Theorem 1(b).** Fix positive bulk moduli. Consider directors smooth off distinct sites p and n, with
degrees +1 at p and −1 at n, a square-integrable classical gradient and a prescribed unit value outside
a compact set. Energy is independent of saddle-splay. The infimum is 4π times the effective constant
times the separation. Competitors in arbitrarily thin tubes approach it. -/
theorem opposite_charges
    (p n : Space) (v : Coord) (hv : Tubes.UnitVec v) (hL : 0 < ‖p-n‖)
    (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ d, Competitor p n v d → ∀ r, Global.energy d s t k q = Global.energy d s t k r) ∧
    Approximation p n v s t k q ∧ IsGLB (spectrum p n v s t k q) (4*π*keff (min s t) k*‖p-n‖) ∧
    infimum p n v s t k q = 4*π*keff (min s t) k*‖p-n‖ := by sorry
/-- **Theorem 1(b), dependence on moduli.** Fix charges +1 and −1 at distance L > 0 and a constant unit far
field outside a compact set. For positive bulk moduli s, t, k and any saddle-splay, the pair infimum
depends on the moduli only through m = min(s, t) and k. It equals 4πKL for s = t = k = K and tends to
2πmL as k decreases to zero. -/
theorem dependence
    (p n : Space) (v : Coord) (hv : Tubes.UnitVec v) (hL : 0 < ‖p-n‖)
    (s t q : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (∀ s' t' k q' : ℝ, 0 < s' → 0 < t' → 0 < k → min s t = min s' t' →
      infimum p n v s t k q = infimum p n v s' t' k q') ∧
    (∀ K : ℝ, 0 < K → infimum p n v K K K q = 4*π*K*‖p-n‖) ∧ Tendsto (fun k => infimum p n v s t k q) (𝓝[>] 0)
      (𝓝 (2*π*min s t*‖p-n‖)) ∧ 0 < 2*π*min s t*‖p-n‖ := by sorry
end Pair
namespace Escape
variable {m b R L : ℝ} {twist : Bool} {u : ℝ → ℝ}
structure Physical (K₁ K₂ b q R L : ℝ) (twist : Bool) (u : ℝ → ℝ) : Prop where
  (profile : Half (min K₁ K₂) b twist u) (continuous : Continuous (field twist u R).n)
  (h1 : (field twist u R).H1 (RelativeDegree.body R L))
  wall : RelativeDegree.WallTrace R L 0 (if twist then 0 else 1) (if twist then 1 else 0)
    (field twist u R)
  axis : ∀ x, rho x = 0 → (field twist u R).n x = axial 1
  periodic : ∀ᵐ y ∂Cylinder.area R,
    (field twist u R).tr (Cylinder.embed (0,y)) = (field twist u R).tr (Cylinder.embed (L,y))
  grad : Integrable (fun x => ((field twist u R).jet x).grad) (RelativeDegree.body R L).μ
  integrable : Integrable (fun x => ((field twist u R).jet x).energy K₁ K₂ b q)
    (RelativeDegree.body R L).μ
  energy : (field twist u R).elastic (RelativeDegree.body R L) K₁ K₂ b q =
    L * (2 * π * keff (min K₁ K₂) b + π * (min K₁ K₂ - q))
end Escape
namespace Cylinder
open RelativeDegree
def lineEnergy (R L s t k q : ℝ) (d : Director) := d.elastic (body R L) s t k q / L
end Cylinder
namespace Extension
open Cylinder Flux RelativeDegree
def horizontal : Space →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1]
      map_add' := by intro x y; ext i; fin_cases i <;> rfl
      map_smul' := by intro a x; ext i; fin_cases i <;> rfl }
def radius (x : Space) := ‖horizontal x‖
def radial (w c s : ℝ) (x : Space) : Coord := ![√(1-w^2) * ((c * x 0 - s * x 1) * (radius x)⁻¹),
    √(1-w^2) * ((s * x 0 + c * x 1) * (radius x)⁻¹), w]
def slab (L : ℝ) := {x : Space | x 2 ∈ Ioo 0 L}
def top (u : Space → Coord) (G : Space → Mat) (x : Space) : Space :=
  WithLp.toLp 2 (Colloid.topVector (u x) (G x))
def value (R w c s : ℝ) (d : Director) (x : Space) : Coord := if radius x < R then d.n x else radial w c s x
def DivFree (L : ℝ) (u : Space → Coord) (G : Space → Mat) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ slab L →
    (∫ x in slab L, fderiv ℝ φ x (top u G x)) = 0
structure WeakGradient (U : Set Space) (u : Space → Coord) (G : Space → Mat) : Prop where
  val : ∀ i K, K ⊆ U → IsCompact K → MemLp (fun x => u x i) 2 (volume.restrict K)
  grad : ∀ i j K, K ⊆ U → IsCompact K → MemLp (fun x => G x i j) 2 (volume.restrict K)
  ibp : ∀ i j (φ : Space → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ x, u x i * fderiv ℝ φ x (EuclideanSpace.single j 1) + G x i j * φ x) = 0
variable {R L w c s : ℝ}
def withWall (R L : ℝ) : Set Space := {x | x ∈ slab L ∧ radius x ≤ R}
end Extension
namespace Extension
open Cylinder Flux RelativeDegree
def PhysicalA2 (R L w c s : ℝ) (d : Director) : Prop := ∃ u G, WeakGradient (slab L) u G ∧
    u =ᵐ[volume.restrict (slab L)] value R w c s d ∧ DivFree L u G
end Extension
namespace PhysicalScale
open Global
variable {d : Director} {s t k q₀ χ H : ℝ}
structure RadialLaws (A B C : ℝ) (F : ℝ → ℝ) : Prop where
  scaling : ∀ a > 0, F a = A * a⁻¹ + B * (a^2)⁻¹ + C * (a^3)⁻¹
  (stationary : HasDerivAt F 0 1) (virial : A + 3*C = -2*B) (value : F 1 = (A-C)/2) (chiral_neg : B < 0)
  (second : deriv (deriv F) 1 = 3*C - A) (second_nonneg : 0 ≤ deriv (deriv F) 1 ↔ A ≤ 3*C)
  (chiral_criterion : A ≤ 3*C ↔ A ≤ |B|) (energy_criterion : A ≤ 3*C ↔ F 1 ≤ C)
  (minimum : IsLocalMin F 1 ↔ A < 3*C) (strict : (∀ᶠ a in 𝓝[≠] (1 : ℝ), F 1 < F a) ↔ A < 3*C)
  (unstable : 3*C ≤ A → ∀ a > 1, F a < F 1)
  endpoint : A = 3*C → B = -A ∧ deriv F 1 = 0 ∧ deriv (deriv F) 1 = 0 ∧
    deriv (deriv (deriv F)) 1 = -2*A ∧ -2*A < 0 ∧
    (∀ a ∈ Ioo (0 : ℝ) 1, F 1 < F a) ∧ (∀ a > 1, F a < F 1)
  (negative_iff : F 1 < 0 ↔ A < C) (negative_bound : F 1 < 0 → 2*A < |B|)
  (no_min_of_zero : C = 0 → ¬ IsLocalMin F 1)
structure Conclusions (d : Director) (s t k q₀ χ H : ℝ) : Prop
    extends RadialLaws (E₂ d s t k) (E₁ d t q₀) (E₀ d χ H) (radial d s t k q₀ χ H) where
  admissible : ∀ a > 0, Homogeneous (dilate d a) ∧ Decay (dilate d a) t q₀ χ H
  elastic : ∀ a > 0, ∀ q, Integrable (fun x => ((dilate d a).jet x).energy s t k q) ∧
    Global.energy (dilate d a) s t k q = E₂ (dilate d a) s t k
  total : delta d s t k q₀ χ H = (E₂ d s t k - E₀ d χ H) / 2
  zero_field : H = 0 → deriv (deriv (radial d s t k q₀ χ H)) 1 = -E₂ d s t k ∧
    deriv (deriv (radial d s t k q₀ χ H)) 1 < 0 ∧ ¬ IsLocalMin (radial d s t k q₀ χ H) 1
/-- **Theorem 3(b), decaying textures.** Take a director on ℝ³ with an L² weak gradient, integrable chiral
and aligning densities and zero integral of the null term. Assume χₐ > 0, E₂ > 0 and stationarity at
scale one under positive dilations. Then E₂ + 3E₀ = −2E₁ and E₁ < 0. Scale one is a strict local minimum
exactly when E₂ < 3E₀. At E₂ = 3E₀ the negative third derivative gives a crossing. -/
theorem soliton_decay (hd : Homogeneous d) (h : Decay d t q₀ χ H) (hχ : 0 < χ) (h₂ : 0 < E₂ d s t k)
    (hs : HasDerivAt (radial d s t k q₀ χ H) 0 1) : Conclusions d s t k q₀ χ H := by sorry
/-- **Theorem 3(b), compact perturbations.** Let a director on ℝ³ have an L² weak gradient and equal (0, 0,
1) almost everywhere outside a compact set. It follows that the chiral and aligning densities are
integrable and the null term integrates to zero. Assume χₐ > 0, E₂ > 0 and stationarity at scale one
under positive dilations. Then the virial and sign laws hold. Scale one is a strict local minimum
exactly when E₂ < 3E₀. -/
theorem soliton_compact (hd : Homogeneous d) {K : Set Space} (hK : IsCompact K)
    (hv : ∀ᵐ x, x ∉ K → d.n x = axial 1) (hχ : 0 < χ) (h₂ : 0 < E₂ d s t k)
    (hs : HasDerivAt (radial d s t k q₀ χ H) 0 1) : Conclusions d s t k q₀ χ H := by sorry
/-- **Theorem 3(b), zero field.** Take positive bulk moduli and susceptibility. Let a director on ℝ³ have
an L² weak gradient and assume it is not almost everywhere constant. If the chiral density is
integrable and the null term integrates to zero, the zero-field energy has no local minimum at scale
one under positive dilations. -/
theorem zero_field_nonconstant (hd : Homogeneous d) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hχ : 0 < χ)
    (h₁ : Integrable (chiral d t q₀)) (hz : (∫ x, nullTerm (d.G x)) = 0)
    (hn : ¬ ∃ c : Coord, ∀ᵐ x, d.n x = c) :
    ¬ IsLocalMin (radial d s t k q₀ χ 0) 1 := by sorry
end PhysicalScale
namespace Stationary
def mbba : Leslie := ⟨-18.1,-110.4,-1.1,82.6,77.9,-33.6⟩
def fiveCB : Leslie := ⟨-6.0,-81.2,-3.6,65.2,64.0,-20.8⟩
def illustrative : Leslie := ⟨-10.0,-70.0,3.0,60.0,55.0,-12.0⟩
def gain (c : Leslie) (ζ : ℝ) := (ζ^2/(3*c.least^2)) / enstrophyBound c ζ
/-- **Viscosity comparison, tabulated inputs.** Treat the tabulated viscosities as exact. All three
sets satisfy Parodi’s relation and γ₁, η_M3, η_ext, η_bf > 0. For any nonzero activity, the
reference divided by the two-branch enstrophy bound rounds to 4.36 for MBBA, 4.90 for 5CB and 2.61
for the illustrative row. -/
theorem material_gains (ζ : ℝ) (h : ζ ≠ 0) :
    mbba.Admissible ∧ fiveCB.Admissible ∧ illustrative.Admissible ∧
    2*mbba.perp ≤ mbba.ext ∧ 2*fiveCB.perp ≤ fiveCB.ext ∧ illustrative.ext < 2*illustrative.perp ∧
    gain mbba ζ ∈ Ioo (4.355:ℝ) 4.365 ∧ gain fiveCB ζ ∈ Ioo (4.895:ℝ) 4.905 ∧
    gain illustrative ζ ∈ Ioo (2.605:ℝ) 2.615 := by sorry
variable {c : Leslie}
def power (c : Leslie) (ζ : ℝ) (s : Strain) := -s.phi c + ζ*s.D33
def window {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : ℝ) := (volume.restrict (Ioc 0 T)).prod μ
end Stationary
namespace Stationary
variable {X : Type*} [MeasurableSpace X]
def mean (μ : Measure X) (g : ℝ × X → ℝ) (T : ℝ) := (∫ x, g x ∂window μ T) / (T*μ.real univ)
def imbalance (μ : Measure X) (E : ℝ → ℝ) (T : ℝ) := (E T - E 0) / (T*μ.real univ)
end Stationary
namespace Stationary
structure Velocity where (u : Fin 3 → Scalar)
def Velocity.grad (v : Velocity) (x : Space) : Mat := Matrix.of fun i j => (v.u i).g x j
structure NoSlip (D : Body) (v : Velocity) : Prop where
  (sobolev : ∀ i, (v.u i).H1 D) (wall : ∀ i, ∀ᵐ x ∂D.σ, (v.u i).tr x = 0)
  (div : ∀ᵐ x ∂D.μ, (v.grad x).trace = 0)
variable {D : Body} {c : Leslie} {ζ : ℝ} {s : ℝ × Space → Strain} {E : ℝ → ℝ} {v : ℝ → Velocity} {Q : ℝ × Space → Frame}
def enstrophy (v : ℝ → Velocity) (x : ℝ × Space) := curlSq ((v x.1).grad x.2)
structure Evolution (D : Body) (c : Leslie) (ζ : ℝ) (s : ℝ × Space → Strain)
    (v : ℝ → Velocity) (Q : ℝ × Space → Frame) (E : ℝ → ℝ) : Prop where
  measurable : MeasurableSet D.region
  bounded : Bornology.IsBounded D.region
  positive : 0 < D.μ.real univ
  velocity : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), NoSlip D (v t)
  strain : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ x ∂D.μ,
    (Q (t,x)).O.transpose * symPart ((v t).grad x) * (Q (t,x)).O = (s (t,x)).matrix
  diss : ∀ T > 0, Integrable (fun x => (s x).phi c) (window D.μ T)
  square : ∀ T > 0, Integrable (fun x => (s x).Dsq) (window D.μ T)
  axial : ∀ T > 0, Integrable (fun x => (s x).D33) (window D.μ T)
  curl : ∀ T > 0, Integrable (enstrophy v) (window D.μ T)
  balance : ∀ T > 0, E T - E 0 =
    ∫ t in Ioc (0:ℝ) T, ∫ x, power c ζ (s (t,x)) ∂D.μ
/-- **Theorem 4(b), finite-window bounds.** Take a bounded measurable region Ω of positive volume.
Assume Parodi’s relation and γ₁, η_M3, η_ext, η_bf > 0. For almost every t > 0 take L² velocity
components and L² gradients satisfying the zero-trace Green tests. The gradient is trace-free and
its symmetric part is D in a frame Q whose third axis represents the director. Assume Φ, |D|², D₃₃
and |curl u|² are integrable on (0, T] × Ω for every T > 0. Let E be any real function of time
with E(T) − E(0) equal to the integral of ζD₃₃ − Φ on each such window. If E(T) − E(0) = o(T),
mean dissipation and enstrophy eventually lie below their respective ceilings plus any ε > 0. The
proof uses the integrated energy equality with power density ζD₃₃ − Φ on each window. -/
theorem time_ceilings (hc : c.Admissible) (h : Evolution D c ζ s v Q E)
    (hs : Tendsto (imbalance D.μ E) atTop (𝓝 0)) :
    (∀ a > dissipationBound c ζ, ∀ᶠ T in atTop, mean D.μ (fun x => (s x).phi c) T < a) ∧
    (∀ b > enstrophyBound c ζ, ∀ᶠ T in atTop, mean D.μ (enstrophy v) T < b) ∧
    (∀ a, Tendsto (mean D.μ (fun x => (s x).phi c)) atTop (𝓝 a) → a ≤ dissipationBound c ζ) ∧
    (∀ b, Tendsto (mean D.μ (enstrophy v)) atTop (𝓝 b) → b ≤ enstrophyBound c ζ) := by sorry
end Stationary
open scoped NNReal
namespace Sharpness
def surfaceArea (Ω : Set Space) : Measure Space :=
  ENNReal.ofReal (π / 4) • (Measure.hausdorffMeasure 2 : Measure Space).restrict (frontier Ω)
def LipschitzCharts (Ω : Set Space) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (r : ℝ) (Q : Space ≃ₗᵢ[ℝ] Space)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (C : ℝ≥0),
    0 < r ∧ LipschitzWith C g ∧ g 0 = 0 ∧
    ∀ y ∈ Metric.ball x r, let z := Q (y - x)
                          y ∈ Ω ↔ z 2 < g !₂[z 0, z 1]
structure Genuine (D : Body) : Prop where
  (isOpen : IsOpen D.region) (connected : IsConnected D.region) (bounded : Bornology.IsBounded D.region)
  (charts : LipschitzCharts D.region) (area : D.σ = surfaceArea D.region) (finite : IsFiniteMeasure D.σ)
  (normal : AEStronglyMeasurable D.ν D.σ) (unit : ∀ᵐ x ∂D.σ, ∑ i, (D.ν x i)^2 = 1)
  outward : ∀ φ : Space → ℝ, ContDiff ℝ 1 φ → ∀ i : Fin 3,
    (∫ x in D.region, fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      ∫ x, φ x * D.ν x i ∂D.σ
variable {D B : Body}
structure SobolevTrace (Ω : Set Space) (ν : Space → Coord) (f : Scalar) : Prop where
  (value : MemLp f.val 2 (volume.restrict Ω))
  gradient : ∀ i, MemLp (fun x => f.g x i) 2 (volume.restrict Ω)
  (trace : MemLp f.tr 2 (surfaceArea Ω))
  interior : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin 3, (∫ x in Ω, f.val x * fderiv ℝ φ x (EuclideanSpace.single i 1) +
      f.g x i * φ x) = 0
  green : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i : Fin 3,
    (∫ x in Ω, f.val x * fderiv ℝ φ x (EuclideanSpace.single i 1) + f.g x i * φ x) =
      ∫ x, f.tr x * φ x * ν x i ∂surfaceArea Ω
def robinValues (Ω : Set Space) (ν : Space → Coord) (β : ℝ) : Set ℝ :=
  {r | ∃ f : Scalar, SobolevTrace Ω ν f ∧ 0 < (∫ x in Ω, f.val x ^ 2) ∧
    r = ((∫ x in Ω, ‖(WithLp.toLp 2 (f.g x) : Space)‖ ^ 2) +
      β * (∫ x, f.tr x ^ 2 ∂surfaceArea Ω)) / (∫ x in Ω, f.val x ^ 2)}
def robinLambda (Ω : Set Space) (ν : Space → Coord) (β : ℝ) : ℝ := sInf (robinValues Ω ν β)
def dirichletValues (Ω : Set Space) (ν : Space → Coord) : Set ℝ :=
  {r | ∃ f : Scalar, SobolevTrace Ω ν f ∧ 0 < (∫ x in Ω, f.val x ^ 2) ∧ (∀ᵐ x ∂surfaceArea Ω, f.tr x = 0) ∧
    r = (∫ x in Ω, ‖(WithLp.toLp 2 (f.g x) : Space)‖ ^ 2) / (∫ x in Ω, f.val x ^ 2)}
def dirichletLambda (Ω : Set Space) (ν : Space → Coord) : ℝ := sInf (dirichletValues Ω ν)
def BosselDaners : Prop := ∀ (D B : Body), Genuine D → Genuine B → ∀ r : ℝ, 0 < r →
    B.region = Metric.ball (0 : Space) r → volume B.region = volume D.region →
    ∀ β : ℝ, 0 < β → robinLambda B.region B.ν β ≤ robinLambda D.region D.ν β
structure ScalarInputs (D : Body) : Prop where
  (chain : Published.Chain D) (dirichlet : Published.DirichletBound D)
/-- **Theorem 3(a), equal-volume comparison.** Compare bounded connected Lipschitz domains of
equal volume with surface area measure and outward unit normals. For fixed k, p, W > 0, a ball of
positive radius centered at the origin minimizes both sufficient levels k λ_D and p λ_R(W/p). The
proof uses the C¹ Gauss divergence formula and the Dirichlet variational bound on both domains,
and the Bossel–Daners inequality. -/
theorem ball_bounds (hD : Genuine D) (hB : Genuine B) (hd : Published.DirichletBound D)
    (hb : Published.DirichletBound B) (h : BosselDaners)
    {r : ℝ} (hr : 0 < r) (hball : B.region = Metric.ball (0 : Space) r)
    (hv : volume B.region = volume D.region) {k p W : ℝ} (hk : 0 < k) (hp : 0 < p) (hW : 0 < W) :
    k * dirichletLambda B.region B.ν ≤ k * dirichletLambda D.region D.ν ∧
    p * robinLambda B.region B.ν (W/p) ≤ p * robinLambda D.region D.ν (W/p) := by sorry
end Sharpness
end Nematic
namespace Nematic
open scoped Interval
namespace Sharpness
namespace Slab
def mass (d : ℝ) (u : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..d, u x ^ 2
def cost (d : ℝ) (u : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..d, deriv u x ^ 2
def plates (u : ℝ → ℝ) (d : ℝ) : ℝ := u 0 ^ 2 + u d ^ 2
def H1 (d : ℝ) (u : ℝ → ℝ) : Prop := AbsolutelyContinuousOnInterval u 0 d ∧
  IntervalIntegrable (fun x => deriv u x ^ 2) volume 0 d
def dirichlet (d : ℝ) : Set ℝ :=
  {r | ∃ u, H1 d u ∧ 0 < mass d u ∧ u 0 = 0 ∧ u d = 0 ∧ r = cost d u / mass d u}
def robin (d β : ℝ) : Set ℝ := {r | ∃ u, H1 d u ∧ 0 < mass d u ∧ r = (cost d u + β * plates u d) / mass d u}
variable {d k : ℝ} {u : ℝ → ℝ}
/-- **Theorem 3(a), slab.** For positive plate spacing d, elastic constant K and anchoring strength W, the
transverse Dirichlet and Robin infima are π²/d² and 4α²/d² with α tan α = Wd/(2K) and 0 < α < π/2. -/
theorem slab_spectrum {K W : ℝ} (hd : 0 < d) (hk : 0 < K) (hw : 0 < W) :
    sInf (dirichlet d) = π^2 / d^2 ∧ ∃ α ∈ Ioo 0 (π/2), α * Real.tan α = W*d/(2*K) ∧
      sInf (robin d (W/K)) = 4*α^2 / d^2 := by sorry
end Slab
end Sharpness
end Nematic
namespace Nematic
namespace Sharpness
def negativeFields (D : Body) (A : Set Director) (K W : ℝ) : Set ℝ :=
  {h | 0 ≤ h ∧ ∃ d ∈ A, d.total D K K K K W h < 0}
def onset (D : Body) (A : Set Director) (K W : ℝ) : ℝ := sInf (negativeFields D A K W)
variable {D B : Body}
/-- **Theorem 3(a), equal-constant ball thresholds.** Set all four elastic constants to K > 0 and
take W > 0. Compare bounded connected Lipschitz domains of equal volume with surface area measure
and outward unit normals. A ball of positive radius centered at the origin minimizes both onset
levels for negative energy among H¹ directors with six square-integrable adapted gradient entries
under strong and weak anchoring. The proof uses the C¹ Gauss divergence formula, scalar
trigonometric chain rule with traces and Dirichlet variational bound on both domains, and the
Bossel–Daners inequality. -/
theorem ball_onsets (hD : Genuine D) (hB : Genuine B) (aD : ScalarInputs D)
    (aB : ScalarInputs B) (h : BosselDaners)
    {r : ℝ} (hr : 0 < r) (hball : B.region = Metric.ball (0 : Space) r)
    (hv : volume B.region = volume D.region) {K W : ℝ} (hk : 0 < K) (hW : 0 < W) :
    onset B (strongClass B) K 0 ≤ onset D (strongClass D) K 0 ∧
    onset B (weakClass B) K W ≤ onset D (weakClass D) K W := by sorry
end Sharpness
open scoped NNReal
namespace Infinite
open Spectral
variable {D : Body} {J : Space → CoreJet}
def ZeroLipschitzChain (D : Body) : Prop := ∀ (u : Space → Entries) (du : Space → Fin 3 → Entries),
    (∀ i j, W12 D (fun x => u x i j) (fun x k => du x k i j)) →
    ∀ (f : Entries → ℝ) (C : ℝ≥0), LipschitzWith C f → f 0 = 0 →
      W12 D (fun x => f (u x)) (fun x k => lineDeriv ℝ f (u x) (du x k))
def labVelocity (K : CoreJet) (k : Fin 3) : Coord := K.O.mulVec (K.v k)
def columnSign (K : CoreJet) (i : Fin 3) : ℝ := K.O i 0 / √(K.P i i)
structure Eigenvector (K : CoreJet) (i : Fin 3) (n : Coord) (dn : Fin 3 → Coord) : Prop where
  (normalized : ∀ a, n a = K.P a i / √(K.P i i)) (unit : ∑ a, n a * n a = 1)
  (eigen : K.Q.mulVec n = K.eig 0 • n) (projection : projector n = K.P)
  derivative : ∀ k a, dn k a = labVelocity K k a * columnSign K i
  (gradient : (∑ k, ∑ a, (dn k a)^2) = K.gradE)
def EigenvectorCharts (D : Body) (J : Space → CoreJet) : Prop := ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ i : Fin 3,
    ∃ (n : Space → Coord) (dn : Space → Fin 3 → Coord), (∀ a, W12 D (fun x => n x a) (fun x k => dn x k a)) ∧
      ∀ᵐ x ∂D.μ, δ ≤ (J x).gap → ε ≤ (J x).P i i → Eigenvector (J x) i (n x) (dn x)
end Infinite
namespace Infinite
open Spectral
variable {D : Body} {J : Space → CoreJet} {fB : Mat → ℝ} {feq S η L₁ L₂ L₃ : ℝ}
structure Estimates (D : Body) (J : Space → CoreJet) (fB : Mat → ℝ)
    (feq L₁ L₂ L₃ S η β : ℝ) : Prop where
  positive : 0 < β
  projection : ThresholdProjection D J
  eigenvectors : EigenvectorCharts D J
  pointwise : ∀ᵐ x ∂D.μ, 0 < (J x).gap →
    (J x).gradP = 2 * (J x).gradE ∧ (J x).gap^2 * (J x).gradP ≤ (J x).gradQ
  integrable_projection : IntegrableOn (fun x => (J x).gradP) (Core.exterior J η S) D.μ
  exterior_finite : D.μ (Core.exterior J η S) < ⊤
  core_infinite : D.μ (Core.region J η S) = ⊤
  bulk_infinite : (∫⁻ x, ENNReal.ofReal (fB (J x).Q - feq) ∂D.μ) = ⊤
  integrable_elastic : Integrable
    (fun x => L₁ / 2 * (J x).gradQ + (J x).secondary L₂ L₃) D.μ
  measurable : AEStronglyMeasurable (fun x => (J x).density L₁ L₂ L₃ fB feq) D.μ
  negative_finite : (∫⁻ x, ENNReal.ofReal (-(J x).density L₁ L₂ L₃ fB feq) ∂D.μ) < ⊤
  energy_infinite : extendedIntegral D.μ (fun x => (J x).density L₁ L₂ L₃ fB feq) = ⊤
  bound_infinite :
    ((L₁ / 2 * η^2 * S^2 * (∫ x in Core.exterior J η S, (J x).gradP ∂D.μ) : ℝ) : EReal) +
      ↑(ENNReal.ofReal β * D.μ (Core.region J η S)) = ⊤
  global_bound :
    ((L₁ / 2 * η^2 * S^2 * (∫ x in Core.exterior J η S, (J x).gradP ∂D.μ) : ℝ) : EReal) +
      ↑(ENNReal.ofReal β * D.μ (Core.region J η S)) ≤
        extendedIntegral D.μ (fun x => (J x).density L₁ L₂ L₃ fB feq)
/-- **Theorem 2(c), infinite volume.** Take a symmetric traceless W¹,² tensor on an open set of infinite
volume, with the tensor itself in L². Assume a continuous coercive nonnegative bulk excess that vanishes
only at uniaxial states of top gap S > 0. The projection estimate holds at positive top gap. For
0 < η < 1 the set with gap at least ηS has finite volume. The core volume, integrated bulk excess and
both sides of the extended energy bound are infinite for all elastic coefficients. The proof uses the
zero-preserving scalar Lipschitz chain rule. -/
theorem defect_cores (ho : IsOpen D.region) (hvol : D.μ univ = ⊤)
    (chain : ZeroLipschitzChain D) (b : Potential fB feq S) (A : Space → Mat) (H : Space → Fin 3 → Mat)
    (hs : ∀ᵐ x ∂D.μ, (A x).transpose = A x ∧ (A x).trace = 0)
    (hw : ∀ i j, W12 D (fun x => A x i j) (fun x k => H x k i j)) :
    ∃ J : Space → CoreJet, (fun x => (J x).Q) =ᵐ[D.μ] A ∧ (fun x => (J x).dQ) =ᵐ[D.μ] H ∧ Spectral.Field D J ∧
      (∀ x, 0 < (J x).gap → (J x).Differential) ∧ ∀ L₁ L₂ L₃ η : ℝ, η ∈ Ioo (0 : ℝ) 1 →
        Estimates D J fB feq L₁ L₂ L₃ S η (Core.bulkFloor fB feq orderedGap η S) := by sorry
end Infinite
end Nematic
namespace Nematic
namespace Molecular
open Decay
variable {B : Body} {d : Director} {s : Slice} {p : Parameters}
def dirichlet (B : Body) (K : ℝ) (n : Space → Coord) := K / 2 * ∫ x, frob (gradient n x) ∂B.μ
def perturb (n v : Space → Coord) (t : ℝ) (x : Space) (i : Fin 3) := n x i + t * v x i
variable {n v : Space → Coord}
def SmoothTest (B : Body) (v : Space → Coord) := ∀ i, C1 B (fun y => v y i)
variable {K : ℝ} {g g' : Space → Coord}
def project (n u : Coord) (i : Fin 3) := u i - (∑ j, n j * u j) * n i
def corotational (F : Flow) (t : ℝ) (x : Space) (i : Fin 3) :=
  let s := F t
  let A := gradient s.u x
  deriv (fun τ => (F τ).d.n x i) t + (∑ j, s.u x j * gradient s.d.n x i j) -
    ∑ j, (A i j - A j i)/2 * s.d.n x j
def leslie (s : Slice) (p : Parameters) (N : Space → Coord) (x : Space) (i : Fin 3) :=
  p.γ * N x i + p.γ₂ * project (s.d.n x) ((s.strain x).mulVec (s.d.n x)) i
variable {F : Flow} {t : ℝ}
def IsElasticGradient (B : Body) (K : ℝ) (d : Director) (g : Space → Coord) : Prop :=
  (∀ i, Integrable (fun x => g x i) B.μ) ∧ ∀ v, SmoothTest B v → (∀ᵐ x ∂B.σ, v x = 0) →
    Tendsto (fun h => (dirichlet B K (perturb d.n v h) - d.elastic B K K K K) / h)
      (𝓝[≠] 0) (𝓝 (∫ x, ∑ i, v x i * g x i ∂B.μ))
def Printed (F : Flow) (B : Body) (p : Parameters) (t : ℝ) : Prop := ∃ g, IsElasticGradient B p.K (F t).d g ∧
    ∀ᵐ x ∂B.μ, ∀ i, leslie (F t) p (corotational F t) x i = -project ((F t).d.n x) (g x) i
structure Equations (F : Flow) (B : Body) (p : Parameters) (t : ℝ) : Prop where
  (noSlip : ∀ᵐ x ∂B.σ, (F t).u x = 0) (anchored : (F t).d.strong B)
  (trace : ∀ᵐ x ∂B.σ, (F t).d.n x = (F t).d.tr x) (jet : ∀ᵐ x ∂B.μ, gradient (F t).d.n x = (F t).d.G x)
  strain : ∀ᵐ x ∂B.μ, ((F t).r x).lab ((F t).d.frame x) = symmPart (gradient (F t).u x)
  incompressible : ∀ᵐ x ∂B.μ, (gradient (F t).u x).trace = 0
  (cone : ∀ᵐ x ∂B.μ, p.c ≤ (F t).d.n x 2) (corotation : Corotation F B t) (printed : Printed F B p t)
end Molecular
namespace SurfaceTrace
open Global
def diff (j : Fin 3) (f : Space → ℝ) (x : Space) := fderiv ℝ f x (axisVector j)
structure Test (f : Space → ℝ) : Prop where (smooth : ContDiff ℝ ∞ f) (compact : HasCompactSupport f)
end SurfaceTrace
namespace SurfaceTrace
open Colloid Global
variable {U : Set Space} {f g : Space → ℝ} {G : Fin 3 → Space → ℝ}
structure Interior (U : Set Space) (f : Space → ℝ) (G : Fin 3 → Space → ℝ) : Prop where
  (value : MemLp f 2 (volume.restrict U)) (grad : ∀ i, MemLp (G i) 2 (volume.restrict U))
  weak : ∀ (φ : Space → ℝ), Test φ → tsupport φ ⊆ U → ∀ i,
    (∫ x in U, f x * diff i φ x + G i x * φ x) = 0
structure Strong (U : Set Space) (u : ℕ → Space → ℝ) (f : Space → ℝ) : Prop where
  (seq : ∀ n, MemLp (u n) 2 (volume.restrict U)) (lim : MemLp f 2 (volume.restrict U))
  conv : Tendsto (fun n => (seq n).toLp (u n)) atTop (𝓝 (lim.toLp f))
variable {u v : ℕ → Space → ℝ}
def ZeroDensity (U : Set Space) : Prop := ∀ (f : Space → ℝ) (G : Fin 3 → Space → ℝ), Interior U f G →
    (∀ x ∈ frontier U, Tendsto f (𝓝[U] x) (𝓝 0)) →
    ∃ u : ℕ → Space → ℝ, (∀ n, Test (u n) ∧ tsupport (u n) ⊆ U) ∧
      Strong U u f ∧ ∀ i, Strong U (fun n => diff i (u n)) (G i)
end SurfaceTrace
namespace SurfaceTrace
open Colloid Global
def surfaceArea (U : Set Space) : Measure Space :=
  ENNReal.ofReal (π / 4) • (μH[2] : Measure Space).restrict (frontier U)
def ExteriorGauss (U : Set Space) (ν : Space → Coord) : Prop :=
  ∀ φ, Test φ → ∀ i, Integrable (fun x => φ x * (-ν x i)) (surfaceArea U) ∧
    (∫ x in (closure U)ᶜ, diff i φ x) = ∫ x, φ x * (-ν x i) ∂surfaceArea U
structure Particle (P : Surface) : Prop where
  (connected : IsConnected (frontier P.body.region))
  defining : ∃ ρ : Space → ℝ, ContDiff ℝ ∞ ρ ∧ P.body.region = {x | ρ x < 0} ∧
    ∀ x ∈ frontier P.body.region, ∀ i, diff i ρ x = P.body.ν x i
  (area : P.body.σ = surfaceArea P.body.region) (gauss : ExteriorGauss P.body.region P.body.ν)
variable {P : Surface} {d : Director} {c : Coord}
def shifted (d : Director) (c : Coord) (i : Fin 3) (x : Space) := d.n x i - c i
end SurfaceTrace
namespace SurfaceTrace
open Colloid Global
def jac (v : Coord) (M : Mat) (ν : Coord) : ℝ := v ⬝ᵥ (Mᵀ.adjugate *ᵥ ν)
variable {P : Surface} {deg : Degree} {g : ℕ}
def BoundaryDegree (deg : Degree) (D : Body) : Prop := ∀ f : Space → Coord, ContDiff ℝ ∞ f →
    (∀ x ∈ frontier D.region, f x ⬝ᵥ f x = 1) → (∫ x, jac (f x) (derivativeMatrix f x) (D.ν x) ∂D.σ) =
      4 * π * (deg.val D.region f : ℝ)
def TotalCurvature (P : Surface) (g : ℕ) : Prop := (∫ x, P.gauss x ∂P.body.σ) = 2 * π * (2 - 2 * (g : ℝ))
end SurfaceTrace
namespace SurfaceTrace
open Colloid Global
variable {P : Surface} {d : Director} {deg : Degree} {A : Finset Space} {charge : Space → ℤ} {g : ℕ} {c a : Space} {R D s t k : ℝ}
structure Facts (deg : Degree) (P : Surface) (d : Director) (A : Finset Space)
    (charge : Space → ℤ) : Prop where
  radial : ∀ (z : Space) (r : ℝ), 0 < r → deg.val (Metric.ball z r) (Colloid.radial z r) = 1
  degrees : LocalDegrees deg d A charge
  nonzero : ∀ a ∈ A, charge a ≠ 0
  finite : IsFiniteMeasure P.body.σ
  area_pos : 0 < P.body.σ.real univ
  gauss : Integrable P.gauss P.body.σ
  mean : Integrable P.mean P.body.σ
  normal : Integrable P.body.ν P.body.σ
  trace : Integrable d.n P.body.σ
  boundary : Integrable (boundaryFlux P d) P.body.σ
  bulk : Integrable (fun x => nullTerm (d.G x)) P.ext.μ
  energy : ∀ s t k q, Integrable (fun x => (d.jet x).energy s t k q) P.ext.μ
  mass : Integrable (fun x => ‖Flux.current d x‖) P.ext.μ
  sobolev : ∃ c : Coord, ∃ K : Set Space, IsCompact K ∧ (∀ x ∉ K, d.n x = c) ∧
    ∀ i, (Scalar.mk (shifted d c i) (fun x j => d.G x i j) (shifted d c i)).H1 P.ext
  null : NullTrace P d
  curvature : (∫ x, nullTerm (d.G x) ∂P.ext.μ) = 2 * P.meanIntegral
/-- **Theorem 2(b).** Take a bounded open inclusion with smooth connected boundary of genus g.
Assume an exterior director with all six adapted gradient entries in L², smooth off finitely many
exterior defects of nonzero local degree, continuous up to the boundary with outward normal
anchoring and constant outside a compact set. For s, t, k > 0 and any saddle-splay q the charges
sum to g − 1. Energy satisfies the mean curvature bound and the supremum bound over shifts in [0,
2 min(s, t)]. The proof uses an integer degree with the usual boundary laws, the exterior Gauss
formula, scalar density for zero boundary values, the spherical and boundary degree formulas and
Gauss–Bonnet. -/
theorem theorem2b (hp : Particle P) (hd : ZeroDensity P.ext.region)
    (hdeg : DegreeFormula deg) (hb : BoundaryDegree deg P.body) (hg : TotalCurvature P g)
    (hn : Texture P d A) (hl : LocalDegrees deg d A charge) (hz : ∀ a ∈ A, charge a ≠ 0)
    (hs : 0 < s) (htw : 0 < t) (hk : 0 < k) (q : ℝ) :
    Facts deg P d A charge ∧ (∑ a ∈ A, charge a) = (g : ℤ) - 1 ∧
    q * P.meanIntegral ≤ d.elastic P.ext s t k q ∧
    sSup (comparison P d s t k q '' Icc 0 (2 * min s t)) ≤ d.elastic P.ext s t k q := by sorry
/-- **Theorem 2(b), clear annulus.** Outside a ball of radius R > 0 take a director with all six
adapted gradient entries in L², smooth off finitely many exterior defects of nonzero local degree,
continuous up to the sphere with outward normal anchoring and constant outside a compact set.
Assume positive bulk moduli and no defects at radii in (R, D) for D > R. The net charge is −1,
energy is at least 4πqR for any saddle-splay q, and exterior length is at least D − R. The proof
uses an integer degree with the usual boundary laws, the exterior Gauss formula, scalar density
for zero boundary values and the spherical degree formula. -/
theorem sphere_bounds (ha : P.body.σ = surfaceArea P.body.region)
    (hgreen : ExteriorGauss P.body.region P.body.ν) (hd : ZeroDensity P.ext.region) (hdeg : DegreeFormula deg)
    (hn : Texture P d A) (hl : LocalDegrees deg d A charge) (hz : ∀ a ∈ A, charge a ≠ 0)
    (hs : 0 < s) (htw : 0 < t) (hk : 0 < k) (q : ℝ)
    (hball : P.body.region = Metric.ball c R) (hR : 0 < R) (hD : R < D) (he : ClearAnnulus A c R D) :
    Facts deg P d A charge ∧ (∑ a ∈ A, charge a) = -1 ∧
    4 * π * q * R ≤ d.elastic P.ext s t k q ∧ D - R ≤ lengthExt P d := by sorry
/-- **Theorem 2(b), single satellite.** Outside a ball of radius R > 0 take a director with all
six adapted gradient entries in L², smooth off one exterior defect of given local degree,
continuous up to the sphere with outward normal anchoring and constant outside a compact set. For
positive bulk moduli and any saddle-splay q, the charge is −1, energy is at least 4πqR and
exterior length is at least D − R, where D is the defect’s distance from the center. The proof
uses an integer degree with the usual boundary laws, the exterior Gauss formula, scalar density
for zero boundary values and the spherical degree formula. -/
theorem satellite (ha : P.body.σ = surfaceArea P.body.region)
    (hgreen : ExteriorGauss P.body.region P.body.ν) (hd : ZeroDensity P.ext.region) (hdeg : DegreeFormula deg)
    (hn : Texture P d {a}) (hl : LocalDegrees deg d {a} charge)
    (hs : 0 < s) (htw : 0 < t) (hk : 0 < k) (q : ℝ) (hball : P.body.region = Metric.ball c R) (hR : 0 < R) :
    Facts deg P d {a} charge ∧ charge a = -1 ∧ R < dist a c ∧
    4 * π * q * R ≤ d.elastic P.ext s t k q ∧ dist a c - R ≤ lengthExt P d := by sorry
end SurfaceTrace
namespace CompactSystem
open Global (Sobolev LocalSobolev Distributional)
open Flux
variable {d : Director} {v : Coord} {K : Set Space} {ζ : Space → ℝ} {c : Charges}
/-- **Theorem 1(a), weighted charge.** Let n be a unit director with n − v in H¹ and n = v almost everywhere
outside a compact set. For m, k > 0 and any unit axis, applying the calibration weight to the current
multiplies its prescribed distributional point charges by the effective constant against every smooth
compactly supported test. -/
theorem PhiStar_jacobian (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v) (hc : Distributional d c)
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ)
    (e : Space) (he : ‖e‖ = 1) {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    (∫ x, PhiStar m k (d.u e x) * fderiv ℝ ζ x (current d x)) = -(4*π)*keff m k*c.eval ζ := by sorry
end CompactSystem
namespace Global
/-- **Theorem 1(a), bounded formulation.** Assume positive bulk moduli. Let a locally H¹ unit director on ℝ³
be constant almost everywhere outside a bounded region. Prescribe its distributional charges on ℝ³,
including the boundary. The energy in the region is independent of saddle-splay and satisfies the moment
and dual length bounds. -/
theorem bounded_extension {d : Director} {D : Body}
    {v : Coord} {c : Charges} (hd : LocalSobolev d) (hD : Bornology.IsBounded D.region)
    (hv : ∀ᵐ x, x ∉ D.region → d.n x = v)
    (hc : Distributional d c) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, d.elastic D s t k q = d.elastic D s t k r) ∧ 4*π*keff (min s t) k*‖c.moment‖ ≤ d.elastic D s t k q ∧
    4*π*min (min s t) (√(min s t*k))*c.length ≤ d.elastic D s t k q := by sorry
end Global
open scoped RealInnerProductSpace
namespace Sphere
def square : Charges := ⟨4, ![0, axis 0 + axis 1, axis 0, axis 1], ![1, 1, -1, -1]⟩
/-- **Alternating square, dual length.** For the alternating unit square and m, k > 0, the dual and matching
lengths are 2. The minimum integrated cost equals 4π times the effective constant times that length and
is positive. -/
theorem square_normalization {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    square.length = 2 ∧ Lmin = 2 ∧ (⨅ σ : Matching, ∫ p, cost (gamma m k p) σ ∂area) =
      4 * π * keff m k * square.length ∧ 0 < 4 * π * keff m k * square.length := by sorry
end Sphere
end Nematic
namespace Nematic
namespace Stationary
/-- **Theorem 4(b), reference bound.** Take a bounded measurable region Ω of positive volume.
Assume Parodi’s relation and γ₁, η_M3, η_ext, η_bf > 0. For almost every t > 0 take L² velocity
components and L² gradients satisfying the zero-trace Green tests. The gradient is trace-free and
its symmetric part is D in a frame Q whose third axis represents the director. Assume Φ, |D|², D₃₃
and |curl u|² are integrable on (0, T] × Ω for every T > 0. Let E be any real function of time
with E(T) − E(0) equal to the integral of ζD₃₃ − Φ on each such window. If E(T) − E(0) = o(T) and
mean enstrophy converges, its limit is at most the two-branch bound, which is at most
ζ²/(3η_min²). The proof uses the integrated energy equality with power density ζD₃₃ − Φ on each
window. -/
theorem baseline_limit {D : Body} {c : Leslie} {ζ : ℝ} {s : ℝ × Space → Strain}
    {E : ℝ → ℝ} {v : ℝ → Velocity} {Q : ℝ × Space → Frame} (hc : c.Admissible) (h : Evolution D c ζ s v Q E)
    (hs : Tendsto (imbalance D.μ E) atTop (𝓝 0)) {b : ℝ} (ht : Tendsto (mean D.μ (enstrophy v)) atTop (𝓝 b)) :
    b ≤ enstrophyBound c ζ ∧ enstrophyBound c ζ ≤ ζ^2/(3*c.least^2) := by sorry
end Stationary
namespace Active
open Decay
def stress (ζ : ℝ) (n : Coord) : Mat := Matrix.of fun i j => -ζ * (n i * n j)
def work (σ G : Mat) := -(∑ i, ∑ j, σ i j * G i j)
def forcePower (B : Body) (u : Space → Coord) (σ : Space → Mat) :=
  ∫ x, ∑ i, ∑ j, diff (fun y => σ y i j) j x * u x i ∂B.μ
variable {B : Body} {u : Space → Coord} {σ : Space → Mat}
def Forced (F : Flow) (B : Body) (p : Parameters) (σ : ℝ → Space → Mat) (t : ℝ) : Prop :=
  HasDerivAt (energy F B p) (-(F t).dissipation B p + forcePower B (F t).u (σ t)) t
structure Smooth (F : Flow) (B : Body) (p : Parameters) (a b : ℝ) : Prop where
  (continuous : ContinuousOn (energy F B p) (Icc a b))
  finite : ∀ t ∈ Icc a b, Integrable (fun x => lengthSq ((F t).u x)) B.μ ∧
    Integrable (fun x => ((F t).d.jet x).energy p.K p.K p.K p.K) B.μ
  (director : ∀ t ∈ Ioo a b, C2 B (F t).d.n) (velocity : ∀ t ∈ Ioo a b, C2 B (F t).u)
  equations : ∀ t ∈ Ioo a b, Molecular.Equations F B p t
  forced : ∀ t ∈ Ioo a b, Forced F B p (fun τ x => stress p.ζ ((F τ).d.n x)) t
variable {F : Flow} {p : Parameters} {a b : ℝ}
/-- **Theorem 4(c).** Let Ω be bounded and open with σ(Ω) = 0 for the boundary measure σ. Set all elastic
constants to K. Assume Parodi’s relation and K, ρ, λ, γ₁, η_M3, η_ext, η_bf > 0. Require continuous
total energy and spatially integrable kinetic and elastic densities at every time in [a, b]. On (a, b)
take n and u spatially C² on the closure, with strong upward anchoring, n_z ≥ c > 0, no slip,
incompressibility and the variational director law with compatible traces, gradients, strain and
corotation. Energy never increases for |ζ| ≤ ζ_c and decays exponentially forward at the stated rate for
|ζ| ≤ (1 − ε)ζ_c with 0 < ε ≤ 1. The proof uses Green’s formula, the Dirichlet Poincaré inequality with
constant λ and the mechanical energy law with body force div(−ζ n ⊗ n) at interior times. -/
theorem decay (hp : p.Positive) (hb : Bornology.IsBounded B.region) (ho : IsOpen B.region)
    (hσ : ∀ᵐ x ∂B.σ, x ∉ B.region) (green : Green B) (pc : DirichletPoincare B p.lam) (h : Smooth F B p a b) :
    (|p.ζ| ≤ p.critical → (∀ t ∈ Ioo a b, deriv (energy F B p) t ≤ 0) ∧ AntitoneOn (energy F B p) (Icc a b)) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → |p.ζ| ≤ (1-ε) * p.critical →
      0 < p.rate ε ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
        energy F B p v ≤ energy F B p u * Real.exp (-p.rate ε * (v-u))) := by sorry
end Active
namespace Active
open Stationary
structure Kinematics (D : Body) (c : Leslie) (s : ℝ × Space → Strain)
    (v : ℝ → Velocity) (Q : ℝ × Space → Frame) : Prop where
  measurable : MeasurableSet D.region
  bounded : Bornology.IsBounded D.region
  positive : 0 < D.μ.real univ
  velocity : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), NoSlip D (v t)
  strain : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ x ∂D.μ,
    (Q (t,x)).O.transpose * symPart ((v t).grad x) * (Q (t,x)).O = (s (t,x)).matrix
  diss : ∀ T > 0, Integrable (fun x => (s x).phi c) (window D.μ T)
  square : ∀ T > 0, Integrable (fun x => (s x).Dsq) (window D.μ T)
  axial : ∀ T > 0, Integrable (fun x => (s x).D33) (window D.μ T)
  curl : ∀ T > 0, Integrable (enstrophy v) (window D.μ T)
def Mechanical (D : Body) (c : Leslie) (s : ℝ × Space → Strain)
    (v : ℝ → Velocity) (E : ℝ → ℝ) (σ : ℝ × Space → Mat) : Prop :=
  ∀ T > 0, E T - E 0 = ∫ t in Ioc (0:ℝ) T, ∫ x, -(s (t,x)).phi c + work (σ (t,x)) ((v t).grad x) ∂D.μ
variable {D : Body} {c : Leslie} {ζ : ℝ} {s : ℝ × Space → Strain} {E : ℝ → ℝ} {v : ℝ → Velocity} {Q : ℝ × Space → Frame}
def kinetic (D : Body) (v : Velocity) (ρ : ℝ) := ρ/2 * ∫ x, ∑ i, ((v.u i).val x)^2 ∂D.μ
def total (D : Body) (v : ℝ → Velocity) (d : ℝ → Director) (ρ S T k q t : ℝ) :=
  kinetic D (v t) ρ + (d t).elastic D S T k q
def axes (d : ℝ → Director) (p : ℝ × Space) := (d p.1).frame p.2
structure EnergyData (D : Body) (v : ℝ → Velocity) (d : ℝ → Director) : Prop where
  velocity : ∀ t : ℝ, 0 ≤ t → ∀ i, MemLp ((v t).u i).val 2 D.μ
  (director : ∀ t : ℝ, 0 ≤ t → (d t).H1 D)
/-- **Theorem 4(b), applied stress.** Take a bounded measurable region Ω of positive volume. Assume Parodi’s
relation and γ₁, η_M3, η_ext, η_bf > 0. At each t ≥ 0 take u in L² and require Director.H1 for n with
the supplied measure, normal and unit trace in the scalar Green tests. For almost every t > 0 the
L² velocity and L² gradient satisfy the zero-trace Green tests. The gradient is trace-free and its
symmetric part is D in the director frame. Assume Φ,
|D|², D₃₃ and |curl u|² are integrable on (0, T] × Ω for every T > 0. If E(T) − E(0) = o(T) for kinetic
plus elastic energy E, the ceilings bound the upper limits of mean dissipation and enstrophy. Kinetic
and elastic densities are integrable for all t ≥ 0. The proof uses the mechanical energy equality with
stress −ζ n ⊗ n on each window. -/
theorem stationary (D : Body) (c : Leslie) (ζ : ℝ) (s : ℝ × Space → Strain)
    (v : ℝ → Velocity) (d : ℝ → Director) (ρ S T k q : ℝ)
    (hc : c.Admissible) (h : Kinematics D c s v (axes d)) (hf : EnergyData D v d)
    (he : Mechanical D c s v (total D v d ρ S T k q) (fun p => stress ζ ((d p.1).n p.2)))
    (hs : Tendsto (imbalance D.μ (total D v d ρ S T k q)) atTop (𝓝 0)) :
    (∀ t : ℝ, 0 ≤ t → Integrable (fun x => ∑ i, ((v t).u i).val x ^ 2) D.μ ∧
      Integrable (fun x => ((d t).jet x).energy S T k q) D.μ) ∧
    (∀ a > dissipationBound c ζ, ∀ᶠ t in atTop, mean D.μ (fun x => (s x).phi c) t < a) ∧
    (∀ b > enstrophyBound c ζ, ∀ᶠ t in atTop, mean D.μ (enstrophy v) t < b) ∧
    (∀ a, Tendsto (mean D.μ (fun x => (s x).phi c)) atTop (𝓝 a) → a ≤ dissipationBound c ζ) ∧
    (∀ b, Tendsto (mean D.μ (enstrophy v)) atTop (𝓝 b) → b ≤ enstrophyBound c ζ) := by sorry
end Active
namespace Spectral
open Nematic.Infinite
variable {D : Body} [IsFiniteMeasure D.μ] {J : Space → CoreJet} {fB : Mat → ℝ} {feq L₁ L₂ L₃ S η β : ℝ}
/-- **Theorem 2(c).** Take a symmetric traceless W¹,² tensor on an open set of finite volume. Assume
continuous coercive nonnegative bulk excess that vanishes only at uniaxial states of top gap S > 0.
Local eigenvector estimates and bounds on the leading projector P hold at positive top gap. Let L₁ > 0
and 0 < η < 1. Assume L₂ ≥ 0 and L₃ = 0, or L₂ + L₃ ≥ 0 with constant trace, periodicity, zero
integrated boundary flux for H² data or the weak integral identity. Extended excess energy is at least
(L₁/2)η²S² times the integral of |∇P|² over {gap ≥ ηS} plus a positive penalty per unit volume of
{gap < ηS}. Integrable density gives the core volume bound. The proof uses the scalar Lipschitz chain
rule, density in the constant trace and periodic cases, and Green’s formula in the flux case. -/
theorem core_volume (ho : IsOpen D.region) (chain : LipschitzChain D)
    (b : Potential fB feq S) (A : Space → Mat) (H : Space → Fin 3 → Mat)
    (hs : ∀ᵐ x ∂D.μ, (A x).transpose = A x ∧ (A x).trace = 0)
    (hw : ∀ i j, W12 D (fun x => A x i j) (fun x k => H x k i j)) :
    ∃ J : Space → CoreJet, (fun x => (J x).Q) =ᵐ[D.μ] A ∧
      (fun x => (J x).dQ) =ᵐ[D.μ] H ∧ Spectral.Field D J ∧ EigenvectorCharts D J ∧
      (∀ x, 0 < (J x).gap → (J x).Differential) ∧
      ∀ L₁ L₂ L₃ η : ℝ, 0 < L₁ → Conditions D J L₂ L₃ → η ∈ Ioo (0 : ℝ) 1 →
        let β := Core.bulkFloor fB feq orderedGap η S
        Spectral.Estimates D J fB feq L₁ L₂ L₃ S η β ∧
        (Integrable (fun x => (J x).density L₁ L₂ L₃ fB feq) D.μ →
          D.μ.real (Core.region J η S) ≤ (∫ x, (J x).density L₁ L₂ L₃ fB feq ∂D.μ) / β) := by sorry
end Spectral
namespace PassiveStress
open Stationary
def skew (G : Mat) : Mat := fun i j => (G i j - G j i) / 2
def N (s : Strain) (e : Frame) : Coord := e.O *ᵥ ![s.N1, s.N2, 0]
def H (c : Leslie) (s : Strain) (e : Frame) : Coord := e.O *ᵥ ![s.h₁ c, s.h₂ c, 0]
def material (s : Strain) (e : Frame) (G : Mat) : Coord := N s e + skew G *ᵥ e.axis
def stress (c : Leslie) (s : Strain) (e : Frame) (G : Mat) : Mat :=
  let n := e.axis
  let D := symPart G
  let d := D *ᵥ n
  (c.α₁ * (n ⬝ᵥ d)) • Matrix.vecMulVec n n +
    c.α₂ • Matrix.vecMulVec (N s e) n + c.α₃ • Matrix.vecMulVec n (N s e) +
    c.α₄ • D + c.α₅ • Matrix.vecMulVec d n + c.α₆ • Matrix.vecMulVec n d
end PassiveStress
namespace Active
open Stationary
variable {D : Body} {c : Leslie} {ζ : ℝ} {s : ℝ × Space → Strain} {v : ℝ → Velocity} {d : ℝ → Director} {ρ S T k q : ℝ}
def momentumPower (c : Leslie) (ζ : ℝ) (s : Strain) (e : Frame) (G τ : Mat) : ℝ :=
  work τ G + work (PassiveStress.stress c s e G) G + work (stress ζ e.axis) G
def directorPower (c : Leslie) (s : Strain) (e : Frame) (G τ : Mat) : ℝ :=
  -work τ G - PassiveStress.H c s e ⬝ᵥ PassiveStress.material s e G
def kineticRate (c : Leslie) (ζ : ℝ) (s : ℝ × Space → Strain) (v : ℝ → Velocity)
    (d : ℝ → Director) (τ : ℝ × Space → Mat) (p : ℝ × Space) :=
  momentumPower c ζ (s p) (axes d p) ((v p.1).grad p.2) (τ p)
def elasticRate (c : Leslie) (s : ℝ × Space → Strain) (v : ℝ → Velocity)
    (d : ℝ → Director) (τ : ℝ × Space → Mat) (p : ℝ × Space) :=
  directorPower c (s p) (axes d p) ((v p.1).grad p.2) (τ p)
structure Tested (D : Body) (c : Leslie) (ζ : ℝ) (s : ℝ × Space → Strain)
    (v : ℝ → Velocity) (d : ℝ → Director) (ρ S T k q : ℝ) (τ : ℝ × Space → Mat) : Prop where
  momentum : ∀ t > 0, Integrable (kineticRate c ζ s v d τ) (window D.μ t) ∧
    kinetic D (v t) ρ - kinetic D (v 0) ρ = ∫ p, kineticRate c ζ s v d τ p ∂window D.μ t
  transport : ∀ t > 0, Integrable (elasticRate c s v d τ) (window D.μ t) ∧
    (d t).elastic D S T k q - (d 0).elastic D S T k q =
      ∫ p, elasticRate c s v d τ p ∂window D.μ t
variable {τ : ℝ × Space → Mat}
/-- **Theorem 4(b), tested equations.** Take a bounded measurable region Ω of positive volume.
Assume Parodi’s relation and γ₁, η_M3, η_ext, η_bf > 0. At each t ≥ 0 take u in L² and require
Director.H1 for n with the supplied measure, normal and unit trace in the scalar Green tests. For
almost every t > 0 the L² velocity and L² gradient satisfy the zero-trace Green tests. The
gradient is trace-free and its symmetric part is D in the director frame. Assume Φ, |D|², D₃₃ and
|curl u|² are integrable on (0, T] × Ω for every T > 0. If E(T) − E(0) = o(T) for kinetic plus
elastic energy E, the ceilings bound the upper limits of mean dissipation and enstrophy. The proof
uses the tested momentum and elastic transport balances for active stress −ζ n ⊗ n with a common
additional stress tensor in both balances and integrable rates on each window. -/
theorem ceilings (hc : c.Admissible) (h : Kinematics D c s v (axes d))
    (hf : EnergyData D v d) (hw : Tested D c ζ s v d ρ S T k q τ)
    (hs : Tendsto (imbalance D.μ (total D v d ρ S T k q)) atTop (𝓝 0)) :
    (∀ a > dissipationBound c ζ, ∀ᶠ t in atTop, mean D.μ (fun x => (s x).phi c) t < a) ∧
    (∀ b > enstrophyBound c ζ, ∀ᶠ t in atTop, mean D.μ (enstrophy v) t < b) ∧
    (∀ a, Tendsto (mean D.μ (fun x => (s x).phi c)) atTop (𝓝 a) → a ≤ dissipationBound c ζ) ∧
    (∀ b, Tendsto (mean D.μ (enstrophy v)) atTop (𝓝 b) → b ≤ enstrophyBound c ζ) := by sorry
end Active
namespace Cylinder
open RelativeDegree
structure SmoothSphereDisk (R : ℝ) where
  (n : Plane → Coord) (smooth : ContDiff ℝ ∞ n)
  unit : ∀ p ∈ Metric.closedBall (0 : Plane) R, n p 0 ^ 2 + n p 1 ^ 2 + n p 2 ^ 2 = 1
def SmoothSphereDisk.toDiskMap {R : ℝ} (a : SmoothSphereDisk R) : DiskMap where
  n := a.n
  dx := fun p => fderiv ℝ a.n p (EuclideanSpace.single 0 1)
  dy := fun p => fderiv ℝ a.n p (EuclideanSpace.single 1 1)
  tr := a.n ∘ rim R
structure DiskH1Limit (R : ℝ) (a : ℕ → DiskMap) (u : DiskMap) : Prop where
  values : Tendsto (fun m => eLpNorm ((a m).n - u.n) 2 (area R)) atTop (𝓝 0)
  dx : Tendsto (fun m => eLpNorm ((a m).dx - u.dx) 2 (area R)) atTop (𝓝 0)
  dy : Tendsto (fun m => eLpNorm ((a m).dy - u.dy) 2 (area R)) atTop (𝓝 0)
def SmoothPairDensity : Prop := ∀ R : ℝ, 0 < R → ∀ u v : DiskMap, u.Sobolev R → v.Sobolev R →
    u.tr =ᵐ[arc] v.tr → ∃ a b : ℕ → SmoothSphereDisk R, (∀ m, (a m).toDiskMap.tr = (b m).toDiskMap.tr) ∧
      DiskH1Limit R (fun m => (a m).toDiskMap) u ∧ DiskH1Limit R (fun m => (b m).toDiskMap) v
def SmoothPairDegree : Prop := ∀ R : ℝ, 0 < R → ∀ a b : SmoothSphereDisk R, a.toDiskMap.tr = b.toDiskMap.tr →
    ∃ k : ℤ, ∀ F : Coord → ℝ, Continuous F → a.toDiskMap.pull R F - b.toDiskMap.pull R F =
        (k : ℝ) * ∫ p : Sphere.Point, F p.val.ofLp ∂Sphere.area
variable {R L z m k q c b : ℝ} {d : Director} {e : EndTrace}
structure EndDisk (R z : ℝ) (d : Director) (e : EndTrace) : Prop where
  (value : ∀ p, e.n p = d.tr (embed (z,p)))
  disk : ∀ i : Fin 3, ∃ t, H1 R (fun y => e.n y i)
    (fun y => e.g y i 0) (fun y => e.g y i 1) t
  unit : ∀ᵐ y ∂area R, e.n y 0 ^ 2 + e.n y 1 ^ 2 + e.n y 2 ^ 2 = 1
def EndCondition (R L m k q : ℝ) (d : Director) :=
  Periodic R L d ∨ ∃ lo hi, EndDisk R 0 d lo ∧ EndDisk R L d hi ∧ matchEnds R m k q lo hi
/-- For positive dimensions, (c,b) = (1,0) gives the outward radial wall and (0,1) the circular wall. -/
structure WallClass (R L m k q c b : ℝ) (d : Director) : Prop where
  (sobolev : d.H1 (body R L)) (wall : WallTrace R L 0 c b d) (extension : Extension.PhysicalA2 R L 0 c b d)
  (ends : EndCondition R L m k q d)
end Cylinder
namespace Cylinder
open RelativeDegree
structure Background : Prop where (sphereDensity : SmoothPairDensity) (degree : SmoothPairDegree)
/-- **Theorem 2(a).** Take a cylinder of radius R > 0 and length L > 0, bulk moduli s, t, k > 0 and any
saddle-splay q. Consider H¹ directors with outward radial or counterclockwise circular wall trace and a
charge-free locally H¹ extension by the wall values. Assume equal end traces or H¹ end maps with
matching calibrated fluxes for both signs. The lower bound on energy per length holds for either wall.
Radial escape attains it for radial anchoring if s ≤ t and circular escape for circular anchoring if t ≤
s. The proof uses smooth density for sphere maps on the double and the integral degree formula for two
maps smooth on their respective closed disks with equal rim values. -/
theorem escape_law (R L s t k q : ℝ) (twist : Bool) (h : Background)
    (hr : 0 < R) (hl : 0 < L) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    let c : ℝ := if twist then 0 else 1
    let b : ℝ := if twist then 1 else 0
    let m := min s t
    let A := {d | WallClass R L m k q c b d}
    let E := lineEnergy R L s t k q
    let B := 2*π*keff m k + π*(m-q)
    (∀ d ∈ A, B ≤ E d) ∧
    ((if twist then t else s) = m → IsLeast (E '' A) B ∧
      ∃ u, Escape.Physical s t k q R L twist u ∧ Escape.field twist u R ∈ A ∧
        E (Escape.field twist u R) = B ∧ IsMinOn E A (Escape.field twist u R)) := by sorry
end Cylinder
namespace SignedTilt
open Cylinder RelativeDegree
structure Admissible (R L w : ℝ) (d : Director) : Prop where
  (sobolev : d.H1 (body R L)) (wall : WallTrace R L w 1 0 d) (periodic : Periodic R L d)
  (noDefects : Extension.PhysicalA2 R L w 1 0 d)
def competitors (R L : ℝ) : Set Director := {d | ∃ w ∈ Icc (-1:ℝ) 1, Admissible R L w d}
variable {R L w s t k q W : ℝ} {d : Director}
/-- **Theorem 2(a), weak anchoring.** Take R, L, s, t, k > 0, m = min(s, t), q ∈ [0, 2m] and real W. For
periodic H¹ directors on the cylinder with constant meridional wall tilt w ∈ [−1, 1] and a charge-free
locally H¹ extension by the wall values, total energy per length is at least the cost at |w| and hence
its minimum on [0, 1]. The gap has infimum 2m − q on [0, 1). For RW < 2m − q the axial state costs
strictly less than any field with |w| < 1. The proof uses smooth density for sphere maps on the double
and the integral degree formula for two maps smooth on their respective closed disks with equal rim
values. -/
theorem signed_law (R L s t k q w W : ℝ) (h : Background)
    (hr : 0 < R) (hl : 0 < L) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hq : q ∈ Icc 0 (2*min s t)) (hw : w ∈ Icc (-1:ℝ) 1)
    (d : Director) (hd : d.H1 (body R L)) (htr : WallTrace R L w 1 0 d)
    (hp : Periodic R L d) (ha : Extension.PhysicalA2 R L w 1 0 d) :
    let E := perLength R L s t k q W d
    let m := min s t
    wallCost m k q (R*W) |w| ≤ E ∧
    (∃ u, IsLeast (wallCost m k q (R*W) '' Icc 0 1) u ∧ u ≤ E) ∧
    sInf (gap m k q '' Ico 0 1) = 2*m-q ∧
    (R*W < 2*m-q → |w| < 1 → perLength R L s t k q W vertical < E) := by sorry
/-- **Theorem 2(a), uniform competitor.** Let R, L, s, t, k > 0, m = min(s, t), q ∈ [0, 2m] and RW ≤ 2m − q.
Among periodic H¹ directors on the cylinder with constant meridional wall tilt w ∈ [−1, 1] and a
charge-free locally H¹ extension by the wall values, the upward axial state minimizes total energy per
length at πRW. Every field with |w| < 1 costs strictly more. The proof uses smooth density for sphere
maps on the double and the integral degree formula for two maps smooth on their respective closed disks
with equal rim values. -/
theorem uniform_law (h : Background) (hr : 0 < R) (hl : 0 < L)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hq : q ∈ Icc 0 (2*min s t)) (hW : R*W ≤ 2*min s t-q) :
    Admissible R L 1 vertical ∧ vertical ∈ competitors R L ∧
    IsLeast (perLength R L s t k q W '' competitors R L) (π*R*W) ∧
    IsMinOn (perLength R L s t k q W) (competitors R L) vertical ∧
    ∀ (w : ℝ) (d : Director), |w| < 1 → Admissible R L w d → π*R*W < perLength R L s t k q W d := by sorry
end SignedTilt
namespace Pair
open Tubes IdealTube
variable {p n : Space} {v : Coord} {Q : Frame} {d : Director} {s t k q α b β L R ε δ : ℝ}
/-- **Theorem 1(b), recovery.** Fix distinct sites p and n, a unit far field, positive bulk moduli s, t, k
and any saddle-splay. For any R, ε > 0 one can choose directors smooth off the pair with an L² gradient,
degrees +1 at p and −1 at n, the far value outside the tube of radius R about the segment and energy
within ε of the pair bound. In a straight core one can realize a twist-free Néel profile for s ≤ t and
two splay-free Bloch profiles of opposite handedness and equal energy for t ≤ s. Each field has
matching-layer energy less than ε in absolute value. Its angle solves the profile equation on the inner
half of the core radius. -/
theorem recovery_profiles {p n : Space} {v : Coord} (hv : UnitVec v)
    (hL : 0 < ‖p - n‖) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (R ε : ℝ) (hR : 0 < R) (he : 0 < ε) :
    ∃ Q : Frame, ‖p - n‖ • (WithLp.toLp 2 Q.axis : Space) + n = p ∧
    ∃ δ w : ℝ, 0 < δ ∧ δ < R ∧ 2*δ < ‖p - n‖ ∧ 0 < w ∧ w < R ∧
      let approx := fun d : Director =>
        Competitor p n v d ∧ Index d.n p 1 ∧ Index d.n n (-1) ∧
        (¬ ContinuousAt d.n n ∧ ¬ ContinuousAt d.n p) ∧
        (∀ x, R ≤ Metric.infDist x (segment ℝ n p) → d.n x = v) ∧
        Integrable (fun x => (d.jet x).energy s t k q) ∧
        |Global.energy d s t k q - 4*π*keff (min s t) k*‖p - n‖| < ε ∧
        |∫ x in {x | w ≤ Metric.infDist x (segment ℝ n p)}, (d.jet x).energy s t k q| < ε
      let core := fun F : Space → ℝ → ℝ → Prop =>
        ∀ z ∈ Icc δ (‖p - n‖ - δ), ∀ r ∈ Icc 0 w, ∀ φ : ℝ,
          F (chart Q n (WithLp.toLp 2 ![r*Real.cos φ, r*Real.sin φ, z])) r φ
      let u := fun φ a : ℝ =>
        Q.O *ᵥ ![Real.sin a * Real.cos φ, Real.sin a * Real.sin φ, Real.cos a]
      let angle := fun θ rate : ℝ → ℝ =>
        ContDiff ℝ ∞ θ ∧ θ 0 = π ∧ θ w = 0 ∧ (∃ r ∈ Ioo 0 (w/2), θ r = π/2) ∧
        ∀ r ∈ Ioo 0 (w/2), r * deriv θ r = -rate (θ r)
      (s ≤ t → ∃ (d : Director) (θ : ℝ → ℝ), approx d ∧
        angle θ (fun a => √s * Real.sin a / √(s * Real.cos a ^ 2 + k * Real.sin a ^ 2)) ∧
        core fun x r φ => d.n x = u φ (θ r) ∧ twist d.n x = 0) ∧
      (t ≤ s → ∃ (a b : Director) (θ : ℝ → ℝ), approx a ∧ approx b ∧
        angle θ (fun c => Real.sin c * √(Real.cos c ^ 2 + (k/t) * Real.sin c ^ 2)) ∧
        a.n ≠ b.n ∧ Global.energy a s t k q = Global.energy b s t k q ∧
        (∀ x, (a.jet x).energy s t k q = (b.jet x).energy s t k q) ∧
        core fun x r φ => a.n x = u (φ + π/2) (θ r) ∧ b.n x = u (φ - π/2) (θ r) ∧
          splay a.n x = 0 ∧ splay b.n x = 0 ∧ twist a.n x = -twist b.n x) := by sorry
end Pair
/-- **Theorem 1, two quadratic blocks.** For positive splay, twist and bend moduli the excess is nonnegative
for all six gradient entries exactly under the Schur conditions in Step 1.2. The factor v stands for the
sine of the angle to the axis. -/
theorem schur_criterion (s t k p r v : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ a d x b c y : ℝ, 0 ≤ (s/2)*(a+d)^2 + (t/2)*(c-b)^2 + (k/2)*(x^2+y^2) -
        p*(a*d-b*c) + (1/2)*v*r*(d*x-b*y)) ↔
    0 ≤ p ∧ p ≤ 2 * min s t ∧ v^2*r^2 ≤ (4*k/min s t)*p*(2*min s t-p) := by sorry
namespace Stationary
def RegularWallAt (wall : Set Space) (x : Space) (ν : Coord) : Prop := ν ≠ 0 ∧ ∀ v : Space, ν ⬝ᵥ v.ofLp = 0 →
    ∃ γ : ℝ → Space, γ 0 = x ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, γ t ∈ wall
/-- **Theorem 4(b), strain at the wall.** At a regular point of a no-slip wall where the normal is
perpendicular to the vertical director, a velocity differentiable there has zero axial strain.
Regularity here means that each tangent vector is the velocity of a curve in the wall. -/
theorem wall_strain {wall : Set Space} {x : Space} {ν n : Coord}
    (hwall : RegularWallAt wall x ν) (hν : ν 2 = 0) (hn : n = axial 1)
    (u : Space → Coord) (hu : DifferentiableAt ℝ u x) (hzero : ∀ y ∈ wall, u y = 0) :
    n ⬝ᵥ ((symPart (IdealTube.gradient u x)) *ᵥ n) = 0 := by sorry
end Stationary
namespace Cylinder
open RelativeDegree
/-- **Theorem 2(a), continuity at the wall.** An H¹ director on a cylinder of positive radius and length
that is continuous up to the lateral wall and has the specified wall trace satisfies the no-charge
condition after extension by that trace. -/
theorem automatic_A2 {R L w c s : ℝ} {d : Director} (hr : 0 < R) (hl : 0 < L) (hd : d.H1 (body R L))
    (ht : WallTrace R L w c s d) (hn : ContinuousOn d.n (Extension.withWall R L)) :
    Extension.PhysicalA2 R L w c s d := by sorry
end Cylinder
open scoped RealInnerProductSpace
namespace Sphere
variable {ι : Type*} [Fintype ι]
def pairingCost (x y : ι → Space) (c : Space → ℝ) (σ : Equiv.Perm ι) : ℝ := ∑ i, c (y (σ i) - x i)
def pairingLength (x y : ι → Space) : ℝ := ⨅ σ : Equiv.Perm ι, pairingCost x y (fun v => ‖v‖) σ
def pairingCharges (x y : ι → Space) : Charges where
  size := Fintype.card (ι ⊕ ι)
  a := Sum.elim x y ∘ (Fintype.equivFin (ι ⊕ ι)).symm
  d := Sum.elim (fun _ => 1) (fun _ => -1) ∘ (Fintype.equivFin (ι ⊕ ι)).symm
def pairingMin (x y : ι → Space) (m k : ℝ) (p : Point) : ℝ :=
  ⨅ σ : Equiv.Perm ι, pairingCost x y (gamma m k p) σ
/-- **A common optimal matching.** For two equally long finite lists of unit charges of opposite signs and
positive m and k, the integral of the minimum cost equals 4π times the effective constant times the dual
length exactly when a single matching is optimal almost everywhere. Sites may repeat or coincide even
for opposite signs. -/
theorem integral_pairingMin_eq_dual_iff (x y : ι → Space) (m k : ℝ) (_hm : 0 < m) (_hk : 0 < k) :
    (∫ p, pairingMin x y m k p ∂area) = 4 * π * keff m k * (pairingCharges x y).length ↔
    ∃ σ : Equiv.Perm ι, ∀ᵐ p ∂area, pairingMin x y m k p = pairingCost x y (gamma m k p) σ := by sorry
namespace Rectangle
def pos (o u v : Space) : Bool → Space
  | false => o
  | true => o + u + v
def neg (o u v : Space) : Bool → Space
  | false => o + u
  | true => o + v
variable (o u v : Space)
/-- **Rectangular charge configurations.** For alternating unit charges on a rectangle of side lengths a ≥ b
> 0 and m, k > 0, minimizing before integration gives the full integrated matching cost exactly when k/m
and m/k are both at least (b/a)². -/
theorem integral_eq_iff_ratios {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hv : 0 < ‖v‖) (hle : ‖v‖ ≤ ‖u‖) (huv : ⟪u, v⟫ = 0) :
    (∫ p, pairingMin (pos o u v) (neg o u v) m k p ∂area) =
      4 * π * keff m k * pairingLength (pos o u v) (neg o u v) ↔
    (‖v‖ / ‖u‖) ^ 2 ≤ k / m ∧ (‖v‖ / ‖u‖) ^ 2 ≤ m / k := by sorry
end Rectangle
end Sphere
end Nematic
namespace Nematic
namespace Sharpness
variable {D : Body}
/-- **Theorem 3(a).** On a bounded connected Lipschitz domain with finite boundary area and
outward unit normal satisfying the C¹ divergence formula, take H¹ directors with six
square-integrable adapted gradient entries, s, t, k, W > 0 and 0 < q < 2 min(s, t). Write h = χₐH²
and set p = min(2s − q, 2t − q, q, k). For h < min(s, t, k) λ_D only the uniform upward director
minimizes under strong anchoring. For h < p λ_R(W/p) exactly the two uniform axial directors
minimize under weak anchoring. In each case the minimum is zero. The proof uses the C¹ Gauss
divergence formula. -/
theorem direct_minimizers (hD : Genuine D) (s t k q W h : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hq : 0 < q) (hqt : q < 2*min s t) (hW : 0 < W) :
    (h < kmin s t k * dirichletLambda D.region D.ν → IsLeast (fieldValues D (strongClass D) s t k q 0 h) 0 ∧
      ∀ d ∈ strongClass D, d.total D s t k q 0 h = 0 ↔ d.uniform D 1) ∧
    (h < kpw s t k q * robinLambda D.region D.ν (W/kpw s t k q) →
      IsLeast (fieldValues D (weakClass D) s t k q W h) 0 ∧
      (∃ d ∈ weakClass D, d.uniform D 1) ∧ (∃ d ∈ weakClass D, d.uniform D (-1)) ∧
      ∀ d ∈ weakClass D, d.total D s t k q W h = 0 ↔ d.uniform D 1 ∨ d.uniform D (-1)) := by sorry
/-- **Theorem 3(a), equal-constant sharpness.** On a bounded connected Lipschitz domain with
surface area measure and outward unit normal, set all four elastic constants to K > 0 and take W >
0. The infimum of h = χₐH² ≥ 0 for which an H¹ director with six square-integrable adapted
gradient entries has negative energy is K λ_D for strong anchoring and K λ_R(W/K) for weak
anchoring. The proof uses the C¹ Gauss divergence formula and the scalar trigonometric chain rule
with traces. -/
theorem direct_onsets (hD : Genuine D) (hc : Published.Chain D) {K W : ℝ} (hk : 0 < K) (hW : 0 < W) :
    onset D (strongClass D) K 0 = K * dirichletLambda D.region D.ν ∧
    onset D (weakClass D) K W = K * robinLambda D.region D.ν (W/K) := by sorry
end Sharpness
namespace Hedgehog
open Sharpness Colloid
/-- **Radial hedgehog in a ball.** Take an origin-centered ball of positive radius with its finite area and
outward unit normal satisfying Gauss’ formula. Among H¹ directors with outward radial trace, the radial
hedgehog minimizes the energy when splay costs at most twist, with positive bulk moduli and arbitrary
saddle-splay. -/
theorem radial_minimum {D : Body} {R : ℝ} (hD : Genuine D)
    (hr : 0 < R) (hB : D.region = Metric.ball (0 : Space) R)
    (s t k q : ℝ) (hs : 0 < s) (hk : 0 < k) (hst : s ≤ t) :
    let A := {d : Director | d.H1 D ∧ ∀ᵐ x ∂D.σ, d.tr x = hedgehog x}
    let E := fun d : Director => d.elastic D s t k q
    let B := (2*s-q) * (3 * D.μ.real univ / R^2)
    IsLeast (E '' A) B ∧ ∃ d ∈ A, (∀ x : Space, x ≠ 0 → d.n x = hedgehog x) ∧
      E d = B ∧ IsMinOn E A d := by sorry
end Hedgehog
open scoped Interval
namespace Sharpness
namespace Slab
def SmoothUnit (n : ℝ → Coord) : Prop := ContDiff ℝ ∞ n ∧ ∀ z, n z 0 ^ 2 + n z 1 ^ 2 + n z 2 ^ 2 = 1
def Clamped (d : ℝ) (n : ℝ → Coord) : Prop := n 0 = ![0, 0, 1] ∧ n d = ![0, 0, 1]
def elastic (d : ℝ) (n : ℝ → Coord) : ℝ :=
  ∫ z in (0:ℝ)..d, (deriv n z 0)^2 + (deriv n z 1)^2 + (deriv n z 2)^2
def wall (d : ℝ) (n : ℝ → Coord) : ℝ := (1 - n 0 2 ^ 2) + (1 - n d 2 ^ 2)
def excess (d K W h : ℝ) (n : ℝ → Coord) : ℝ :=
  (K * elastic d n + W * wall d n - h * mass d (fun z => n z 0)) / 2
variable {d k K W h α t : ℝ} {n : ℝ → Coord}
/-- **Theorem 3(a), transverse director fields.** For plate spacing d > 0, equal moduli K > 0 and anchoring
W > 0, a smooth transverse unit director has negative excess per area for some profile precisely when h
= χₐH² exceeds the threshold. With vertical clamping it is Kπ²/d². With two weak plates it is 4Kα²/d²
for α tan α = Wd/(2K) and 0 < α < π/2. -/
theorem slab_field_thresholds (hd : 0 < d) (hK : 0 < K) (hw : 0 < W) :
    ∃ α ∈ Ioo 0 (π/2), α * Real.tan α = W*d/(2*K) ∧ ∀ h : ℝ,
      ((∃ n : ℝ → Coord, SmoothUnit n ∧ Clamped d n ∧ excess d K 0 h n < 0) ↔ K * π^2 / d^2 < h) ∧
      ((∃ n : ℝ → Coord, SmoothUnit n ∧ excess d K W h n < 0) ↔ K * (4*α^2) / d^2 < h) := by sorry
end Slab
end Sharpness
end Nematic
