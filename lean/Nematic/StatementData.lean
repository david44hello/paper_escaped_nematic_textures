-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.TietzeExtension
public import Nematic.FK.HubbardCoexistence.Defs.All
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
structure Jet where (a b c d x y : ℝ)
def Jet.det (j : Jet) := j.a*j.d - j.b*j.c
def Jet.dx (j : Jet) := j.d*j.x - j.b*j.y
def Jet.dy (j : Jet) := j.a*j.y - j.c*j.x
def Jet.mass (j : Jet) := Real.sqrt (j.dx^2 + j.dy^2 + j.det^2)
def Jet.grad (j : Jet) := j.a^2+j.b^2+j.c^2+j.d^2+j.x^2+j.y^2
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
end Divergence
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
end PhysicalScale
namespace Stationary
def mbba : Leslie := ⟨-18.1,-110.4,-1.1,82.6,77.9,-33.6⟩
def fiveCB : Leslie := ⟨-6.0,-81.2,-3.6,65.2,64.0,-20.8⟩
def illustrative : Leslie := ⟨-10.0,-70.0,3.0,60.0,55.0,-12.0⟩
def gain (c : Leslie) (ζ : ℝ) := (ζ^2/(3*c.least^2)) / enstrophyBound c ζ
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
end Slab
end Sharpness
end Nematic
namespace Nematic
namespace Sharpness
def negativeFields (D : Body) (A : Set Director) (K W : ℝ) : Set ℝ :=
  {h | 0 ≤ h ∧ ∃ d ∈ A, d.total D K K K K W h < 0}
def onset (D : Body) (A : Set Director) (K W : ℝ) : ℝ := sInf (negativeFields D A K W)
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
variable {P : Surface} {d : Director} {deg : Degree} {A : Finset Space} {charge : Space → ℤ} {c a : Space} {R D s t k : ℝ}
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
end SurfaceTrace
open scoped RealInnerProductSpace
namespace Sphere
def square : Charges := ⟨4, ![0, axis 0 + axis 1, axis 0, axis 1], ![1, 1, -1, -1]⟩
end Sphere
end Nematic
namespace Nematic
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
variable {D : Body} {c : Leslie} {s : ℝ × Space → Strain} {E : ℝ → ℝ} {v : ℝ → Velocity} {Q : ℝ × Space → Frame}
def kinetic (D : Body) (v : Velocity) (ρ : ℝ) := ρ/2 * ∫ x, ∑ i, ((v.u i).val x)^2 ∂D.μ
def total (D : Body) (v : ℝ → Velocity) (d : ℝ → Director) (ρ S T k q t : ℝ) :=
  kinetic D (v t) ρ + (d t).elastic D S T k q
def axes (d : ℝ → Director) (p : ℝ × Space) := (d p.1).frame p.2
structure EnergyData (D : Body) (v : ℝ → Velocity) (d : ℝ → Director) : Prop where
  velocity : ∀ t : ℝ, 0 ≤ t → ∀ i, MemLp ((v t).u i).val 2 D.μ
  (director : ∀ t : ℝ, 0 ≤ t → (d t).H1 D)
end Active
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
structure WallClass (R L m k q c b : ℝ) (d : Director) : Prop where
  (sobolev : d.H1 (body R L)) (wall : WallTrace R L 0 c b d) (extension : Extension.PhysicalA2 R L 0 c b d)
  (ends : EndCondition R L m k q d)
end Cylinder
namespace Cylinder
open RelativeDegree
structure Background : Prop where (sphereDensity : SmoothPairDensity) (degree : SmoothPairDegree)
end Cylinder
namespace SignedTilt
open Cylinder RelativeDegree
structure Admissible (R L w : ℝ) (d : Director) : Prop where
  (sobolev : d.H1 (body R L)) (wall : WallTrace R L w 1 0 d) (periodic : Periodic R L d)
  (noDefects : Extension.PhysicalA2 R L w 1 0 d)
def competitors (R L : ℝ) : Set Director := {d | ∃ w ∈ Icc (-1:ℝ) 1, Admissible R L w d}
end SignedTilt
namespace Stationary
def RegularWallAt (wall : Set Space) (x : Space) (ν : Coord) : Prop := ν ≠ 0 ∧ ∀ v : Space, ν ⬝ᵥ v.ofLp = 0 →
    ∃ γ : ℝ → Space, γ 0 = x ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, γ t ∈ wall
end Stationary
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
namespace Rectangle
def pos (o u v : Space) : Bool → Space
  | false => o
  | true => o + u + v
def neg (o u v : Space) : Bool → Space
  | false => o + u
  | true => o + v
end Rectangle
end Sphere
end Nematic
namespace Nematic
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
end Slab
end Sharpness
end Nematic
