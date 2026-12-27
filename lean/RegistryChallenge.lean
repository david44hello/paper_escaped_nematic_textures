-- Copyright (C) Dave Goel 2026--now. See LICENSE.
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
/-- In a frame with third axis n, the first two rows of the gradient are (a,b,−x) and (c,d,−y). -/
structure Jet where (a b c d x y : ℝ)
def Jet.det (j : Jet) := j.a*j.d - j.b*j.c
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
structure Body where (region : Set Space) (σ : Measure Space) (ν : Space → Coord)
def Body.μ (D : Body) := volume.restrict D.region
structure Scalar where (val : Space → ℝ) (g : Space → Coord) (tr : Space → ℝ)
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
def speed (m b : ℝ) (twist : Bool) (u : ℝ) :=
  (1-u^2) * (if twist then weightW m b u / m else m / weightW m b u)
open scoped Pointwise RealInnerProductSpace
namespace Sphere
abbrev Point := Metric.sphere (0 : Space) 1
abbrev area : Measure Point := (volume : Measure Space).toSphere
end Sphere
end Nematic
namespace Nematic
namespace Cylinder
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
open Matrix
namespace Colloid
def topVector (n : Coord) (M : Mat) : Coord :=
  ![n ⬝ᵥ (Mᵀ 1 ⨯₃ Mᵀ 2), n ⬝ᵥ (Mᵀ 2 ⨯₃ Mᵀ 0), n ⬝ᵥ (Mᵀ 0 ⨯₃ Mᵀ 1)]
end Colloid
end Nematic
namespace Nematic
namespace RelativeDegree
open Cylinder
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
end Cylinder
namespace Global
def energy (d : Director) (s t k q : ℝ) := ∫ x, (d.jet x).energy s t k q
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
namespace IdealTube
open Tubes
def gradient (n : Space → Coord) (x : Space) : Mat :=
  Matrix.of fun i l => fderiv ℝ (fun y => n y i) x (EuclideanSpace.single l 1)
def splay (n : Space → Coord) (x : Space) : ℝ := (gradient n x).trace
def axialCurl (v : Coord) (G : Mat) := v 0 * (G 2 1 - G 1 2) + v 1 * (G 0 2 - G 2 0) + v 2 * (G 1 0 - G 0 1)
def twist (n : Space → Coord) (x : Space) : ℝ := axialCurl (n x) (gradient n x)
end IdealTube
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
open Cylinder RelativeDegree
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
def PhysicalA2 (R L w c s : ℝ) (d : Director) : Prop := ∃ u G, WeakGradient (slab L) u G ∧
    u =ᵐ[volume.restrict (slab L)] value R w c s d ∧ DivFree L u G
end Extension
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
end Nematic
