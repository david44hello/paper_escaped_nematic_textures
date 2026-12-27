-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.RelativeDegreeData
public import Nematic.Capillary

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder

open RelativeDegree

def scalarPeriodic (R L : ℝ) (a : Scalar) : Prop :=
  ∀ᵐ y ∂area R, a.tr (embed (0,y)) = a.tr (embed (L,y))

def scalarWall (R L : ℝ) (a : Scalar) (t : RelativeDegree.Circle → ℝ) : Prop :=
  ∀ᵐ z ∂dz L, ∀ᵐ p ∂arc, a.tr (wallPoint R z p) = t p

def compose (a : Scalar) (F f : ℝ → ℝ) : Scalar :=
  ⟨fun x => F (a.val x), fun x i => f (a.val x) * a.g x i, fun x => F (a.tr x)⟩

def ChainTrace (D : Body) :=
  ∀ a : Scalar, a.H1 D → (∀ᵐ x ∂D.μ, a.val x ∈ Icc (-1:ℝ) 1) →
    (∀ᵐ x ∂D.σ, a.tr x ∈ Icc (-1:ℝ) 1) →
    ∀ F f, Chain F f → (compose a F f).H1 D

def minor (i : Fin 3) (a b : Scalar) (x : Space) :=
  a.g x 2 * b.g x i - a.g x i * b.g x 2

/-- Weak equality of mixed partials on the periodic cylinder, tested against
a scalar with constant lateral trace. Both arguments are arbitrary scalars. -/
def PeriodicIBP (R L : ℝ) :=
  ∀ a b : Scalar, a.H1 (body R L) → b.H1 (body R L) →
    scalarPeriodic R L a → scalarPeriodic R L b →
    (∃ c, scalarWall R L a (fun _ => c)) →
    ∀ i : Fin 3, i ≠ 2 → (∫ x, minor i a b x ∂cyl R L) = 0

variable {R L w c s : ℝ} {d : Director}

theorem minor_integrable {a b : Scalar} (ha : a.H1 (body R L)) (hb : b.H1 (body R L))
    (hv : (body R L).μ = cyl R L) (i : Fin 3) :
    Integrable (minor i a b) (cyl R L) := by
  rw [← hv]
  exact (memLp_one_iff_integrable.mp ((ha.2.2.1 2).mul (hb.2.2.1 i))).sub
    (memLp_one_iff_integrable.mp ((ha.2.2.1 i).mul (hb.2.2.1 2)))

def tiltScalar (d : Director) (F f : ℝ → ℝ) := compose (d.component 2) F f

theorem tiltScalar_h1 (hd : d.H1 (body R L)) (hc : ChainTrace (body R L))
    {F f : ℝ → ℝ} (hf : Chain F f) : (tiltScalar d F f).H1 (body R L) := by
  apply hc _ (hd.1 2) _ _ _ _ hf
  · filter_upwards with x
    have h := height_range d x
    rw [vertical_u] at h
    exact h
  · filter_upwards [hd.2] with x hx
    change d.tr x 2 ∈ Icc (-1:ℝ) 1
    constructor <;> nlinarith [sq_nonneg (d.tr x 0), sq_nonneg (d.tr x 1)]

theorem tiltScalar_wall (hw : WallTrace R L w c s d) (F f : ℝ → ℝ) :
    scalarWall R L (tiltScalar d F f) (fun _ => F w) := by
  filter_upwards [hw] with z hz
  filter_upwards [hz] with p hp
  change F (d.tr _ 2) = F w
  rw [hp]
  rfl

theorem minors_split (d : Director) (F f : ℝ → ℝ) :
    sumMinors d f = (fun x => minor 0 (tiltScalar d F f) (d.component 0) x +
      minor 1 (tiltScalar d F f) (d.component 1) x) := by
  ext x
  unfold sumMinors minor tiltScalar compose Director.component mixed
  dsimp only
  ring

theorem periodic_green (hd : d.H1 (body R L)) (hv : (body R L).μ = cyl R L)
    (hp : Periodic R L d) (hw : WallTrace R L w c s d)
    (hc : ChainTrace (body R L)) (hg : PeriodicIBP R L) : PeriodicGreen R L d := by
  intro F f hf
  have ha := tiltScalar_h1 hd hc hf
  have hp' (i : Fin 3) : scalarPeriodic R L (d.component i) := by
    filter_upwards [hp] with y hy
    exact congrFun hy i
  have hp0 : scalarPeriodic R L (tiltScalar d F f) := by
    filter_upwards [hp] with y hy
    exact congrArg F (congrFun hy 2)
  have h (i : Fin 3) := hg _ _ ha (hd.1 i) hp0 (hp' i) ⟨F w, tiltScalar_wall hw F f⟩ i
  have hi (i : Fin 3) := minor_integrable ha (hd.1 i) hv i
  rw [minors_split d F f]
  refine ⟨(hi 0).add (hi 1), ?_⟩
  rw [integral_add (hi 0) (hi 1), h 0 (by decide), h 1 (by decide), add_zero]

end Cylinder

end Nematic
