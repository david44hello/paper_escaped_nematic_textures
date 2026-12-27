-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Periodic
public import Nematic.RelativeDegree

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder
open RelativeDegree

/-- End values and their in-plane derivatives. The rim trace agrees with
the fixed lateral data. The representatives on the end are those of d.tr. -/
structure Face (R z : ℝ) (d : Director) (b : RelativeDegree.Circle → Coord)
    (t : EndTrace) : Prop where
  value : ∀ y, t.n y = d.tr (embed (z,y))
  disk : ∀ i : Fin 3, H1 R (fun y => t.n y i) (fun y => t.g y i 0) (fun y => t.g y i 1)
    (fun p => b p i)
  unit : ∀ᵐ y ∂area R, t.n y 0 ^ 2 + t.n y 1 ^ 2 + t.n y 2 ^ 2 = 1

/-- Scalar integration by parts on a cylinder. The z-independent lateral
trace of b removes the lateral term in the mixed minor. -/
def CapIBP (R L : ℝ) :=
  ∀ a b : Scalar, a.H1 (body R L) → b.H1 (body R L) →
    ∀ rimVal, scalarWall R L b rimVal →
    ∀ g h : Plane → Coord,
    H1 R (fun y => b.tr (embed (0,y))) (fun y => g y 0) (fun y => g y 1) rimVal →
    H1 R (fun y => b.tr (embed (L,y))) (fun y => h y 0) (fun y => h y 1) rimVal →
    ∀ i : Fin 3, i ≠ 2 →
    Integrable (fun y => a.tr (embed (L,y)) * h y i) (area R) ∧
    Integrable (fun y => a.tr (embed (0,y)) * g y i) (area R) ∧
    (∫ x, minor i a b x ∂cyl R L) =
      (∫ y, a.tr (embed (L,y)) * h y i ∂area R) - (∫ y, a.tr (embed (0,y)) * g y i ∂area R)

/-- Green's formula on a disk for the scalar product P(u)v.
The normal component is indexed by the direction of differentiation. -/
def DiskIBP (R : ℝ) :=
  ∀ (u v : Plane → ℝ) (du dv : Plane → Coord) (a b : RelativeDegree.Circle → ℝ),
    H1 R u (fun y => du y 0) (fun y => du y 1) a →
    H1 R v (fun y => dv y 0) (fun y => dv y 1) b →
    (∀ᵐ y ∂area R, u y ∈ Icc (-1:ℝ) 1) → (∀ᵐ p ∂arc, a p ∈ Icc (-1:ℝ) 1) →
    ∀ P h, Chain P h → ∀ i : Fin 2,
    Integrable (fun y => P (u y) * dv y i.castSucc + h (u y)*v y*du y i.castSucc) (area R) ∧
    (∫ y, P (u y) * dv y i.castSucc + h (u y)*v y*du y i.castSucc ∂area R) =
      R * ∫ p, P (a p)*b p*(p.val i) ∂arc

variable {R L z w c s : ℝ} {d : Director} {lo hi : EndTrace}

theorem end_planar (g : DiskIBP R) {e : EndTrace} (he : Face R z d (latitude w c s) e)
    (hw : w ∈ Icc (-1:ℝ) 1) {P h : ℝ → ℝ} (hp : Chain P h) :
    Integrable (e.product P h) (area R) ∧
    (∫ y, e.product P h y ∂area R) =
    (R * ∫ p : RelativeDegree.Circle, P w*latitude w c s p 0*p.val 0 ∂arc) +
    (R * ∫ p : RelativeDegree.Circle, P w*latitude w c s p 1*p.val 1 ∂arc) := by
  have hu : ∀ᵐ y ∂area R, e.n y 2 ∈ Icc (-1:ℝ) 1 := by
    filter_upwards [he.unit] with y hy
    constructor <;> nlinarith [sq_nonneg (e.n y 0), sq_nonneg (e.n y 1)]
  have row (i : Fin 2) := g _ _ (fun y => e.g y 2) (fun y => e.g y i.castSucc) _ _
    (he.disk 2) (he.disk i.castSucc) hu (Eventually.of_forall (fun _ => hw)) P h hp i
  let V := fun (i : Fin 3) (y : Plane) =>
    P (e.n y 2)*e.g y i i + h (e.n y 2)*e.n y i*e.g y 2 i
  have h0 : Integrable (V 0) (area R) := (row 0).1
  have h1 : Integrable (V 1) (area R) := (row 1).1
  have h2 : e.product P h = fun y => V 0 y + V 1 y := by
    ext y
    unfold EndTrace.product EndTrace.div EndTrace.normal V
    ring
  rw [h2, integral_add h0 h1]
  exact ⟨h0.add h1, congrArg₂ (· + ·) (row 0).2 (row 1).2⟩

theorem end_green (hd : d.H1 (body R L)) (hw : WallTrace R L w c s d)
    (hw' : w ∈ Icc (-1:ℝ) 1) (hla : Face R 0 d (latitude w c s) lo)
    (hha : Face R L d (latitude w c s) hi) (hc : ChainTrace (body R L))
    (hg : CapIBP R L) (hp : DiskIBP R) : EndGreen R L d lo hi := by
  constructor
  · intro F f hf
    have ha := tiltScalar_h1 hd hc hf
    have htr (i : Fin 3) :
        scalarWall R L (d.component i) (fun p => latitude w c s p i) := by
      filter_upwards [hw] with z hz
      filter_upwards [hz] with p hy
      exact congrFun hy i
    have row (i : Fin 3) (hne : i ≠ 2) := hg _ _ ha (hd.1 i) _ (htr i)
      (fun y => lo.g y i) (fun y => hi.g y i)
      (by simpa only [hla.value, Director.component] using hla.disk i)
      (by simpa only [hha.value, Director.component] using hha.disk i) i hne
    let B := fun (t : EndTrace) (i : Fin 3) (y : Plane) => F (t.n y 2) * t.g y i i
    have eq (t : EndTrace) : t.boundary F = fun y => B t 0 y + B t 1 y := by
      funext y
      exact mul_add _ _ _
    have hi0 : Integrable (B hi 0) (area R) := by
      simp only [B, hha.value]
      exact (row 0 (by decide)).1
    have hi1 : Integrable (B hi 1) (area R) := by
      simp only [B, hha.value]
      exact (row 1 (by decide)).1
    have lo0 : Integrable (B lo 0) (area R) := by
      simp only [B, hla.value]
      exact (row 0 (by decide)).2.1
    have lo1 : Integrable (B lo 1) (area R) := by
      simp only [B, hla.value]
      exact (row 1 (by decide)).2.1
    have hn (i : Fin 3) := minor_integrable ha (hd.1 i) (body_volume R L) i
    rw [minors_split d F f, eq hi, eq lo]
    refine ⟨(hn 0).add (hn 1), hi0.add hi1, lo0.add lo1, ?_⟩
    rw [integral_add (hn 0) (hn 1), integral_add hi0 hi1, integral_add lo0 lo1,
      (row 0 (by decide)).2.2, (row 1 (by decide)).2.2]
    simp only [B, hha.value, hla.value, tiltScalar, compose, Director.component]
    ring
  · intro P h hP
    have a := end_planar hp hla hw' hP
    have b := end_planar hp hha hw' hP
    exact ⟨b.1,a.1,b.2.trans a.2.symm⟩

end Cylinder

end Nematic
