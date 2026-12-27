-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.RawMap
public import Nematic.CapillaryLaw

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix ContDiff

namespace Nematic.RawMap

open Cylinder
open Tubes (UnitVec)

/-! The cylinder calculus assumes the scalar chain rule on [-1,1].
Use it on the components separately, testing only inside the body.
This avoids adding a chain rule for vector arguments to the capillary law. -/

variable {n : Space → Coord} {G : Space → Mat} {tr : Space → Coord} {D : Body}

private def primitive (u : ℝ) := u ^ 2 / 2 - 1/6

private theorem primitive_chain : Chain primitive id := by
  refine ⟨continuousOn_id, fun u _ => ?_⟩
  convert (((hasDerivAt_id' u).pow 2).div_const 2).sub_const (1/6) using 1
  · rfl
  · norm_num

private theorem sum_primitive {v : Coord} (hv : UnitVec v) :
    ∑ i, primitive (v i) = 0 := by
  simp only [Fin.sum_univ_three, primitive]
  unfold UnitVec at hv
  linarith

private theorem sum_gradient_zero (ho : IsOpen D.region) (hb : ∀ᵐ x ∂D.σ, x ∉ D.region)
    {f : Fin 3 → Scalar} (hf : ∀ i, (f i).H1 D)
    (hv : ∀ᵐ x ∂D.μ, ∑ i, (f i).val x = 0) (j : Fin 3) :
    ∀ᵐ x ∂D.μ, ∑ i, (f i).g x j = 0 := by
  let : IsLocallyFiniteMeasure D.μ := by unfold Body.μ; infer_instance
  have hg : MemLp (fun x => ∑ i, (f i).g x j) 2 D.μ :=
    memLp_finsetSum _ fun i _ => (hf i).2.2.1 j
  suffices hz : ∀ᵐ x ∂D.μ, x ∈ D.region → ∑ i, (f i).g x j = 0 by
    filter_upwards [hz, ae_restrict_mem ho.measurableSet] with x hx hm
    exact hx hm
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hg.locallyIntegrable (by norm_num)).locallyIntegrableOn _)
  intro φ hφ hs ht
  let e : Space := EuclideanSpace.single j 1
  have hδ : MemLp (fun x => fderiv ℝ φ x e) 2 D.μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ e)
  have hp : MemLp φ 2 D.μ := hφ.continuous.memLp_of_hasCompactSupport hs
  let test (i : Fin 3) (x : Space) :=
    (f i).val x * fderiv ℝ φ x e + (f i).g x j * φ x
  have hi (i : Fin 3) : Integrable (test i) D.μ :=
    ((hf i).1.integrable_mul hδ).add (((hf i).2.2.1 j).integrable_mul hp)
  refine (integral_congr_ae ?_).trans
    ((integral_finsetSum Finset.univ (fun i _ => hi i)).trans ?_)
  · filter_upwards [hv] with x hx
    simp only [test, smul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_mul, hx,
      zero_mul, zero_add, mul_comm (φ x)]
  · refine Finset.sum_eq_zero fun i _ => ((hf i).2.2.2 φ hφ hs j).trans ?_
    apply integral_eq_zero_of_ae
    filter_upwards [hb] with x hx
    simp [image_eq_zero_of_notMem_tsupport (mt (@ht x) hx)]

/-- On an open body with surface measure outside the interior, the
componentwise C¹ chain rule suffices. The three primitives sum to zero
on the sphere and their derivatives are the three coordinates. -/
theorem H1.tangent_of_scalar_chain (h : H1 D n G tr) (hc : ChainTrace D)
    (ho : IsOpen D.region) (hb : ∀ᵐ x ∂D.σ, x ∉ D.region)
    (hn : ∀ᵐ x ∂D.μ, UnitVec (n x)) : ∀ᵐ x ∂D.μ, n x ᵥ* G x = 0 := by
  let f := fun i => compose (component n G tr i) primitive id
  have hf (i : Fin 3) : (f i).H1 D :=
    hc _ (h.components i) (hn.mono fun _ hx => abs_le.mp (Pullback.component_le hx i))
      (h.trace.mono fun _ hx => abs_le.mp (Pullback.component_le hx i)) _ _ primitive_chain
  have hz := sum_gradient_zero ho hb hf (hn.mono fun _ hx => sum_primitive hx)
  exact (ae_all_iff.mpr hz).mono fun _ hx => funext hx

open RelativeDegree (body arc wallPoint latitude WallTrace)

variable {R L w c b : ℝ}

/-- Use just the scalar chain input already in `Cylinder.Calculus`. -/
theorem H1.regularField (h : H1 (body R L) n G tr) (hr : 0 < R)
    (hc : ChainTrace (body R L)) (hn : ∀ᵐ x ∂(body R L).μ, UnitVec (n x)) :
    ∃ d : Director, d.n =ᵐ[(body R L).μ] n ∧ d.tr = tr ∧ d.G =ᵐ[(body R L).μ] G ∧
      RegularField R L d := by
  have ht := h.tangent_of_scalar_chain hc (Extension.body_open R L)
    (Extension.boundary_off_body hr L) hn
  obtain ⟨d, he, ht', hg, hd, hj⟩ := h.realize_ae_of_tangent hn ht
  exact ⟨d, he, ht', hg, hd, hj⟩

/-- Capillary data in laboratory coordinates, before specifying the ends. The no-defect
assumption is precisely the distributional equation on a local Sobolev
representative of the radial extension, including across the wall. -/
structure CapillaryField (R L w c b : ℝ) (n : Space → Coord) (G : Space → Mat)
    (tr : Space → Coord) : Prop where
  unit : ∀ᵐ x ∂(body R L).μ, UnitVec (n x)
  sobolev : H1 (body R L) n G tr
  wall : ∀ᵐ z ∂dz L, ∀ᵐ a ∂arc, tr (wallPoint R z a) = latitude w c b a
  noDefects : ∃ u B, Extension.WeakGradient (Extension.slab L) u B ∧
    u =ᵐ[volume.restrict (Extension.slab L)]
      (fun x => if Extension.radius x < R then n x else Extension.radial w c b x) ∧
    Extension.DivFree L u B

/-- All trace conditions transfer literally. The same extension witness
works because the interior map changes only on a volume-null set. -/
theorem CapillaryField.realize (h : CapillaryField R L w c b n G tr)
    (hr : 0 < R) (hc : ChainTrace (body R L)) :
    ∃ d : Director, d.n =ᵐ[(body R L).μ] n ∧ d.tr = tr ∧ d.G =ᵐ[(body R L).μ] G ∧
      RegularField R L d ∧ WallTrace R L w c b d ∧ Extension.PhysicalA2 R L w c b d := by
  obtain ⟨d, he, ht, hg, hd⟩ := h.sobolev.regularField hr hc h.unit
  refine ⟨d, he, ht, hg, hd, ?_, ?_⟩
  · rw [WallTrace, ht]
    exact h.wall
  obtain ⟨u, B, hu, hu', hb⟩ := h.noDefects
  refine ⟨u, B, hu, hu'.trans ?_, hb⟩
  have he' : ∀ᵐ x, x ∈ (body R L).region → d.n x = n x :=
    (ae_restrict_iff' (Extension.body_measurable R L)).mp he
  filter_upwards [ae_restrict_of_ae he',
    ae_restrict_mem (Extension.slab_open L).measurableSet] with x hx hx'
  by_cases hs : Extension.radius x < R
  · simp [Extension.value, hs, hx ((Extension.mem_body x).mpr ⟨hx', hs⟩)]
  · simp [Extension.value, hs]

def PeriodicTrace (R L : ℝ) (tr : Space → Coord) : Prop :=
  ∀ᵐ y ∂area R, tr (embed (0,y)) = tr (embed (L,y))

/-- Only the in-plane columns of the face gradient are used. -/
def FaceGradient (R z c b : ℝ) (tr : Space → Coord) (B : Plane → Mat) : Prop :=
  ∀ i : Fin 3, RelativeDegree.H1 R (fun y => tr (embed (z,y)) i)
    (fun y => B y i 0) (fun y => B y i 1) (fun a => latitude 0 c b a i)

/-- The alternatives in (A3), expressed using the supplied trace alone. -/
def EndCondition (R L m k q c b : ℝ) (tr : Space → Coord) : Prop :=
  PeriodicTrace R L tr ∨ ∃ lo hi : Plane → Mat,
    FaceGradient R 0 c b tr lo ∧ FaceGradient R L c b tr hi ∧
    matchEnds R m k q ⟨fun y => tr (embed (0,y)), lo⟩ ⟨fun y => tr (embed (L,y)), hi⟩

theorem EndCondition.toEnds {m k q : ℝ} {d : Director}
    (h : EndCondition R L m k q c b tr) (hd : d.H1 (body R L)) (ht : d.tr = tr) :
    Ends R L m k q c b d := by
  subst tr
  rcases h with hp | ⟨lo, hi, hlo, hhi, he⟩
  · exact Or.inl hp
  have hu := hd.2
  simp only [body, ae_add_measure_iff] at hu
  have hm (z : ℝ) : Measurable (fun y => embed (z,y)) :=
    embed_measurable.comp (measurable_const.prodMk measurable_id)
  refine Or.inr ⟨_, _, ?_, ?_, he⟩
  · exact ⟨fun _ => rfl, hlo, ae_of_ae_map (hm 0).aemeasurable hu.1.2⟩
  · exact ⟨fun _ => rfl, hhi, ae_of_ae_map (hm L).aemeasurable hu.2⟩

end Nematic.RawMap

namespace Nematic.Cylinder

open RelativeDegree (body)

variable {R L w c b : ℝ} {n : Space → Coord} {G : Space → Mat} {tr : Space → Coord}

/-- The full fixed-wall comparison class, including matched nonperiodic ends. -/
theorem Fixed.of_raw {m k q : ℝ} (h : RawMap.CapillaryField R L 0 c b n G tr)
    (hr : 0 < R) (hc : ChainTrace (body R L)) (hend : RawMap.EndCondition R L m k q c b tr) :
    ∃ d : Director, d.n =ᵐ[(body R L).μ] n ∧ d.tr = tr ∧ d.G =ᵐ[(body R L).μ] G ∧
      Fixed R L m k q c b d := by
  obtain ⟨d, he, ht, hg, hd, hw, ha⟩ := h.realize hr hc
  exact ⟨d, he, ht, hg, hd, hw, ha, hend.toEnds hd.sobolev ht⟩

/-- The meridionally tilted comparison class, with no additional
assumption on the current or the adapted jet. -/
theorem Tilted.of_raw (h : RawMap.CapillaryField R L w 1 0 n G tr)
    (hr : 0 < R) (hc : ChainTrace (body R L)) (hp : RawMap.PeriodicTrace R L tr) :
    ∃ d : Director, d.n =ᵐ[(body R L).μ] n ∧ d.tr = tr ∧ d.G =ᵐ[(body R L).μ] G ∧
      Tilted R L w d := by
  obtain ⟨d, he, ht, hg, hd, hw, ha⟩ := h.realize hr hc
  refine ⟨d, he, ht, hg, hd, hw, Extension.noCharge_of_physical hr hd.sobolev ha, ?_⟩
  rw [Periodic, ht]
  exact hp

end Nematic.Cylinder
