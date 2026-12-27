-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.FullCylinder
public import Nematic.RimData

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped Matrix
namespace Cylinder
open RelativeDegree
variable {R L z m k q c b : ℝ} {d : Director} {e : EndTrace}

theorem compatible_disk {u x y : Plane → ℝ} {s t : RelativeDegree.Circle → ℝ}
    (h : H1 R u x y s) (he : s =ᵐ[arc] t) : H1 R u x y t := by
  obtain ⟨a,b,c,hr,hu,hx,hy,hs⟩ := h
  refine ⟨a,b,c,hr,hu,hx,hy,hs.1.ae_eq he,hs.2.congr' (Eventually.of_forall fun n => ?_)⟩
  apply eLpNorm_congr_ae
  filter_upwards [he] with p hp
  exact congrArg ((a n ∘ rim R) p - ·) hp

theorem EndDisk.data (h : EndDisk R z d e) (i : Fin 3) :
    ∃ t, H1 R (fun y => (d.component i).tr (embed (z,y)))
      (fun y => e.g y i 0) (fun y => e.g y i 1) t := by
  have hs := h.disk i
  simp_rw [h.value] at hs
  exact hs

theorem EndCondition.compatible (hrim : CommonRim R L) (hd : d.H1 (body R L))
    (hw : WallTrace R L 0 c b d) (h : EndCondition R L m k q d) : Ends R L m k q c b d := by
  rcases h with hp | ⟨lo,hi,hlo,hhi,hmatch⟩
  · exact Or.inl hp
  have pair (i : Fin 3) :
      H1 R (fun y => lo.n y i) (fun y => lo.g y i 0) (fun y => lo.g y i 1) (fun p => latitude 0 c b p i) ∧
      H1 R (fun y => hi.n y i) (fun y => hi.g y i 0) (fun y => hi.g y i 1) (fun p => latitude 0 c b p i) := by
    obtain ⟨t₀, h₀⟩ := hlo.data i
    obtain ⟨tL, hL⟩ := hhi.data i
    have ht : MemLp (fun p => latitude 0 c b p i) 2 arc := by
      apply Continuous.memLp_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      fin_cases i <;> simp [latitude] <;> fun_prop
    have hw' : scalarWall R L (d.component i) (fun p => latitude 0 c b p i) :=
      hw.mono fun z hz => hz.mono fun p hp => congrFun hp i
    obtain ⟨h₁,h₂⟩ := hrim (d.component i) _ t₀ tL
      (fun y => ![lo.g y i 0,lo.g y i 1,0]) (fun y => ![hi.g y i 0,hi.g y i 1,0])
      (hd.1 i) ht hw' h₀ hL
    simp_rw [hlo.value,hhi.value]
    exact ⟨compatible_disk h₀ h₁,compatible_disk hL h₂⟩
  exact Or.inr ⟨lo,hi,⟨hlo.value,fun i => (pair i).1,hlo.unit⟩,
    ⟨hhi.value,fun i => (pair i).2,hhi.unit⟩,hmatch⟩

theorem wallClass_eq (hrim : CommonRim R L) :
    {d | WallClass R L m k q c b d} = {d | Admissible R L m k q c b d} := by
  ext a
  constructor
  · intro h
    exact Admissible.mk h.sobolev h.wall h.extension
      (EndCondition.compatible hrim h.sobolev h.wall h.ends)
  · intro h
    refine WallClass.mk h.h1 h.wall h.defect ?_
    rcases h.ends with hp | ⟨lo,hi,hlo,hhi,hm⟩
    · exact Or.inl hp
    · exact Or.inr ⟨lo,hi,⟨hlo.value,fun i => ⟨_,hlo.disk i⟩,hlo.unit⟩,
        ⟨hhi.value,fun i => ⟨_,hhi.disk i⟩,hhi.unit⟩,hm⟩

end Cylinder

end Nematic
