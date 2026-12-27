-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Cylinder

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder

open RelativeDegree

theorem axial_admissible {R L : ℝ} (hc : ChainTrace (body R L)) :
    Tilted R L 1 vertical := by
  let f : Scalar := ⟨fun _ => 0, fun _ _ => 0, fun _ => 0⟩
  have hz : f.H1 (body R L) := zero_scalar _
  have hone : (Scalar.mk (fun _ => 1) (fun _ _ => 0) (fun _ => 1)).H1 (body R L) := by
    have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
    have hs : Chain (fun _ => 1) (fun _ => 0) :=
      ⟨continuousOn_const, fun u _ => hasDerivAt_const u 1⟩
    simpa [compose] using hc f hz (Eventually.of_forall fun _ => h0)
      (Eventually.of_forall fun _ => h0) _ _ hs
  have hu : vertical.H1 (body R L) := by
    constructor
    · intro i
      fin_cases i <;>
        simp [Director.component, vertical, Director.n, Frame.axis, Director.G, Frame.lab,
          Jet.matrix, axial, Matrix.mul_apply, Fin.sum_univ_succ] <;>
        first | exact hz | exact hone
    · filter_upwards with x
      simp [vertical, axial]
  have hf : FiniteJet (body R L).μ vertical.jet := by
    constructor <;> exact MemLp.zero'
  refine ⟨⟨hu,hf⟩, ?_, ?_, ?_⟩
  · filter_upwards with z
    filter_upwards with p
    simp [vertical, latitude, axial]
  · intro η _ _ _ χ _ _
    have hv (x : Space) : Flux.current vertical x = 0 := by
      ext i
      fin_cases i <;> simp [Flux.current, Flux.minors, vertical, Jet.dx, Jet.dy, Jet.det]
    have hxy (x : Space) : planarCurrent vertical x = 0 := by
      ext i
      fin_cases i <;> simp [planarCurrent, hv]
    simp [Director.ax, hv, hxy]
  · exact Eventually.of_forall (fun _ => rfl)

def tiltedEnergies (R L s t k q W : ℝ) :=
  {E : ℝ | ∃ (w : ℝ) (d : Director), w ∈ Icc (0:ℝ) 1 ∧ Tilted R L w d ∧
    E = perLength R L s t k q W d}

/-- In the class with a constant meridional wall tilt the axial texture
actually attains the minimum below the calibrated threshold. Any field
with smaller wall height has strictly higher energy. -/
theorem axial_minimum {R L s t k q W : ℝ} (hc : Calculus R L) (hr : 0 < R) (hl : 0 < L)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hq : q ∈ Icc 0 (2*min s t))
    (ha : R*W < 2*min s t-q) :
    Tilted R L 1 vertical ∧
    IsLeast (tiltedEnergies R L s t k q W) (π*R*W) ∧
    ∀ (w : ℝ) (d : Director), w ∈ Ico (0:ℝ) 1 → Tilted R L w d →
      π*R*W < perLength R L s t k q W d := by
  have hv := axial_admissible hc.chain
  have he := axial_value hl R s t k q W
  have hlt (w : ℝ) (d : Director) (hw : w ∈ Ico (0:ℝ) 1) (hd : Tilted R L w d) :
      π*R*W < perLength R L s t k q W d := by
    rw [← he]
    exact (weak_bound (W := W) hc hr hl hs ht hk hq ⟨hw.1,hw.2.le⟩ hd).2.2.2 ha hw.2
  refine ⟨hv, ⟨⟨1,vertical,⟨zero_le_one,le_rfl⟩,hv,he.symm⟩, ?_⟩, hlt⟩
  rintro _ ⟨w,d,hw,hd,rfl⟩
  rcases hw.2.eq_or_lt with h|h
  · have hb := (weak_bound (W := W) hc hr hl hs ht hk hq hw hd).1
    rw [h,wall_uniform,← mul_assoc] at hb
    exact hb
  · exact (hlt w d ⟨hw.1,h⟩ hd).le

end Cylinder

end Nematic
