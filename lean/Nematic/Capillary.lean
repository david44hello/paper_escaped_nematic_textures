-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Ends
public import Nematic.WeakDeriv

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Cylinder

open Flux

theorem control_axis {D : Body} {d : Director} (hd : d.H1 D)
    (hj : FiniteJet D.μ d.jet) : Integrable (d.ax zAxis) D.μ := by
  have hval (i : Fin 3) : AEStronglyMeasurable (fun x => d.n x i) D.μ :=
    (hd.1 i).1.aestronglyMeasurable
  have hg (i j : Fin 3) : AEStronglyMeasurable (fun x => d.G x i j) D.μ :=
    ((hd.1 i).2.2.1 j).aestronglyMeasurable
  have hm (i : Fin 3) : AEStronglyMeasurable (fun x => (d.G x).adjugate 2 i) D.μ := by
    simp_rw [Matrix.adjugate_fin_three]
    fin_cases i
    · exact ((hg 1 0).mul (hg 2 1)).sub ((hg 1 1).mul (hg 2 0))
    · exact ((hg 0 0).mul (hg 2 1)).neg.add ((hg 0 1).mul (hg 2 0))
    · exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have hi : AEStronglyMeasurable (d.ax zAxis) D.μ := by
    have he : d.ax zAxis = fun x => ∑ i, (d.G x).adjugate 2 i * d.n x i := by
      ext x
      have h : d.n x 0 ^2 + d.n x 1 ^2 + d.n x 2 ^2 = 1 := (d.frame x).unit
      simp only [vertical_ax, Fin.sum_univ_three, current_cofactor]
      linear_combination -(current d x 2)*h
    rw [he]
    simp only [Fin.sum_univ_three]
    exact (((hm 0).mul (hval 0)).add ((hm 1).mul (hval 1))).add ((hm 2).mul (hval 2))
  refine (mass_integrable hj).mono' hi ?_
  filter_upwards with x
  rw [← norm_current, Director.ax, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by rw [zAxis_unit,one_mul])

theorem axial_integrable {D : Body} {d : Director} (hd : d.H1 D)
    (hf : Integrable (d.ax zAxis) D.μ) (f : ℝ → ℝ) (h : Continuous f) :
    Integrable (fun x => f (d.u zAxis x) * d.ax zAxis x) D.μ := by
  have hv : AEStronglyMeasurable (d.u zAxis) D.μ := by
    rw [show d.u zAxis = fun x => d.n x 2 from funext (vertical_u d)]
    exact (hd.1 2).1.aestronglyMeasurable
  obtain ⟨C, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1:ℝ) 1) h.continuousOn
  exact hf.bdd_mul (h.comp_aestronglyMeasurable hv)
    (Eventually.of_forall fun x => hc _ (height_range d x))

variable {D : Body} {d : Director} {R L s t k q w : ℝ}

/-- The lower bound with a fixed latitude, including nonperiodic ends whose
two calibrated fluxes match. The anchoring cost is included separately below. -/
theorem capillary_lower (hD : D.μ = cyl R L) (hd : d.H1 D)
    (hj : FiniteJet D.μ d.jet) (hr : 0 < R) (hl : 0 < L)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hw : w ∈ Icc (0:ℝ) 1)
    (hdeg : SliceDegree R L w d) (hn : NoCharge R L d)
    (hg : PeriodicGreen R L d ∨ ∃ lo hi, EndGreen R L d lo hi ∧ matchEnds R (min s t) k q lo hi) :
    2*π*cap (min s t) k w + π*(min s t-q)*(1-w^2) ≤ d.elastic D s t k q / L := by
  have hf := control_axis hd hj
  obtain ⟨ε, he, hε⟩ := axial_bound d R L w (min s t) k q hr hl hw hdeg hn
    (weak_constancy L hl) (hD ▸ hf)
  have hi := axial_integrable hd hf _ (density_cont (min s t) k q ε)
  obtain ⟨hT,h0⟩ := transverse_zero (lt_min hs ht) hk he hg
  rw [← hD] at hT h0 hε
  have h := integrate_calibration D d zAxis zAxis_unit s t k q ε hs ht hk he hj hT hi
  rw [h0, zero_add] at h
  exact (le_div_iff₀' hl).mpr ((hε hi).trans h)

/-- Theorem 2(a) at the equator for the two winding-one strong traces. -/
theorem strong_capillary (hD : D.μ = cyl R L) (hd : d.H1 D)
    (hj : FiniteJet D.μ d.jet) (hr : 0 < R) (hl : 0 < L)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hdeg : SliceDegree R L 0 d) (hn : NoCharge R L d)
    (hg : PeriodicGreen R L d ∨ ∃ lo hi, EndGreen R L d lo hi ∧ matchEnds R (min s t) k q lo hi) :
    2*π*keff (min s t) k + π*(min s t-q) ≤ d.elastic D s t k q / L := by
  simpa [cap, keff] using capillary_lower hD hd hj hr hl hs ht hk
    ⟨le_rfl,zero_le_one⟩ hdeg hn hg

theorem positive_of_ericksen (hj : FiniteJet D.μ d.jet) (hk : 0 < k)
    (hq : q ∈ Icc 0 (2*min s t)) : 0 ≤ d.elastic D s t k q := by
  have h : 0 ≤ kpw s t k q := by
    have hs := min_le_left s t
    have ht := min_le_right s t
    exact le_min (by linarith [hq.2]) (le_min (by linarith [hq.2]) (le_min hq.1 hk.le))
  exact (mul_nonneg (by positivity) (d.grad_nonneg D)).trans
    (Director.elastic_bound hj s t k q)

def traceWall (R L : ℝ) (d : Director) (w : ℝ) : Prop :=
  ∀ᵐ z ∂dz L, ∀ᵐ θ ∂dz (2*π),
    d.tr !₂[R*Real.cos θ, R*Real.sin θ, z] =
      ![√(1-w^2)*Real.cos θ, √(1-w^2)*Real.sin θ, w]

def anchoring (R L W : ℝ) (d : Director) :=
  W/2*∫ z, ∫ θ, R*(1-((d.tr !₂[R*Real.cos θ,R*Real.sin θ,z] 0)*Real.cos θ +
    (d.tr !₂[R*Real.cos θ,R*Real.sin θ,z] 1)*Real.sin θ)^2) ∂dz (2*π) ∂dz L

theorem surface_cost {W : ℝ} (hl : 0 < L) (hw : w ∈ Icc (0:ℝ) 1)
    (ht : traceWall R L d w) : anchoring R L W d = π*R*W*w^2*L := by
  have hsq : 0 ≤ 1-w^2 := by nlinarith [hw.1,hw.2]
  unfold anchoring
  have h : (∫ z, ∫ θ, R*(1-((d.tr !₂[R*Real.cos θ,R*Real.sin θ,z] 0)*Real.cos θ +
      (d.tr !₂[R*Real.cos θ,R*Real.sin θ,z] 1)*Real.sin θ)^2) ∂dz (2*π) ∂dz L) =
      ∫ _ : ℝ, ∫ _ : ℝ, R*w^2 ∂dz (2*π) ∂dz L := by
    apply integral_congr_ae
    filter_upwards [ht] with z hz
    apply integral_congr_ae
    filter_upwards [hz] with θ hθ
    rw [hθ]
    change R*(1-(√(1-w^2)*Real.cos θ*Real.cos θ+√(1-w^2)*Real.sin θ*Real.sin θ)^2) = _
    rw [show √(1-w^2)*Real.cos θ*Real.cos θ+√(1-w^2)*Real.sin θ*Real.sin θ = √(1-w^2) by
      linear_combination √(1-w^2)*Real.sin_sq_add_cos_sq θ, Real.sq_sqrt hsq]
    ring
  rw [h, integral_dz _ _ hl, integral_dz _ _ (by positivity)]
  ring

theorem weak_capillary {W : ℝ} (hD : D.μ = cyl R L) (hd : d.H1 D)
    (hj : FiniteJet D.μ d.jet) (hr : 0 < R) (hl : 0 < L)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hq : q ∈ Icc 0 (2*min s t))
    (hw : w ∈ Icc (0:ℝ) 1) (htr : traceWall R L d w)
    (hdeg : w < 1 → SliceDegree R L w d) (hn : NoCharge R L d) (hg : PeriodicGreen R L d) :
    let E := (d.elastic D s t k q + anchoring R L W d)/L
    let m := min s t
    wallCost m k q (R*W) w ≤ E ∧
    (∃ u, IsLeast (wallCost m k q (R*W) '' Icc 0 1) u ∧ u ≤ E) ∧
    sInf (gap m k q '' Ico 0 1) = 2*m-q ∧
    (R*W < 2*m-q → w < 1 → π*R*W < E) := by
  intro E m
  have h : wallCost m k q (R*W) w ≤ E := by
    unfold E wallCost
    rw [surface_cost hl hw htr, add_div, mul_div_cancel_right₀ _ hl.ne']
    have hp : 2*π*cap m k w + π*(m-q)*(1-w^2) ≤ d.elastic D s t k q / L := by
      rcases hw.2.eq_or_lt with he|he
      · rw [he]
        simpa [cap] using div_nonneg (positive_of_ericksen hj hk hq) hl.le
      · exact capillary_lower hD hd hj hr hl hs ht hk hw (hdeg he) hn (Or.inl hg)
    linarith
  obtain ⟨a,_,ha⟩ := wall_minimum m k q (R*W)
  refine ⟨h, ⟨_,ha,(ha.2 ⟨w, hw, rfl⟩).trans h⟩,
    (weak_threshold m k q (lt_min hs ht) hk).2, fun hw' hlt => ?_⟩
  rw [mul_assoc π R W]
  exact (wall_strict _ _ _ _ _ (lt_min hs ht) hk hw' ⟨hw.1,hlt⟩).trans_le h

end Cylinder

end Nematic
