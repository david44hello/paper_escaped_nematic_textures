-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesMap

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

/-- Integral of the pullback of the normalized sphere area form on a
horizontal face with azimuth φ+β, oriented by +e₃. -/
def faceDegree (f : ℝ → ℝ) (a : ℝ) :=
  (∫ r in (0:ℝ)..a, 2*π*Real.sin (f r)*deriv f r) / (4*π)

lemma degree_integral {f : ℝ → ℝ} {a : ℝ} (hs : ContDiff ℝ ∞ f)
    (h0 : f 0 = π) (ha : f a = 0) : faceDegree f a = -1 := by
  have hd : ∀ r : ℝ, HasDerivAt (fun x => -2*π*Real.cos (f x))
      (2*π*Real.sin (f r)*deriv f r) r := by
    intro r
    convert ((hs.differentiable (by simp) r).hasDerivAt.cos.const_mul (-2*π)) using 1
    ring
  have hc : Continuous (fun r => 2*π*Real.sin (f r)*deriv f r) :=
    (continuous_const.mul (Real.continuous_sin.comp hs.continuous)).mul (hs.continuous_deriv (by simp))
  rw [faceDegree, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _), h0, ha, Real.cos_pi, Real.cos_zero]
  field_simp
  ring

/-- Degree certificate using arbitrarily small cylindrical surfaces centered
on the endpoints. Their side walls and outward end disks are constant.
The inward-facing disks have opposite boundary orientations. -/
def Charges (L : ℝ) (n : Space → Coord) : Prop :=
  ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ (f g : ℝ → ℝ) (β : ℝ),
    ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
    faceDegree f a = -1 ∧ -faceDegree g a = 1 ∧
    ∀ x : Space, radius x ≤ a →
      (height x = a → n x = disk β (f (radius x)) x) ∧
      (height x = L-a → n x = disk β (g (radius x)) x) ∧
      (height x = -a ∨ height x = L+a → n x = axial 1) ∧
      (radius x = a → height x ∈ Icc (-a) a ∨ height x ∈ Icc (L-a) (L+a) →
        n x = axial 1)

variable {L δ η : ℝ} (S : Taper L δ) (M : Distance L δ)
  (P : Profile) (C : Cutoff) (U : Switch)

lemma close_to_axis {a : ℝ} (ha : 0 < a) (ha' : a < δ^2/4) {x : Space}
    (hr : radius x ≤ a) (hz : height x ∈ Icc (-a) (L+a)) :
    distSeg L x ≤ 7/8*δ^2 := by
  have hm : max 0 (max (-height x) (height x-L)) ≤ a :=
    max_le ha.le (max_le (by linarith [hz.1]) (by linarith [hz.2]))
  apply le_trans _ (show 2*a ≤ 7/8*δ^2 by nlinarith)
  rw [distSeg, Real.sqrt_le_iff]
  have h1 := (sq_le_sq₀ (radius_nn x) ha.le).mpr hr
  have h2 := (sq_le_sq₀ (le_max_left 0 _) ha.le).mpr hm
  exact ⟨by positivity, by nlinarith⟩

theorem charges (β α b : ℝ) (hd : 0 < δ) (hu : δ < 1) (hl : 2*δ < L)
    (he : 0 < η) : Charges L (texture S M P C U β η α b) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, ht.eventually
    (gt_mem_nhds (show 0 < δ^2/4 by positivity))] with a ha ha'
  change 0 < a at ha
  have hδ : a < δ/2 := by nlinarith
  let f := fun r => cut P C η (r/(η*δ*a))
  have hs : ContDiff ℝ ∞ f := (cut_smooth P C η).comp (contDiff_id.div_const _)
  have hf : faceDegree f a = -1 := by
    apply degree_integral hs (by simp [f, cut_zero])
    apply cut_large
    field_simp
    nlinarith
  refine ⟨f,f,β,hs,hs,hf,by rw [hf, neg_neg],?_⟩
  intro x hr
  have hn (hz : height x ∈ Icc (-a) (L+a)) :
      texture S M P C U β η α b x = innerMap S P C β η x := by
    rw [texture, outer_off M U α b hd hu (close_to_axis ha ha' hr hz), add_sub_cancel_right]
  have hl' (z : ℝ) (hz : z ≤ a) : scale S η z = η*δ*z := by
    rw [scale, S.left z (by linarith)]
    field_simp
  have hr' (z : ℝ) (hz : L-a ≤ z) : scale S η z = η*δ*(L-z) := by
    rw [scale, S.right z (by linarith)]
    field_simp
  refine ⟨?_,?_,?_,?_⟩
  · intro hh
    rw [hn (by constructor <;> linarith), innerMap, ite_eq_left (by
      change height x ∈ Ioo 0 L; constructor <;> linarith), hh, hl' a le_rfl]
  · intro hh
    rw [hn (by constructor <;> linarith), innerMap, ite_eq_left (by
      change height x ∈ Ioo 0 L; constructor <;> linarith), hh, hr' _ le_rfl, sub_sub_cancel]
  · intro hh
    rw [hn (by rcases hh with h|h <;> constructor <;> linarith), innerMap]
    exact ite_eq_right (by simp only [mem_Ioo]; grind)
  · intro hxa hh
    rw [hn (by simp only [mem_Icc] at *; grind), innerMap]
    split
    next hz =>
      have hw := scale_pos S hd he hz
      have hh' : scale S η (height x) ≤ η*δ*a := by
        rcases hh with h|h
        · rw [hl' _ h.2]; gcongr; exact h.2
        · rw [hr' _ h.1]; gcongr; linarith [h.1]
      have hu' : 1/2 ≤ η * (radius x / scale S η (height x)) := by
        rw [hxa, ← mul_div_assoc, le_div_iff₀ hw]
        nlinarith [mul_le_mul_of_nonneg_left hu.le (show 0 ≤ η*a by positivity)]
      rw [cut_large P C hu', disk_zero]
    rfl

end Nematic.Tubes
