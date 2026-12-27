-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesSmooth
public import Nematic.TubesFrames

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

open Real (smoothTransition)

/-- A smooth positive approximation to segment distance, built with the
primitive of the same step function. No mollification theorem is needed. -/
def endGap (L τ z : ℝ) := τ*(ramp (-z/τ) + ramp ((z-L)/τ))
def endSpeed (L τ z : ℝ) := smoothTransition ((z-L)/τ) - smoothTransition (-z/τ)

lemma endGap_smooth (L τ : ℝ) : ContDiff ℝ ∞ (endGap L τ) :=
  contDiff_const.mul ((ramp_smooth.comp (by fun_prop)).add (ramp_smooth.comp (by fun_prop)))

lemma endGap_deriv (L τ z : ℝ) (ht : 0 < τ) : HasDerivAt (endGap L τ) (endSpeed L τ z) z := by
  have h1 := (ramp_deriv _).comp z ((hasDerivAt_id' z).neg.div_const τ)
  have h2 := (ramp_deriv _).comp z (((hasDerivAt_id' z).sub_const L).div_const τ)
  convert (h1.add h2).const_mul τ using 1
  · rfl
  · simp only [endSpeed, Pi.neg_apply]
    field_simp
    ring

lemma endSpeed_le (L τ z : ℝ) : |endSpeed L τ z| ≤ 1 := by
  unfold endSpeed
  rw [abs_le]
  constructor <;> linarith [smoothTransition.nonneg ((z-L)/τ), smoothTransition.nonneg (-z/τ),
    smoothTransition.le_one ((z-L)/τ), smoothTransition.le_one (-z/τ)]

lemma endGap_bounds {L τ : ℝ} (hl : 0 < L) (ht : 0 < τ) (z : ℝ) :
    let g := max 0 (max (-z) (z-L))
    0 ≤ endGap L τ z ∧ endGap L τ z ≤ g ∧ g ≤ endGap L τ z + τ := by
  have aux (a : ℝ) (ha : 0 ≤ a) :
      0 ≤ τ*ramp (a/τ) ∧ τ*ramp (a/τ) ≤ a ∧ a ≤ τ*ramp (a/τ)+τ := by
    have h := div_nonneg ha ht.le
    obtain ⟨h1,h2⟩ := ramp_close h
    have h3 := mul_le_mul_of_nonneg_left h1 ht.le
    have h4 := mul_le_mul_of_nonneg_left h2 ht.le
    rw [mul_div_cancel₀ _ ht.ne'] at h4
    rw [mul_sub, mul_div_cancel₀ _ ht.ne'] at h3
    exact ⟨mul_nonneg ht.le (ramp_range h).1, h4, by linarith⟩
  dsimp only [endGap]
  rcases le_total z 0 with hz|hz
  · rw [ramp_low (div_nonpos_of_nonpos_of_nonneg (show z-L ≤ 0 by linarith) ht.le), add_zero,
      max_eq_left (show z-L ≤ -z by linarith), max_eq_right (by linarith : 0 ≤ -z)]
    exact aux _ (by linarith)
  rw [ramp_low (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) ht.le), zero_add]
  rcases le_total z L with h|h
  · rw [ramp_low (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht.le), mul_zero,
      max_eq_left (max_le (neg_nonpos.mpr hz) (sub_nonpos.mpr h))]
    simp [ht.le]
  · rw [max_eq_right (show -z ≤ z-L by linarith), max_eq_right (sub_nonneg.mpr h)]
    exact aux _ (sub_nonneg.mpr h)

def roundDist (L τ : ℝ) (x : Space) :=
  Real.sqrt (x 0^2+x 1^2+endGap L τ (height x)^2 + τ^2)
lemma round_pos (L : ℝ) {τ : ℝ} (ht : 0 < τ) (x : Space) :
    0 < roundDist L τ x := by unfold roundDist; positivity
lemma round_smooth (L : ℝ) {τ : ℝ} (ht : 0 < τ) : ContDiff ℝ ∞ (roundDist L τ) := by
  have hh := endGap_smooth L τ
  unfold roundDist height
  fun_prop (disch := intro; positivity)

lemma round_close {L τ : ℝ} (hl : 0 < L) (ht : 0 < τ) (x : Space) :
    |roundDist L τ x - distSeg L x| ≤ τ := by
  let g := max 0 (max (-height x) (height x-L))
  let f := endGap L τ (height x)
  have hd := round_pos L ht x
  have hd2 : roundDist L τ x ^ 2 = x 0^2+x 1^2+f^2+τ^2 :=
    Real.sq_sqrt (by dsimp [f]; positivity)
  have hs := (radius_nn x).trans (radius_le L x)
  have hs2 : distSeg L x ^ 2 = x 0^2+x 1^2+g^2 := by
    rw [distSeg, Real.sq_sqrt (by positivity), radius, Real.sq_sqrt (by positivity)]
  obtain ⟨hf,hg,hh⟩ := endGap_bounds hl ht (height x)
  change 0 ≤ f at hf
  change f ≤ g at hg
  change g ≤ f+τ at hh
  have hdf : f ≤ roundDist L τ x := by
    apply (sq_le_sq₀ hf hd.le).mp
    nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  rw [abs_le]
  constructor
  · have h : distSeg L x ≤ roundDist L τ x + τ := by
      apply (sq_le_sq₀ hs (by positivity)).mp
      nlinarith [(sq_le_sq₀ (hf.trans hg) (by positivity)).mpr hh,
        mul_le_mul_of_nonneg_right hdf ht.le]
    linarith
  · have h : roundDist L τ x ≤ distSeg L x + τ := by
      apply (sq_le_sq₀ hd.le (by positivity)).mp
      nlinarith [(sq_le_sq₀ hf (hf.trans hg)).mpr hg, mul_nonneg hs ht.le]
    linarith

lemma round_deriv (L : ℝ) {τ : ℝ} (ht : 0 < τ) (x : Space) (l : Fin 3) :
    fderiv ℝ (roundDist L τ) x (EuclideanSpace.single l 1) =
      ![x 0,x 1,endGap L τ (height x)*endSpeed L τ (height x)] l / roundDist L τ x := by
  have h1 := ((round_smooth L ht).differentiable (by simp) (line x l 0)).hasFDerivAt
    |>.comp_hasDerivAt 0 (line_deriv x l)
  rw [line_zero] at h1
  have hg := (endGap_deriv L τ _ ht).comp 0 (coord_deriv x l 2)
  have h2 := (((((coord_deriv x l 0).pow 2).add ((coord_deriv x l 1).pow 2)).add
    (hg.pow 2)).add_const (τ^2)).sqrt (by exact (Real.sqrt_pos.mp (round_pos L ht (line x l 0))).ne')
  apply h1.unique
  convert h2 using 1
  · rfl
  · fin_cases l <;> simp [roundDist,height] <;> ring

lemma round_lip (L : ℝ) {τ : ℝ} (ht : 0 < τ) (x : Space) :
    ∑ i : Fin 3, (fderiv ℝ (roundDist L τ) x (EuclideanSpace.single i 1))^2 ≤ 1 := by
  have hp := round_pos L ht x
  simp only [round_deriv L ht, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero, div_pow, ← add_div]
  rw [div_le_iff₀ (by positivity), one_mul, roundDist, Real.sq_sqrt (by positivity)]
  have h := endSpeed_le L τ (height x)
  have hh : endSpeed L τ (height x)^2 ≤ 1 := by nlinarith [sq_abs (endSpeed L τ (height x)), abs_nonneg (endSpeed L τ (height x))]
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (endGap L τ (height x)))]

def standardDistance {L δ : ℝ} (hl : 0 < L) (hd : 0 < δ) : Distance L δ :=
  let ht : 0 < δ^2/8 := by positivity
  ⟨roundDist L (δ^2/8), round_smooth L ht, round_pos L ht, round_close hl ht, round_lip L ht⟩

end Nematic.Tubes
