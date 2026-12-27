-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SpectralSobolev

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic
namespace Spectral

/-! Scalar weak integration by parts. Only the density of scalar test
functions and the scalar boundary Green formula are external inputs. -/

variable {D : Body} {φ f : Space → ℝ} {g : Space → Coord}

theorem smooth_diff (h : ContDiff ℝ ∞ φ) (i : Fin 3) :
    ContDiff ℝ ∞ (diff φ i) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem commute (h : ContDiff ℝ ∞ φ) (i j : Fin 3) :
    diff (diff φ i) j = diff (diff φ j) i := by
  funext x
  have hs := (h.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he (a b : Fin 3) : diff (diff φ a) b x =
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
    unfold diff
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [he, he, hs.eq]

theorem periodicTest.diff_closed {B : LatticeBasis} (h : periodicTest B φ) (i : Fin 3) :
    periodicTest B (diff φ i) := by
  intro a x
  have he : (fun y => φ (y + B a)) = φ := funext (h a)
  unfold diff
  rw [← fderiv_comp_add_right, he]

/-- Transfer one derivative onto a smooth approximant, commute the
classical derivatives there, and pass to the two weak limits. -/
theorem exchange {test : (Space → ℝ) → Prop} {g' : Space → Coord}
    (h : W12 D f g) (ha : Approx D test g')
    (hc : ∀ u, test u → ∀ i, test (diff u i))
    (hi : ∀ u, ContDiff ℝ ∞ u → test u → ∀ i,
      (∫ x, g x i * u x ∂D.μ) = -(∫ x, f x * diff u i x ∂D.μ)) (i j : Fin 3) :
    (∫ x, g x i * g' x j ∂D.μ) = ∫ x, g x j * g' x i ∂D.μ := by
  obtain ⟨u, hu, ht⟩ := ha
  refine tendsto_nhds_unique (ht _ (h.gradient i) j)
    ((ht _ (h.gradient j) i).congr' (Eventually.of_forall fun n => ?_))
  dsimp only
  rw [hi _ (smooth_diff (hu n).1 i) (hc _ (hu n).2 i),
    hi _ (smooth_diff (hu n).1 j) (hc _ (hu n).2 j), commute (hu n).1 i j]

theorem W12.exchange_zero {g' : Space → Coord} (h : W12 D f g)
    (ha : Approx D (interiorTest D) g') (i j : Fin 3) :
    (∫ x, g x i * g' x j ∂D.μ) = ∫ x, g x j * g' x i ∂D.μ :=
  exchange h ha (fun _ hu _ => ⟨hu.1.fderiv_apply ℝ _,
    (tsupport_fderiv_apply_subset ℝ _).trans hu.2⟩)
    (fun u hs hu => h.test u hs hu.1 hu.2) i j

theorem W12.exchange_periodic {g' : Space → Coord} {B : LatticeBasis}
    (h : W12 D f g) (hp : Periodic D B f g) (ha : Approx D (periodicTest B) g')
    (i j : Fin 3) :
    (∫ x, g x i * g' x j ∂D.μ) = ∫ x, g x j * g' x i ∂D.μ :=
  exchange h ha (fun _ hu => hu.diff_closed) hp i j

/-- Weak second derivatives commute. Test the difference using two
successive applications of the first-order weak formulation. -/
theorem W12.commute [IsFiniteMeasure D.μ] (ho : IsOpen D.region)
    {H : Fin 3 → Space → Coord} (h : W12 D f g)
    (hh : ∀ a, W12 D (fun x => g x a) (H a)) (i j : Fin 3) :
    ∀ᵐ x ∂D.μ, H i x j = H j x i := by
  let w := fun x => H i x j - H j x i
  have hw : Integrable w D.μ :=
    (((hh i).gradient j).sub ((hh j).gradient i)).integrable (by norm_num)
  have hz : ∀ᵐ x ∂D.μ, x ∈ D.region → w x = 0 := by
    refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      hw.integrableOn.locallyIntegrableOn ?_
    intro u hs hc hu
    have hm : MemLp u 2 D.μ := hs.continuous.memLp_of_hasCompactSupport hc
    have he (a b : Fin 3) :
        (∫ x, H a x b * u x ∂D.μ) = ∫ x, f x * diff (diff u b) a x ∂D.μ := by
      rw [(hh a).test u hs hc hu, h.test _ (smooth_diff hs b) (hc.fderiv_apply ℝ _)
        ((tsupport_fderiv_apply_subset ℝ _).trans hu), neg_neg]
    simp only [w, smul_eq_mul, mul_comm (u _), sub_mul]
    have hint (a b : Fin 3) : Integrable (fun x => H a x b * u x) D.μ :=
      memLp_one_iff_integrable.mp (((hh a).gradient b).mul hm)
    rw [integral_sub (hint i j) (hint j i),
      he, he, Spectral.commute hs i j, sub_self]
  filter_upwards [hz, ae_restrict_mem ho.measurableSet] with x hx hmem
  exact sub_eq_zero.mp (hx hmem)

end Spectral
end Nematic
