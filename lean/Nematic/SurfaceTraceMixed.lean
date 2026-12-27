-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SurfaceTraceScalar

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Matrix ContDiff Real
namespace Nematic.SurfaceTrace
open Colloid Global

/-! The scalar mixed identity. Approximate each component relative to its
own smooth lift. The constant at infinity is restored in the undifferentiated
factor before applying the ordinary divergence theorem. -/

structure Approx (D : Body) (f : Space → ℝ) (G : Fin 3 → Space → ℝ)
    (F : Space → ℝ) (u : ℕ → Space → ℝ) : Prop where
  test : ∀ n, Test (u n)
  rim : ∀ n, ∀ᵐ x ∂D.σ, u n x = F x ∧ ∀ i, diff i (u n) x = diff i F x
  value : Strong D.region u f
  grad : ∀ i, Strong D.region (fun n => diff i (u n)) (G i)

variable {D : Body} {f g F H : Space → ℝ} {G L : Fin 3 → Space → ℝ}
  {u v : ℕ → Space → ℝ}

theorem approximate (hd : ZeroDensity D.region) (hm : ∀ᵐ x ∂D.σ, x ∉ D.region)
    (hF : Test F) (hi : Interior D.region (f - F) (fun i => G i - diff i F))
    (hz : ∀ x ∈ frontier D.region, Tendsto (f - F) (𝓝[D.region] x) (𝓝 0)) :
    ∃ u, Approx D f G F u := by
  obtain ⟨w, hw, hv, hg⟩ := hd _ _ hi hz
  have he (i : Fin 3) (n : ℕ) : diff i (w n + F) = diff i (w n) + diff i F := by
    funext x
    simp [diff, fderiv_add ((hw n).1.smooth.differentiable (by simp) x)
      (hF.smooth.differentiable (by simp) x)]
  refine ⟨fun n => w n + F, fun n => (hw n).1.add hF, ?_,
    hv.add_back (hF.lp _), ?_⟩
  · intro n
    filter_upwards [hm] with x hx
    have ht : x ∉ tsupport (w n) := mt (@(hw n).2 x) hx
    refine ⟨by simp [image_eq_zero_of_notMem_tsupport ht], fun i => ?_⟩
    rw [he]
    simp [diff, fderiv_of_notMem_tsupport ℝ ht]
  · intro i
    simp_rw [he]
    exact (hg i).add_back ((hF.partial i).lp _)

/-- The actual shifted scalar has the trace of its lift in the ambient
integration-by-parts definition of H¹. -/
theorem Approx.h1 (ha : Approx D f G F u) (hD : Green D) (hF : MemLp F 2 D.σ) :
    (Scalar.mk f (fun x i => G i x) F).H1 D := by
  refine ⟨ha.value.lim, hF, fun i => (ha.grad i).lim, ?_⟩
  intro φ hp hs i
  have hφ : Test φ := ⟨hp, hs⟩
  have hd := (hφ.partial i).lp D.region
  have ht := hφ.lp D.region
  change (∫ x, f x * diff i φ x + G i x * φ x ∂D.μ) = ∫ x, F x * φ x * D.ν x i ∂D.σ
  erw [integral_add (ha.value.lim.integrable_mul hd) ((ha.grad i).lim.integrable_mul ht)]
  have hv := (ha.value.pair (.fixed hd)).add ((ha.grad i).pair (.fixed ht))
  apply tendsto_nhds_unique hv
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  erw [← integral_add ((ha.value.seq n).integrable_mul hd)
    (((ha.grad i).seq n).integrable_mul ht)]
  refine Eq.trans ?_ (smooth_green hD (ha.test n).smooth hφ i).symm
  apply integral_congr_ae
  filter_upwards [ha.rim n] with x hx using by rw [hx.1]

/-- The bilinear boundary factor in laboratory coordinates. -/
def edge (D : Body) (F H : Space → ℝ) (i j : Fin 3) (x : Space) :=
  H x * diff j F x * D.ν x i - H x * diff i F x * D.ν x j

private theorem smooth_mixed (hD : Green D) (hf : Test f) (hg : ContDiff ℝ ∞ g)
    (i j : Fin 3) (hb : ∀ a b, Integrable (fun x => g x * diff a f x * D.ν x b) D.σ) :
    (∫ x, diff j f x * diff i g x - diff i f x * diff j g x ∂D.μ) =
      ∫ x, edge D f g i j x ∂D.σ := by
  have h (a b : Fin 3) : Integrable (fun x =>
      g x * diff a (diff b f) x + diff a g x * diff b f x) D.μ := by
    have ht : Test (g * diff b f) :=
      ⟨hg.mul (hf.partial b).smooth, (hf.partial b).compact.mul_left⟩
    have hi : Integrable (diff a (g * diff b f)) D.μ := ((ht.partial a).smooth.continuous.integrable_of_hasCompactSupport
      (ht.partial a).compact (μ := volume)).restrict
    exact hi.congr (.of_forall fun x => product_diff hg (hf.partial b).smooth a x)
  unfold edge
  rw [integral_sub (hb j i) (hb i j), ← smooth_green hD hg (hf.partial j) i,
    ← smooth_green hD hg (hf.partial i) j, ← integral_sub (h i j) (h j i)]
  apply integral_congr_ae
  filter_upwards with x
  rw [hf.symm i j x]
  ring

/-- Mixed integration by parts for scalars with smooth traces. Only the
first factor's lift is differentiated on the boundary. The undifferentiated
second factor has far value c. -/
theorem mixed (hD : Green D) (ha : Approx D f G F u) (hb : Approx D g L H v)
    (c : ℝ) (i j : Fin 3)
    (hi : ∀ a b, Integrable (fun x => (H x + c) * diff a F x * D.ν x b) D.σ) :
    (∫ x, G j x * L i x - G i x * L j x ∂D.μ) =
      ∫ x, edge D F (fun y => H y + c) i j x ∂D.σ := by
  erw [integral_sub ((ha.grad j).lim.integrable_mul (hb.grad i).lim)
    ((ha.grad i).lim.integrable_mul (hb.grad j).lim)]
  have hv := ((ha.grad j).pair (hb.grad i)).sub ((ha.grad i).pair (hb.grad j))
  apply tendsto_nhds_unique hv
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  erw [← integral_sub (((ha.grad j).seq n).integrable_mul ((hb.grad i).seq n))
    (((ha.grad i).seq n).integrable_mul ((hb.grad j).seq n))]
  have h := smooth_mixed hD (ha.test n) ((hb.test n).smooth.add contDiff_const) i j
    (g := fun x => v n x + c) (fun a b => by
      apply (hi a b).congr
      filter_upwards [ha.rim n, hb.rim n] with x hx hy
      rw [hy.1, hx.2])
  have he (a : Fin 3) : diff a (fun x => v n x + c) = diff a (v n) := by
    funext x
    simp [diff, fderiv_add_const]
  rw [he, he] at h
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  filter_upwards [ha.rim n, hb.rim n] with x hx hy
  simp only [edge, hx.2, hy.1]

end Nematic.SurfaceTrace
