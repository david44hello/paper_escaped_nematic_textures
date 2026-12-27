-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.RimData

@[expose] public section

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace Nematic.Cylinder
open RelativeDegree
open SurfaceTrace (Test)

/-! A test concentrated at one end leaves only the difference between the
two traces on its rim. The horizontal normal components separate these traces
since they form a unit vector on the parameter circle. -/

variable {R L z : ℝ}

private def moment (R z : ℝ) (i : Fin 2) (u : RelativeDegree.Circle → ℝ)
    (φ : Space → ℝ) : ℝ :=
  ∫ p, u p * (φ (wallPoint R z p) * p.val i) ∂arc

private theorem rim_embedding (hr : 0 < R) (z : ℝ) :
    MeasurableEmbedding (wallPoint R z) := by
  have he : Continuous embed :=
    coordinateIsometry.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ Plane)
  have hw : Continuous (wallPoint R z) :=
    he.comp (continuous_const.prodMk (by unfold rim; fun_prop))
  apply Topology.IsClosedEmbedding.measurableEmbedding
  apply hw.isClosedEmbedding
  intro p q hpq
  unfold wallPoint at hpq
  have h := congrArg RelativeDegree.split hpq
  rw [split_embed, split_embed] at h
  exact Subtype.ext (smul_right_injective Plane hr.ne' (congrArg Prod.snd h))

/-- Extend each weighted trace to the ambient space, using the pushforward
of arclength so that its values off the rim are immaterial. -/
private theorem eq_of_moments (hr : 0 < R) {u t : RelativeDegree.Circle → ℝ}
    (hu : MemLp u 2 arc) (ht : MemLp t 2 arc)
    (hm : ∀ φ, Test φ → ∀ i, moment R z i u φ = moment R z i t φ) :
    u =ᵐ[arc] t := by
  have he := rim_embedding hr z
  have hcoord (i : Fin 2) : ∀ᵐ p ∂arc, u p * p.val i = t p * p.val i := by
    let W (v : RelativeDegree.Circle → ℝ) :=
      Function.extend (wallPoint R z) (fun p => v p * p.val i) (fun _ => 0)
    have hp : MemLp (fun p : RelativeDegree.Circle => p.val i) 2 arc := by
      have hcont : Continuous (fun p : RelativeDegree.Circle => p.val i) := by fun_prop
      exact hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi (v : RelativeDegree.Circle → ℝ) (hv : MemLp v 2 arc) :
        Integrable (W v) (arc.map (wallPoint R z)) := by
      rw [he.integrable_map_iff]
      simp only [W, Function.comp_def, he.injective.extend_apply]
      exact hv.integrable_mul hp
    have hpair (v : RelativeDegree.Circle → ℝ) (φ : Space → ℝ) :
        (∫ x, φ x • W v x ∂arc.map (wallPoint R z)) = moment R z i v φ := by
      rw [he.integral_map]
      simp only [W, he.injective.extend_apply, smul_eq_mul, moment, mul_left_comm]
    have h : ∀ᵐ x ∂arc.map (wallPoint R z), W u x = W t x := by
      apply ae_eq_of_integral_contDiff_smul_eq
        (hi u hu).locallyIntegrable (hi t ht).locallyIntegrable
      intro φ hφ hφc
      rw [hpair, hpair, hm φ ⟨hφ, hφc⟩ i]
    simpa only [W, he.injective.extend_apply] using ae_of_ae_map he.measurable.aemeasurable h
  filter_upwards [ae_all_iff.mpr hcoord] with p hp
  have hn : p.val ≠ 0 := norm_ne_zero_iff.mp
    ((mem_sphere_zero_iff_norm.mp p.property).trans_ne one_ne_zero)
  obtain ⟨i, hi⟩ : ∃ i, p.val i ≠ 0 := by
    by_contra! h
    exact hn (by ext i; exact h i)
  exact mul_right_cancel₀ hi (hp i)

open Mixed

/-- After localization the bulk and disk pairings vanish. The two signed
rim contributions therefore balance, with one zero by the choice of end. -/
private theorem localized_balance (hr : 0 < R) (hl : 0 < L) (hc : RimTest R L)
    {b : Scalar} {t t₀ tL : RelativeDegree.Circle → ℝ} {g h : Plane → Coord}
    (hb : b.H1 (body R L)) (ht : MemLp t 2 arc) (hw : scalarWall R L b t)
    (h₀ : H1 R (fun y => b.tr (embed (0,y))) (fun y => g y 0) (fun y => g y 1) t₀)
    (hL : H1 R (fun y => b.tr (embed (L,y))) (fun y => h y 0) (fun y => h y 1) tL)
    (z : ℝ) (hz : z = 0 ∨ z = L) (φ : Space → ℝ) (hφ : Test φ) (i : Fin 2) :
    let ψ := fun (s : ℝ) (x : Space) => if s = z then φ x else 0
    moment R 0 i t₀ (ψ 0) - moment R 0 i t (ψ 0) =
      moment R L i tL (ψ L) - moment R L i t (ψ L) := by
  intro ψ
  obtain ⟨f, hf, hrim, hgrad, hdisk⟩ := hc z hz φ hφ
  have hbulk : Tendsto (fun n => tested R L (f n) b i.castSucc) atTop (𝓝 0) := by
    simpa only [tested, sub_zero] using
      (hgrad 2 _ (grad_lp hb i.castSucc)).sub (hgrad i.castSucc _ (grad_lp hb 2))
  have hbot := hdisk 0 (.inl rfl) _ (face_grad_lp (g := g) h₀ i)
  have htop := hdisk L (.inr rfl) _ (face_grad_lp (g := h) hL i)
  have hlim := hbulk.sub (htop.sub hbot)
  simp only [sub_zero] at hlim
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp ?_).resolve_left hr.ne'
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim ?_
  filter_upwards with n
  rw [tested_eq hr hl hb (hf n) i, wall_eq hl (hf n) ht hw i,
    eq_sub_of_add_eq (disk_parts hr (hf n) (b := b) (g := h) hL i),
    eq_sub_of_add_eq (disk_parts hr (hf n) (b := b) (g := g) h₀ i)]
  unfold moment
  simp_rw [hrim n 0 (.inl rfl), hrim n L (.inr rfl)]
  dsimp only [ψ]
  ring

/-- The disk traces at both ends agree almost everywhere with the
height-independent lateral trace. -/
theorem commonRim (hr : 0 < R) (hl : 0 < L) (hc : RimTest R L) : CommonRim R L := by
  intro b t t₀ tL g h hb ht hw h₀ hL
  have hbal := localized_balance hr hl hc hb ht hw (g := g) (h := h) h₀ hL
  obtain ⟨_, _, _, _, _, _, _, ht₀⟩ := h₀
  obtain ⟨_, _, _, _, _, _, _, htL⟩ := hL
  constructor
  · apply eq_of_moments (z := 0) hr ht₀.1 ht
    intro φ hφ i
    simpa [moment, hl.ne', sub_eq_zero] using hbal 0 (.inl rfl) φ hφ i
  · apply eq_of_moments (z := L) hr htL.1 ht
    intro φ hφ i
    simpa [moment, hl.ne, sub_eq_zero] using (hbal L (.inr rfl) φ hφ i).symm

end Nematic.Cylinder
