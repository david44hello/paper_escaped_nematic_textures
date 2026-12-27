-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Tilt
public import Nematic.Trial

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

theorem tilt_instability {D : Body} (K W H lam : ℝ) (hk : 0 < K) (h : K*lam < H)
    (strong : Prop) (hc : Published.Chain D)
    (he : Published.Eigenmode D (W/K) lam strong) :
    ∃ d : Director, d.H1 D ∧ FiniteJet D.μ d.jet ∧ (strong → d.strong D) ∧
      d.total D K K K K W H < 0 := by
  obtain ⟨f, hf, hm, ht, hmode⟩ := he
  have hl := sine_mass_limit D.μ f.val hf.1.aestronglyMeasurable hf.1.integrable_sq
  have hb := sine_mass_limit D.σ f.tr hf.2.1.aestronglyMeasurable hf.2.1.integrable_sq
  have hl' : Tendsto (fun a => (tilted f a).total D K K K K W H / a^2)
      (𝓝[>] 0) (𝓝 (K/2 * f.cost D + W/2 * f.wall D - H/2 * f.mass D)) := by
    have v := ((tendsto_const_nhds (x := K/2 * f.cost D)).add
      (hb.const_mul (W/2))).sub (hl.const_mul (H/2))
    refine v.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hn : a ≠ (0:ℝ) := ne_of_gt ha
    rw [tilt_total]
    field_simp
  have heq : K * f.cost D + W * f.wall D = K*lam*f.mass D := by
    have v := congrArg (K * ·) hmode
    rw [mul_add, ← mul_assoc K (W/K), mul_div_cancel₀ _ hk.ne', ← mul_assoc K lam] at v
    exact v
  have hneg : K/2 * f.cost D + W/2 * f.wall D - H/2 * f.mass D < 0 := by
    linarith [mul_lt_mul_of_pos_right h hm]
  obtain ⟨a, ha, hlt⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a)
    (hl'.eventually (gt_mem_nhds hneg))).exists
  refine ⟨tilted f a, tilt_H1 hf hc a, tilt_finite hf hc a,
    fun p => tilt_strong (ht p) a, ?_⟩
  simpa using (div_lt_iff₀ (sq_pos_of_pos ha)).mp hlt

theorem kpw_equal (K : ℝ) : kpw K K K K = K := by
  have heq : 2*K-K = K := by ring
  simp [kpw, heq]

theorem kmin_equal (K : ℝ) : kmin K K K = K := by simp [kmin]

/-- Equality of the physical and trial definitions at zero tilt. -/
theorem untilted (D : Body) (f : Scalar) (K W H : ℝ) :
    (tilted f 0).total D K K K K W H = 0 := by
  simp [tilt_total]

end Nematic
