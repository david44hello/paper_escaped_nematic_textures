-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Sphere
public import Nematic.Connections

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped RealInnerProductSpace Matrix
namespace Sphere

theorem square_data : square.neutral ∧ square.moment = 0 := by
  change (∑ i : Fin 4, (![1,1,-1,-1] : Fin 4 → ℤ) i) = 0 ∧
    (∑ i : Fin 4, (((![1,1,-1,-1] : Fin 4 → ℤ) i) : ℝ) •
      ![(0:Space),axis 0 + axis 1,axis 0,axis 1] i) = 0
  simp [Fin.sum_univ_succ]
  abel

theorem square_eval (f : Space → ℝ) :
    square.eval f = f 0 + f (axis 0 + axis 1) - f (axis 0) - f (axis 1) := by
  change (∑ i : Fin 4, (((![1,1,-1,-1] : Fin 4 → ℤ) i) : ℝ) *
    f (![0,axis 0 + axis 1,axis 0,axis 1] i)) = _
  simp [Fin.sum_univ_succ]
  ring

theorem square_dist (i : Fin 3) : dist (0 : Space) (axis i) = 1 := by simp [axis]

/-- Distance to the two negative vertices is a maximizing Lipschitz test.
The common length thus agrees with the dual definition in Theorem 1(c). -/
theorem dual_length : square.length = Lmin := by
  let a := axis 0
  let b := axis 1
  have ha : dist (a+b) b = 1 := by simp [a, b, dist_eq_norm, axis]
  have hb : dist (a+b) a = 1 := by simp [a, b, dist_eq_norm, axis]
  have h : IsGreatest {r : ℝ | ∃ f : Space → ℝ, LipschitzWith 1 f ∧ r = square.eval f} 2 := by
    constructor
    · let f := fun x => min (dist x a) (dist x b)
      have hf : LipschitzWith 1 f := by
        apply LipschitzWith.mk_one
        intro x y
        rw [Real.dist_eq]
        exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
          (by rw [← Real.dist_eq]; exact dist_dist_dist_le_left _ _ _)
          (by rw [← Real.dist_eq]; exact dist_dist_dist_le_left _ _ _))
      refine ⟨f, hf, ?_⟩
      rw [square_eval]
      change 2 = f 0 + f (a+b) - f a - f b
      have h0 : f 0 = 1 := by simp [f, a, b, square_dist]
      have h1 : f (a+b) = 1 := by simp [f, ha, hb]
      have h2 : f a = 0 := by simp [f, dist_nonneg]
      have h3 : f b = 0 := by simp [f, dist_nonneg]
      rw [h0,h1,h2,h3]
      norm_num
    · rintro _ ⟨f,hf,rfl⟩
      have h0 := hf.dist_le_mul 0 a
      have h1 := hf.dist_le_mul (a+b) b
      rw [Real.dist_eq, show dist 0 a = 1 from square_dist _, NNReal.coe_one, one_mul] at h0
      rw [Real.dist_eq, ha, NNReal.coe_one, one_mul] at h1
      rw [square_eval]
      change f 0 + f (a+b) - f a - f b ≤ 2
      linarith [(abs_le.mp h0).2, (abs_le.mp h1).2]
  rw [Lmin_eq]
  exact h.csSup_eq

/-- For the alternating unit square the matching and dual lengths are both 2.
At every positive bend the same length normalizes the integrated cost. -/
theorem square_normalization {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    square.length = 2 ∧ Lmin = 2 ∧
    (⨅ σ : Matching, ∫ p, cost (gamma m k p) σ ∂area) =
      4 * π * keff m k * square.length ∧ 0 < 4 * π * keff m k * square.length := by
  rw [dual_length, min_integral]
  exact ⟨Lmin_eq, Lmin_eq, rfl, denominator_pos hm hk.le⟩

/-- Rotational invariance gives the cost of any one edge, including zero. -/
theorem gamma_integral (m b : ℝ) (v : Space) :
    (∫ p, gamma m b p v ∂area) = 4 * π * keff m b * ‖v‖ := by
  let w := ‖v‖ • axis 0
  let e := (ℝ ∙ (w - v))ᗮ.reflection
  have hw : ‖w‖ = ‖v‖ := by simp [w, norm_smul, axis]
  have he : e w = v := Submodule.reflection_sub hw
  have hγ (p : Point) : gamma m b (act e p) v = weightW m b (coord 0 p) * ‖v‖ := by
    have hinner : ⟪(act e p).val, v⟫ = ‖v‖ * coord 0 p := by
      change ⟪e p.val, v⟫ = _
      calc
        _ = ⟪e p.val, e w⟫ := by rw [he]
        _ = ⟪p.val, w⟫ := e.inner_map_map _ _
        _ = _ := by simp [w, axis, coord, inner_smul_right, EuclideanSpace.inner_single_right]
    unfold gamma weightW
    rw [hinner]
    rw [show m^2 * (‖v‖ * coord 0 p)^2 + m*b * (‖v‖^2 - (‖v‖ * coord 0 p)^2) =
        m * (b + (m - b) * coord 0 p ^ 2) * ‖v‖ ^ 2 by ring,
      Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hc : Continuous (fun p => gamma m b p v) := by unfold gamma; fun_prop
  rw [← integral_act e hc]
  simp_rw [hγ]
  rw [integral_mul_const, integral_weight]

end Sphere

end Nematic
