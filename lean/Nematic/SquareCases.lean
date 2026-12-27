-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Fiber
public import Nematic.SquareCasesDual

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology RealInnerProductSpace

namespace Nematic.Sphere

/-! Section 8. A fixed matching of two finite lists of unit charges.
Repeated positions encode integer multiplicities. The parameter k denotes K₃. -/

variable {ι : Type*} [Fintype ι]

theorem pairingLength_attained (x y : ι → Space) :
    ∃ σ, pairingCost x y (fun v => ‖v‖) σ = pairingLength x y := by
  classical
  exact Finite.ciInf_mem (pairingCost x y (fun v => ‖v‖))

theorem pairingCharges_neutral (x y : ι → Space) : (pairingCharges x y).neutral := by
  unfold Charges.neutral pairingCharges
  rw [← Equiv.sum_comp (Fintype.equivFin (ι ⊕ ι)), Fintype.sum_sum_type]
  simp

theorem pairingCharges_eval (x y : ι → Space) (f : Space → ℝ) :
    (pairingCharges x y).eval f = ∑ i, (f (x i) - f (y i)) := by
  unfold Charges.eval pairingCharges
  rw [← Equiv.sum_comp (Fintype.equivFin (ι ⊕ ι)), Fintype.sum_sum_type]
  simp [Finset.sum_add_distrib, sub_eq_add_neg]

private theorem length_cost (x y : ι → Space) (σ : Equiv.Perm ι) :
    pairingCost x y (fun v => ‖v‖) σ = ∑ i, dist (x i) (y (σ i)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [dist_comm, dist_eq_norm]

/-- The Euclidean matching minimum is exactly the Lipschitz supremum in
Theorem 1(c). The evaluation hypothesis allows for combining coincident charges. -/
theorem pairingLength_eq_dual (x y : ι → Space) (c : Charges)
    (heval : ∀ f : Space → ℝ, c.eval f = ∑ i, (f (x i) - f (y i))) :
    pairingLength x y = c.length := by
  classical
  obtain ⟨σ, hσ⟩ := pairingLength_attained x y
  have hopt (τ : Equiv.Perm ι) :
      ∑ i, dist (x i) (y (σ i)) ≤ ∑ i, dist (x i) (y (σ (τ i))) := by
    rw [← length_cost x y σ, hσ]
    exact (ciInf_le (finite_range _).bddBelow (τ.trans σ)).trans_eq (length_cost x y (τ.trans σ))
  have he (f : Space → ℝ) : c.eval f = ∑ i, (f (x i) - f (y (σ i))) := by
    rw [heval, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp σ (fun i => f (y i))]
  have hmax : IsGreatest {r : ℝ | ∃ f : Space → ℝ, LipschitzWith 1 f ∧ r = c.eval f}
      (pairingLength x y) := by
    constructor
    · obtain ⟨f, hf, hs⟩ := exists_matching_test x (fun i => y (σ i)) hopt
      refine ⟨f, hf, ?_⟩
      rw [← hσ, length_cost, he]
      exact Finset.sum_congr rfl fun i _ => (hs i).symm
    · rintro _ ⟨f, hf, rfl⟩
      rw [he, ← hσ, length_cost]
      apply Finset.sum_le_sum
      intro i _
      have hi := hf.dist_le_mul (x i) (y (σ i))
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at hi
      exact (abs_le.mp hi).2
  exact hmax.csSup_eq.symm

theorem pairingCharges_length (x y : ι → Space) :
    (pairingCharges x y).length = pairingLength x y :=
  (pairingLength_eq_dual x y _ (pairingCharges_eval x y)).symm

theorem continuous_pairingCost (x y : ι → Space) (m k : ℝ) (σ : Equiv.Perm ι) :
    Continuous (fun p => pairingCost x y (gamma m k p) σ) := by
  unfold pairingCost gamma
  fun_prop

/-- Integrate one fixed matching by rotating each displacement separately. -/
theorem integral_pairingCost (x y : ι → Space) (m k : ℝ) (σ : Equiv.Perm ι) :
    (∫ p, pairingCost x y (gamma m k p) σ ∂area) =
      4 * π * keff m k * pairingCost x y (fun v => ‖v‖) σ := by
  unfold pairingCost
  rw [integral_finsetSum, Finset.mul_sum]
  · simp_rw [gamma_integral]
  · intro i _
    apply integrable
    unfold gamma
    fun_prop

theorem continuous_pairingMin (x y : ι → Space) (m k : ℝ) :
    Continuous (pairingMin x y m k) := by
  classical
  unfold pairingMin
  simpa only [Finset.inf'_univ_eq_ciInf] using
    (Continuous.finset_inf'_apply
      (f := fun σ p => pairingCost x y (gamma m k p) σ) Finset.univ_nonempty
      (fun σ _ => continuous_pairingCost x y m k σ))

theorem pairingMin_le (x y : ι → Space) (m k : ℝ) (p : Point) (σ : Equiv.Perm ι) :
    pairingMin x y m k p ≤ pairingCost x y (gamma m k p) σ := by
  classical
  exact ciInf_le (finite_range _).bddBelow σ

/-- Equality in the integral bound for a given matching detects exactly
when that matching minimizes almost everywhere. -/
theorem integral_pairingMin_eq_cost_iff (x y : ι → Space) (m k : ℝ) (σ : Equiv.Perm ι) :
    (∫ p, pairingMin x y m k p ∂area) =
      4 * π * keff m k * pairingCost x y (fun v => ‖v‖) σ ↔
    ∀ᵐ p ∂area, pairingMin x y m k p = pairingCost x y (gamma m k p) σ := by
  rw [← integral_pairingCost]
  exact integral_eq_iff_of_ae_le (integrable (continuous_pairingMin x y m k))
    (integrable (continuous_pairingCost x y m k σ))
    (Eventually.of_forall fun p => pairingMin_le x y m k p σ)

/-- A continuous nonnegative cost difference of zero integral vanishes on
the whole sphere because every nonempty relatively open set has positive area. -/
theorem integral_pairingMin_eq_cost_iff_forall (x y : ι → Space) (m k : ℝ) (σ : Equiv.Perm ι) :
    (∫ p, pairingMin x y m k p ∂area) =
      4 * π * keff m k * pairingCost x y (fun v => ‖v‖) σ ↔
    ∀ p : Point, pairingMin x y m k p = pairingCost x y (gamma m k p) σ := by
  rw [integral_pairingMin_eq_cost_iff]
  constructor
  · intro h p
    exact congrFun (Measure.eq_of_ae_eq h (continuous_pairingMin _ _ _ _)
      (continuous_pairingCost _ _ _ _ _)) p
  · exact Eventually.of_forall

theorem integral_pairingMin_le (x y : ι → Space) (m k : ℝ) :
    (∫ p, pairingMin x y m k p ∂area) ≤ 4 * π * keff m k * pairingLength x y := by
  obtain ⟨τ, hτ⟩ := pairingLength_attained x y
  rw [← hτ, ← integral_pairingCost]
  exact integral_mono (integrable (continuous_pairingMin x y m k))
    (integrable (continuous_pairingCost x y m k τ)) (fun p => pairingMin_le x y m k p τ)

/-- Section 8. The integral of the fiberwise minimum equals 4π K_eff L_min
exactly when a single permutation is optimal almost everywhere. Ties are allowed. -/
theorem integral_pairingMin_eq_iff (x y : ι → Space) (m k : ℝ) :
    (∫ p, pairingMin x y m k p ∂area) = 4 * π * keff m k * pairingLength x y ↔
    ∃ σ : Equiv.Perm ι, ∀ᵐ p ∂area,
      pairingMin x y m k p = pairingCost x y (gamma m k p) σ := by
  classical
  constructor
  · intro h
    obtain ⟨τ, hτ⟩ := pairingLength_attained x y
    exact ⟨τ, (integral_pairingMin_eq_cost_iff x y m k τ).mp (by rw [hτ, h])⟩
  · rintro ⟨σ, hσ⟩
    refine le_antisymm (integral_pairingMin_le x y m k) ?_
    rw [(integral_pairingMin_eq_cost_iff x y m k σ).mpr hσ]
    have hn : 0 ≤ keff m k := cap_nonnegative m k 0 zero_le_one
    exact mul_le_mul_of_nonneg_left (ciInf_le (finite_range _).bddBelow σ) (by positivity)

/-- For physical constants any matching optimal in almost every fiber
also minimizes Euclidean length. -/
theorem length_of_ae_optimal (x y : ι → Space) {m k : ℝ} (hm : 0 < m) (hk : 0 ≤ k)
    (σ : Equiv.Perm ι) (hσ : ∀ᵐ p ∂area, pairingMin x y m k p = pairingCost x y (gamma m k p) σ) :
    pairingCost x y (fun v => ‖v‖) σ = pairingLength x y := by
  have hpos : 0 < 4 * π * keff m k := by
    have h := denominator_pos hm hk
    rw [Lmin_eq] at h
    linarith
  apply mul_left_cancel₀ hpos.ne'
  exact ((integral_pairingMin_eq_cost_iff x y m k σ).mpr hσ).symm.trans
    ((integral_pairingMin_eq_iff x y m k).mpr ⟨σ, hσ⟩)

/-- Section 8 with L_min given by the Lipschitz definition of Theorem 1(c). -/
theorem integral_pairingMin_eq_dual_iff (x y : ι → Space) (m k : ℝ)
    (_hm : 0 < m) (_hk : 0 < k) :
    (∫ p, pairingMin x y m k p ∂area) = 4 * π * keff m k * (pairingCharges x y).length ↔
    ∃ σ : Equiv.Perm ι, ∀ᵐ p ∂area,
      pairingMin x y m k p = pairingCost x y (gamma m k p) σ := by
  rw [pairingCharges_length, integral_pairingMin_eq_iff]

/-- A fixed optimal matching almost everywhere gives the full integral
for any signed system represented by these lists, in the dual normalization. -/
theorem integral_of_ae_optimal (x y : ι → Space) (m k : ℝ) (c : Charges)
    (heval : ∀ f : Space → ℝ, c.eval f = ∑ i, (f (x i) - f (y i)))
    (σ : Equiv.Perm ι) (hσ : ∀ᵐ p ∂area, ∀ τ : Equiv.Perm ι,
      pairingCost x y (gamma m k p) σ ≤ pairingCost x y (gamma m k p) τ) :
    (∫ p, pairingMin x y m k p ∂area) = 4 * π * keff m k * c.length := by
  rw [← pairingLength_eq_dual x y c heval, integral_pairingMin_eq_iff]
  refine ⟨σ, ?_⟩
  filter_upwards [hσ] with p hp
  exact le_antisymm (pairingMin_le x y m k p σ) (le_ciInf hp)

/-- If all positive units lie at one point, permuting the negative endpoints
does not change the cost. In particular ι = Bool gives the +2, −1, −1 case. -/
theorem integral_common_source (z : Space) (y : ι → Space) (m k : ℝ) :
    (∫ p, pairingMin (fun _ => z) y m k p ∂area) =
      4 * π * keff m k * pairingLength (fun _ => z) y := by
  apply (integral_pairingMin_eq_iff _ _ _ _).mpr
  refine ⟨Equiv.refl ι, Eventually.of_forall fun p => ?_⟩
  have heq (σ : Equiv.Perm ι) :
      pairingCost (fun _ => z) y (gamma m k p) σ = ∑ i, gamma m k p (y i - z) :=
    Equiv.sum_comp σ (fun i => gamma m k p (y i - z))
  simp [pairingMin, heq]

private theorem projection_sq_le (p : Point) (v : Space) :
    ⟪p.val, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h := abs_real_inner_le_norm p.val v
  rw [norm_one, one_mul] at h
  exact sq_le_sq.mpr (by rwa [abs_norm])

/-- The worst cost of the short edge does not exceed the best cost of
the long edge under these two squared-length comparisons. -/
theorem gamma_le_of_separation {m k : ℝ} (hm : 0 < m) (p : Point) {s l : Space}
    (h₁ : m * ‖s‖ ^ 2 ≤ k * ‖l‖ ^ 2) (h₂ : k * ‖s‖ ^ 2 ≤ m * ‖l‖ ^ 2) :
    gamma m k p s ≤ gamma m k p l := by
  apply Real.sqrt_le_sqrt
  have hs := projection_sq_le p s
  have hl := projection_sq_le p l
  rcases le_total k m with h | h
  · have h' := sub_nonneg.mpr h
    linarith only [mul_le_mul_of_nonneg_left h₁ hm.le,
      mul_nonneg (mul_nonneg hm.le h') (sub_nonneg.mpr hs),
      mul_nonneg (mul_nonneg hm.le h') (sq_nonneg ⟪p.val, l⟫)]
  · have h' := sub_nonneg.mpr h
    linarith only [mul_le_mul_of_nonneg_left h₂ hm.le,
      mul_nonneg (mul_nonneg hm.le h') (sq_nonneg ⟪p.val, s⟫),
      mul_nonneg (mul_nonneg hm.le h') (sub_nonneg.mpr hl)]

/-- A quantitative separation condition for any number of dipoles.
At each positive site, its designated edge beats every alternative even
with the two orientations chosen adversarially. -/
theorem integral_separated_dipoles (x y : ι → Space) {m k : ℝ} (hm : 0 < m)
    (hsep : ∀ i j, i ≠ j →
      m * ‖y i - x i‖ ^ 2 ≤ k * ‖y j - x i‖ ^ 2 ∧
      k * ‖y i - x i‖ ^ 2 ≤ m * ‖y j - x i‖ ^ 2) :
    (∫ p, pairingMin x y m k p ∂area) = 4 * π * keff m k * pairingLength x y := by
  apply (integral_pairingMin_eq_iff _ _ _ _).mpr
  refine ⟨Equiv.refl ι, Eventually.of_forall fun p => ?_⟩
  refine le_antisymm (pairingMin_le _ _ _ _ _ _) (le_ciInf fun σ => ?_)
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = σ i
  · simp [← hi]
  · exact gamma_le_of_separation hm p (hsep i (σ i) hi).1 (hsep i (σ i) hi).2

private theorem ratio_sq_iff {a b m k : ℝ} (ha : 0 < a) (hm : 0 < m) :
    (b / a) ^ 2 ≤ k / m ↔ m * b ^ 2 ≤ k * a ^ 2 := by
  rw [div_pow, div_le_div_iff₀ (by positivity) hm, mul_comm _ m]

private theorem aligned_fiber (m k : ℝ) {u v : Space} (hu : 0 < ‖u‖) (huv : ⟪u, v⟫ = 0) :
    ∃ p : Point, gamma m k p u = √(m ^ 2 * ‖u‖ ^ 2) ∧
      gamma m k p v = √(m * k * ‖v‖ ^ 2) := by
  let p : Point := ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu.ne'])⟩
  have h₁ : ⟪p.val, u⟫ = ‖u‖ := by
    change ⟪‖u‖⁻¹ • u, u⟫ = _
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hu.ne']
  have h₂ : ⟪p.val, v⟫ = 0 := by
    change ⟪‖u‖⁻¹ • u, v⟫ = _
    rw [real_inner_smul_left, huv, mul_zero]
  exact ⟨p, by simp [gamma, h₁], by simp [gamma, h₂]⟩

/-- For orthogonal edges the two worst-case tests are attained at the
directions parallel to the edges. Here u is the long edge and v the short one. -/
theorem gamma_le_all_iff {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {u v : Space}
    (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) (huv : ⟪u, v⟫ = 0) :
    (∀ p : Point, gamma m k p v ≤ gamma m k p u) ↔
    (‖v‖ / ‖u‖) ^ 2 ≤ k / m ∧ (‖v‖ / ‖u‖) ^ 2 ≤ m / k := by
  rw [ratio_sq_iff hu hm, ratio_sq_iff hu hk]
  constructor
  · intro h
    obtain ⟨p, hpu, hpv⟩ := aligned_fiber m k hu huv
    obtain ⟨q, hqv, hqu⟩ := aligned_fiber m k hv (show ⟪v, u⟫ = 0 by rw [real_inner_comm, huv])
    have hp := h p
    have hq := h q
    rw [hpu, hpv, Real.sqrt_le_sqrt_iff (by positivity)] at hp
    rw [hqv, hqu, Real.sqrt_le_sqrt_iff (by positivity)] at hq
    constructor
    · apply le_of_mul_le_mul_left _ hm
      linarith only [hq]
    · apply le_of_mul_le_mul_left _ hm
      linarith only [hp]
  · exact fun h p => gamma_le_of_separation hm p h.1 h.2

namespace Rectangle

variable (o u v : Space)

theorem along_u (c : Space → ℝ) (hc : ∀ w, c (-w) = c w) :
    pairingCost (pos o u v) (neg o u v) c (Equiv.refl Bool) = 2 * c u := by
  rw [pairingCost, Fintype.sum_bool]
  change c (o + v - (o + u + v)) + c (o + u - o) = _
  rw [show o + v - (o + u + v) = -u by abel, hc, add_sub_cancel_left, two_mul]

theorem along_v (c : Space → ℝ) (hc : ∀ w, c (-w) = c w) :
    pairingCost (pos o u v) (neg o u v) c Equiv.boolNot = 2 * c v := by
  rw [pairingCost, Fintype.sum_bool]
  change c (o + u - (o + u + v)) + c (o + v - o) = _
  rw [show o + u - (o + u + v) = -v by abel, hc, add_sub_cancel_left, two_mul]

theorem minimum_eq_iff (c : Space → ℝ) (hc : ∀ w, c (-w) = c w) :
    (⨅ σ, pairingCost (pos o u v) (neg o u v) c σ) =
      pairingCost (pos o u v) (neg o u v) c Equiv.boolNot ↔ c v ≤ c u := by
  have hb := (finite_range (pairingCost (pos o u v) (neg o u v) c)).bddBelow
  have h : pairingCost (pos o u v) (neg o u v) c Equiv.boolNot ≤
      pairingCost (pos o u v) (neg o u v) c (Equiv.refl Bool) ↔ c v ≤ c u := by
    rw [along_v o u v c hc, along_u o u v c hc, mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)]
  constructor
  · intro heq
    exact h.mp (heq ▸ ciInf_le hb (Equiv.refl Bool))
  · intro hle
    refine le_antisymm (ciInf_le hb _) (le_ciInf fun σ => ?_)
    rcases matchings σ with rfl | rfl
    · exact h.mpr hle
    · exact le_rfl

theorem length_eq (hle : ‖v‖ ≤ ‖u‖) :
    pairingLength (pos o u v) (neg o u v) = 2 * ‖v‖ :=
  ((minimum_eq_iff o u v _ norm_neg).mpr hle).trans (along_v o u v _ norm_neg)

/-- For any parallelogram, equality is equivalent to the short sides
costing no more than the long sides in every direction. -/
theorem integral_eq_iff (m k : ℝ) (hle : ‖v‖ ≤ ‖u‖) :
    (∫ p, pairingMin (pos o u v) (neg o u v) m k p ∂area) =
      4 * π * keff m k * pairingLength (pos o u v) (neg o u v) ↔
    ∀ p : Point, gamma m k p v ≤ gamma m k p u := by
  have hlen : pairingLength (pos o u v) (neg o u v) =
      pairingCost (pos o u v) (neg o u v) (fun w => ‖w‖) Equiv.boolNot :=
    (minimum_eq_iff o u v _ norm_neg).mpr hle
  rw [hlen, integral_pairingMin_eq_cost_iff_forall]
  exact forall_congr' fun p => minimum_eq_iff o u v _ (gamma_neg m k p)

/-- The two inequalities of Section 8 suffice even for oblique sides. -/
theorem integral_of_ratios {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hu : 0 < ‖u‖) (hle : ‖v‖ ≤ ‖u‖)
    (h₁ : (‖v‖ / ‖u‖) ^ 2 ≤ k / m) (h₂ : (‖v‖ / ‖u‖) ^ 2 ≤ m / k) :
    (∫ p, pairingMin (pos o u v) (neg o u v) m k p ∂area) =
      4 * π * keff m k * pairingLength (pos o u v) (neg o u v) :=
  (integral_eq_iff o u v m k hle).mpr fun p =>
    gamma_le_of_separation hm p ((ratio_sq_iff hu hm).mp h₁) ((ratio_sq_iff hu hk).mp h₂)

/-- For a rectangle with side lengths a = ‖u‖ ≥ b = ‖v‖ > 0 the two ratio
conditions are both necessary and sufficient, including their endpoints. -/
theorem integral_eq_iff_ratios {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hv : 0 < ‖v‖) (hle : ‖v‖ ≤ ‖u‖) (huv : ⟪u, v⟫ = 0) :
    (∫ p, pairingMin (pos o u v) (neg o u v) m k p ∂area) =
      4 * π * keff m k * pairingLength (pos o u v) (neg o u v) ↔
    (‖v‖ / ‖u‖) ^ 2 ≤ k / m ∧ (‖v‖ / ‖u‖) ^ 2 ≤ m / k :=
  (integral_eq_iff o u v m k hle).trans (gamma_le_all_iff hm hk (hv.trans_le hle) hv huv)

end Rectangle

/-- The alternating unit square in the finite matching notation, with the
paper's denominator expressed using the dual length of its signed charges. -/
theorem square_pairing_ratio_limit (m : ℝ) (hm : 0 < m) :
    Tendsto (fun k => (∫ p, pairingMin positive negative m k p ∂area) /
      (4 * π * keff m k * square.length)) (𝓝[>] 0) (𝓝 (2 - √2)) := by
  rw [dual_length]
  exact ratio_limit m hm

end Nematic.Sphere
