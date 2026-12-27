-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.RadialWitnessEnergy

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Real
open scoped Topology Matrix ContDiff
namespace Nematic.RadialWitness

open Global PhysicalScale

/-!
## Strict radial stability does not imply general stationarity

All four moduli and the susceptibility are one. Choose the chirality and
field once, from the polar angle, and keep them fixed as either parameter
varies. Dilation has a strict minimum at one. Increasing the azimuthal
frequency from one lowers the same physical energy to first order.
-/

def A (θ : Space → ℝ) := (D θ + I θ) / 2
def q₀ (θ : Space → ℝ) := (D θ + I θ) / I θ
def H (θ : Space → ℝ) := √(q₀ θ)

/-- Energy along the actual family of pulled-back directors. -/
def dilation (θ : Space → ℝ) := radial (field θ 1) 1 1 1 (q₀ θ) 1 (H θ)

/-- Energy along the smooth family that varies the frequency only. -/
def frequency (θ : Space → ℝ) (w : ℝ) := delta (field θ w) 1 1 1 (q₀ θ) 1 (H θ)

variable {θ : Space → ℝ}

theorem A_pos (h : Angle θ) : 0 < A θ := half_pos (add_pos (D_pos h) (I_pos h))

theorem q₀_pos (h : Angle θ) : 0 < q₀ θ :=
  div_pos (add_pos (D_pos h) (I_pos h)) (I_pos h)

theorem H_sq (h : Angle θ) : H θ ^ 2 = q₀ θ := sq_sqrt (q₀_pos h).le

theorem q₀_mul (h : Angle θ) : q₀ θ * I θ = D θ + I θ :=
  div_mul_cancel₀ _ (I_pos h).ne'

/-- The undeformed energy triple, realized by the physical director. -/
theorem triple (h : Angle θ) :
    E₂ (field θ 1) 1 1 1 = A θ ∧
    E₁ (field θ 1) 1 (q₀ θ) = -2 * A θ ∧
    E₀ (field θ 1) 1 (H θ) = A θ := by
  rw [elastic_eq h.smooth h.compact, chiral_eq h.smooth h.compact, aligning_eq, H_sq h]
  unfold A
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination -q₀_mul h
  · linear_combination q₀_mul h / 2

theorem dilation_stationary (h : Angle θ) : HasDerivAt (dilation θ) 0 1 := by
  obtain ⟨h₂, h₁, h₀⟩ := triple h
  have hd := radial_derivative (field θ 1) 1 1 1 (q₀ θ) 1 (H θ)
  rw [h₂, h₁, h₀, show -A θ - 2 * (-2 * A θ) - 3 * A θ = 0 by ring] at hd
  exact hd

/-- The example satisfies the hypotheses and conclusions of the compact
branch of Theorem 3(b), including admissibility of all positive dilations. -/
theorem radial_laws (h : Angle θ) :
    Conclusions (field θ 1) 1 1 1 (q₀ θ) 1 (H θ) :=
  soliton_compact (homogeneous h.smooth h.compact 1) h.compact.isCompact
    (Eventually.of_forall (axial_outside θ 1)) zero_lt_one
    ((A_pos h).trans_eq (triple h).1.symm) (dilation_stationary h)

theorem dilation_second (h : Angle θ) : deriv (deriv (dilation θ)) 1 = 2 * A θ := by
  obtain ⟨h₂, _, h₀⟩ := triple h
  rw [dilation, (radial_laws h).second, h₂, h₀]
  ring

theorem dilation_strict (h : Angle θ) :
    ∀ᶠ a in 𝓝[≠] (1 : ℝ), dilation θ 1 < dilation θ a := by
  apply (radial_laws h).strict.mpr
  rw [(triple h).1, (triple h).2.2]
  linarith [A_pos h]

/-- In fact this is a strict global minimum among positive dilations. -/
theorem dilation_eq (h : Angle θ) {a : ℝ} (ha : 0 < a) :
    dilation θ a = A θ * (a - 1) ^ 2 / a ^ 3 := by
  obtain ⟨h₂, h₁, h₀⟩ := triple h
  rw [dilation, (radial_laws h).scaling a ha, h₂, h₁, h₀]
  field_simp
  ring

theorem dilation_global (h : Angle θ) {a : ℝ} (ha : 0 < a) (hne : a ≠ 1) :
    dilation θ 1 < dilation θ a := by
  rw [dilation_eq h zero_lt_one, dilation_eq h ha, sub_self, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_div]
  exact div_pos (mul_pos (A_pos h) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (by positivity)

/-- The value at frequency one is zero, and the linear term in w − 1
is strictly negative for every nontrivial compact polar angle. -/
theorem frequency_eq (h : Angle θ) (w : ℝ) :
    frequency θ w = (w - 1) * ((w - 1) * I θ / 2 - D θ) := by
  rw [frequency, frequency_energy h.smooth h.compact, H_sq h]
  linear_combination (1 / 2 - w) * q₀_mul h

theorem frequency_derivative (h : Angle θ) : HasDerivAt (frequency θ) (-D θ) 1 := by
  rw [funext (frequency_eq h)]
  have hd := (hasDerivAt_id' (1 : ℝ)).sub_const 1
  simpa using hd.fun_mul (((hd.mul_const (I θ)).div_const 2).sub_const (D θ))

theorem frequency_lowers (h : Angle θ) {w : ℝ} (hw : 1 < w)
    (hw' : w < 1 + 2 * D θ / I θ) : frequency θ w < frequency θ 1 := by
  rw [frequency_eq h, frequency_eq h, sub_self, zero_mul]
  apply mul_neg_of_pos_of_neg (sub_pos.mpr hw)
  have hp := (lt_div_iff₀ (I_pos h)).mp (show w - 1 < 2 * D θ / I θ by linarith)
  linarith

theorem frequency_descent (h : Angle θ) :
    ∀ᶠ w in 𝓝[>] (1 : ℝ), frequency θ w < frequency θ 1 := by
  have hp : 1 < 1 + 2 * D θ / I θ :=
    lt_add_of_pos_right _ (div_pos (mul_pos two_pos (D_pos h)) (I_pos h))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with w hw hw'
  exact frequency_lowers h hw hw'

theorem frequency_not_localMin (h : Angle θ) : ¬ IsLocalMin (frequency θ) 1 := by
  intro hm
  exact (neg_lt_zero.mpr (D_pos h)).ne (hm.hasDerivAt_eq_zero (frequency_derivative h))

/-! The smooth perturbations can also be made arbitrarily small in the
strong H¹ sense. The difference of the directors is square integrable
even though neither director is square integrable on the whole space. -/

/-- Integrand for the squared H¹ norm of the difference in laboratory coordinates. -/
def difference (d e : Director) (x : Space) : ℝ :=
  (∑ i, (d.n x i - e.n x i) ^ 2) + frob (d.G x - e.G x)

theorem gradient_outside (θ : Space → ℝ) (w : ℝ) (x : Space) (hx : x ∉ tsupport θ) :
    (field θ w).G x = 0 := by
  rw [field_G]
  ext i j
  fin_cases i <;> simp [jac, slope, image_eq_zero_of_notMem_tsupport hx,
    fderiv_of_notMem_tsupport ℝ hx]

private theorem difference_zero (θ : Space → ℝ) (w : ℝ) (x : Space)
    (hx : x ∉ tsupport θ) : difference (field θ w) (field θ 1) x = 0 := by
  simp [difference, axial_outside θ _ x hx, gradient_outside θ _ x hx, frob]

private theorem continuous_gradient (hs : ContDiff ℝ ∞ θ) (i j : Fin 3) :
    Continuous (fun p : ℝ × Space => (field θ p.1).G p.2 i j) := by
  have ht : Continuous (fun p : ℝ × Space => θ p.2) := hs.continuous.comp continuous_snd
  have hg : Continuous (fun p : ℝ × Space => slope θ p.2 j) :=
    ((hs.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axisVector j))).comp
      continuous_snd
  have hz : Continuous (fun p : ℝ × Space => p.1 * p.2 2) :=
    continuous_fst.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_snd)
  simp only [field_G]
  fin_cases i <;> simp [jac] <;> fun_prop

private theorem continuous_difference (hs : ContDiff ℝ ∞ θ) :
    Continuous (fun p : ℝ × Space => difference (field θ p.1) (field θ 1) p.2) := by
  have hfix : Continuous (fun p : ℝ × Space => ((1 : ℝ), p.2)) :=
    continuous_const.prodMk continuous_snd
  have hn (i : Fin 3) : Continuous (fun p : ℝ × Space => (field θ p.1).n p.2 i) :=
    (continuous_apply i).comp (smooth_family hs).continuous
  simp only [difference, frob, Matrix.sub_apply]
  refine Continuous.add (continuous_finsetSum _ fun i _ => ?_)
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  · exact ((hn i).sub ((hn i).comp hfix)).pow 2
  · have hg := continuous_gradient hs i j
    exact (hg.sub (hg.comp hfix)).pow 2

theorem difference_integrable (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (w : ℝ) :
    Integrable (difference (field θ w) (field θ 1)) := by
  have hp : Continuous (fun x : Space => (w, x)) := continuous_const.prodMk continuous_id
  have hd : Continuous (difference (field θ w) (field θ 1)) := by
    simpa only [Function.comp_def] using (continuous_difference hs).comp hp
  apply hd.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc.isCompact
  intro x hx
  exact Classical.byContradiction fun h => hx (difference_zero θ w x h)

/-- Strong H¹ convergence along the frequency path. -/
theorem h1_tendsto (hs : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) :
    Tendsto (fun w => ∫ x, difference (field θ w) (field θ 1) x) (𝓝 1) (𝓝 0) := by
  have hd : Continuous (fun w => ∫ x, difference (field θ w) (field θ 1) x) := by
    apply continuousOn_univ.mp
    exact continuousOn_integral_of_compact_support
      (f := fun w => difference (field θ w) (field θ 1)) hc.isCompact
      (continuous_difference hs).continuousOn (fun w x _ => difference_zero θ w x)
  simpa [difference, frob] using hd.tendsto 1

/-- Arbitrarily small perturbations with the same compact support bound
strictly lower the excess. The material parameters do not change. -/
theorem lower_nearby (h : Angle θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ Ioo 1 (1 + ε), (∫ x, difference (field θ w) (field θ 1) x) < ε ^ 2 ∧
      frequency θ w < frequency θ 1 := by
  have ht := (h1_tendsto h.smooth h.compact).mono_left
    (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
  have hi : ∀ᶠ w in 𝓝[>] (1 : ℝ), w ∈ Ioo 1 (1 + ε) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_add_of_pos_right 1 hε))] with w hw hw'
    exact ⟨hw, hw'⟩
  exact (hi.and ((ht.eventually (gt_mem_nhds (pow_pos hε 2))).and (frequency_descent h))).exists

/-- A physical counterexample to sufficiency of the dilation test under
radial stationarity. The comparison path has a common compact support
bound, a nonzero first variation, and lower energies arbitrarily close in H¹. -/
structure Witness (path : ℝ → Director) (K : Set Space) (q B : ℝ) : Prop where
  parameters : 0 < q ∧ B ^ 2 = q
  compact : IsCompact K
  smooth : ContDiff ℝ ∞ (fun p : ℝ × Space => (path p.1).n p.2)
  exterior : ∀ w x, x ∉ K → (path w).n x = axial 1
  physical : ∀ w, Genuine (path w) ∧ Homogeneous (path w) ∧ Decay (path w) 1 q 1 B
  positive : 0 < E₂ (path 1) 1 1 1
  laws : Conclusions (path 1) 1 1 1 q 1 B
  curvature : 0 < deriv (deriv (radial (path 1) 1 1 1 q 1 B)) 1
  strict : ∀ a > 0, a ≠ 1 →
    radial (path 1) 1 1 1 q 1 B 1 < radial (path 1) 1 1 1 q 1 B a
  descending : deriv (fun w => delta (path w) 1 1 1 q 1 B) 1 < 0
  nearby : ∀ ε > 0, ∃ w ∈ Ioo 1 (1 + ε),
    Integrable (difference (path w) (path 1)) ∧
    (∫ x, difference (path w) (path 1) x) < ε ^ 2 ∧
    delta (path w) 1 1 1 q 1 B < delta (path 1) 1 1 1 q 1 B

theorem witness (h : Angle θ) : Witness (field θ) (tsupport θ) (q₀ θ) (H θ) where
  parameters := ⟨q₀_pos h, H_sq h⟩
  compact := h.compact.isCompact
  smooth := smooth_family h.smooth
  exterior := axial_outside θ
  physical w := ⟨genuine h.smooth w, homogeneous h.smooth h.compact w,
    decay h.smooth h.compact w _ _ _ _⟩
  positive := (A_pos h).trans_eq (triple h).1.symm
  laws := radial_laws h
  curvature := (mul_pos two_pos (A_pos h)).trans_eq (dilation_second h).symm
  strict _ ha hne := dilation_global h ha hne
  descending := (frequency_derivative h).deriv.trans_lt (neg_lt_zero.mpr (D_pos h))
  nearby ε hε := by
    obtain ⟨w, hw, hi, he⟩ := lower_nearby h hε
    exact ⟨w, hw, difference_integrable h.smooth h.compact w, hi, he⟩

variable {path : ℝ → Director} {K : Set Space} {q B : ℝ}

/-- Stationarity already fails along this single smooth compact variation. -/
theorem Witness.not_stationary (h : Witness path K q B) :
    ¬ HasDerivAt (fun w => delta (path w) 1 1 1 q 1 B) 0 1 :=
  fun hd => h.descending.ne hd.deriv

/-- Even testing only smooth directors fixed outside the very same
compact set rules out a local minimum in the strong H¹ topology. -/
theorem Witness.no_H1_minimum (h : Witness path K q B) :
    ¬ ∃ ε > 0, ∀ e : Director, ContDiff ℝ ∞ e.n → Genuine e → Homogeneous e →
      (∀ x ∉ K, e.n x = axial 1) → Integrable (difference e (path 1)) →
      (∫ x, difference e (path 1) x) < ε ^ 2 →
      delta (path 1) 1 1 1 q 1 B ≤ delta e 1 1 1 q 1 B := by
  rintro ⟨ε, hε, hm⟩
  obtain ⟨w, _, hi, hl, he⟩ := h.nearby ε hε
  have hp : ContDiff ℝ ∞ (fun x : Space => (w, x)) := contDiff_const.prodMk contDiff_id
  have hs : ContDiff ℝ ∞ (path w).n := by
    simpa only [Function.comp_def] using h.smooth.comp hp
  exact he.not_ge (hm (path w) hs (h.physical w).1 (h.physical w).2.1 (h.exterior w) hi hl)

/-- The final parenthesis of 3(b) for an explicit smooth compact bump.
Radial stationarity holds, while Euler–Lagrange stationarity under
arbitrary smooth compact variations fails. -/
theorem counterexample : Witness (field bump) (tsupport ⇑bump) (q₀ bump) (H bump) :=
  witness bump_angle

end Nematic.RadialWitness
