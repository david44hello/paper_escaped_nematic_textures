-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Extension
public import Nematic.Weighted

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology ContDiff Matrix InnerProductSpace

namespace Nematic.Extension

open Cylinder Flux RelativeDegree Nematic.Pullback
open Box (Dirichlet diff diff_smooth)

/-! # Continuous sphere-valued maps have no distributional charge

On a patch with latitude greater than 1/2, the ordinary pairing coincides
with one weighted by an odd continuous function of latitude. Zero-mean
polynomials approximate that weight, and each polynomial pairing vanishes
by the exact two-form identity in `Pullback.cross_test`.

A compact cutoff makes the coordinates available as zero-boundary
potentials. The weak product rule then suffices for all the polynomial
potentials and for differentiating the unit-length constraint. Finally,
compact induction splits an arbitrary test across such patches. -/

namespace BCL

variable {K U : Set Space} {f k : Space → ℝ} {g l : Space → Coord}

private structure Potential (K : Set Space) (f : Space → ℝ) (g : Space → Coord) : Prop where
  compact : IsCompact K
  cont : ContinuousOn f K
  weak : Dirichlet K f g 0

private theorem mul_cont {b : Space → ℝ} (hK : IsCompact K)
    (ha : MemLp f 2 (volume.restrict K)) (hb : ContinuousOn b K) :
    MemLp (fun x => f x * b x) 2 (volume.restrict K) := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hb
  apply ha.of_le_mul (c := C) (ha.aestronglyMeasurable.mul
    (hb.aestronglyMeasurable hK.measurableSet))
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [Pi.mul_apply, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

/-- Test the weak equation for f against the product of k and a smooth
test. `Mixed.extend_test` justifies the nonsmooth factor k. -/
private theorem Potential.mul (hf : Potential K f g) (hk : Potential K k l) :
    Potential K (fun x => f x * k x) (fun x i => g x i * k x + l x i * f x) := by
  have hK := hf.compact
  let D : Mixed.Domain := ⟨K,hK.measurableSet,hK.isBounded⟩
  refine ⟨hK, hf.cont.mul hk.cont, mul_cont hK hf.weak.1 hk.cont, fun i =>
    (mul_cont hK (hf.weak.2.1 i) hk.cont).add (mul_cont hK (hk.weak.2.1 i) hf.cont), ?_⟩
  intro φ hφ hs i
  let A := fun x => f x * diff φ i x + g x i * φ x
  let B := fun x => f x * φ x
  have ha : Mixed.Square A := (mul_cont hK hf.weak.1
    (diff_smooth hφ i).continuous.continuousOn).add
      (mul_cont hK (hf.weak.2.1 i) hφ.continuous.continuousOn)
  have hb : Mixed.Square B := mul_cont hK hf.weak.1 hφ.continuous.continuousOn
  have hh (ψ : Space → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) :
      (∫ x in K, A x * ψ x) + (∫ x in K, B x * diff ψ i x) =
        (∫ x in K, (0 : ℝ) * diff ψ i x) := by
    refine (integral_add (ha.integrable_mul (Mixed.square_on_ball hψ.continuous))
      (hb.integrable_mul (Mixed.square_on_ball (diff_smooth hψ i).continuous))).symm.trans ?_
    simp only [zero_mul, integral_zero]
    refine Eq.trans (integral_congr_ae ?_) (hf.weak.2.2 (φ * ψ) (hφ.mul hψ) hs.mul_right i)
    filter_upwards with x
    change A x * ψ x + B x * diff ψ i x =
      (f x - 0) * diff (φ * ψ) i x + g x i * (φ * ψ) x
    rw [Box.diff_mul hφ hψ, Pi.mul_apply]
    unfold A B
    ring
  have he := Mixed.extend_test ha hb (q := fun _ => 0)
    (Mixed.square_on_ball continuous_const) i i hh hk.weak
  simp only [zero_mul, integral_zero, sub_zero] at he
  refine Eq.trans (integral_congr_ae ?_) ((integral_add (ha.integrable_mul hk.weak.1)
    (hb.integrable_mul (hk.weak.2.1 i))).trans he)
  filter_upwards with x
  simp only [A, B, diff, Box.basis, Pi.mul_apply]
  ring

private theorem Potential.add (hf : Potential K f g) (hk : Potential K k l) :
    Potential K (fun x => f x + k x) (fun x i => g x i + l x i) := by
  let D : Mixed.Domain := ⟨K,hf.compact.measurableSet,hf.compact.isBounded⟩
  refine ⟨hf.compact,hf.cont.add hk.cont,hf.weak.1.add hk.weak.1,
    fun i => (hf.weak.2.1 i).add (hk.weak.2.1 i), ?_⟩
  intro φ hφ hs i
  have hi {a b} (h : Potential K a b) :
      IntegrableOn (fun x => (a x - 0) * diff φ i x + b x i * φ x) K :=
    ((Mixed.offset_sq h.weak).integrable_mul
      (Mixed.square_on_ball (diff_smooth hφ i).continuous)).add
      ((h.weak.2.1 i).integrable_mul (Mixed.square_on_ball hφ.continuous))
  refine Eq.trans (integral_congr_ae ?_) ((integral_add (hi hf) (hi hk)).trans
    ((congrArg₂ (· + ·) (hf.weak.2.2 φ hφ hs i) (hk.weak.2.2 φ hφ hs i)).trans (zero_add _)))
  filter_upwards with x
  simp only [diff, Box.basis]
  ring

private theorem Potential.scale (hf : Potential K f g) (a : ℝ) :
    Potential K (fun x => a * f x) (fun x i => a * g x i) := by
  refine ⟨hf.compact,continuousOn_const.mul hf.cont,hf.weak.1.const_mul a,
    fun i => (hf.weak.2.1 i).const_mul a, ?_⟩
  intro φ hφ hs i
  refine Eq.trans (integral_congr_ae ?_) ((integral_const_mul a _).trans
    ((congrArg (a * ·) (hf.weak.2.2 φ hφ hs i)).trans (mul_zero a)))
  filter_upwards with x
  ring

open Polynomial

private theorem Potential.poly_mul (hf : Potential K f g) (hk : Potential K k l)
    (p : ℝ[X]) : Potential K (fun x => p.eval (f x) * k x)
      (fun x i => p.eval (f x) * l x i + k x * (p.derivative.eval (f x) * g x i)) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using hk.scale a
  | add p q hp hq =>
    convert hp.add hq using 1
    · funext x
      simp [add_mul]
    · funext x i
      simp only [map_add, eval_add]
      ring
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    convert h.mul hf using 1
    · funext x
      simp only [eval_mul, eval_X]
      ring
    · funext x i
      rw [derivative_mul, derivative_X]
      simp only [eval_mul, eval_one, eval_add, eval_X]
      ring

variable {v u : Space → Coord} {M G : Space → Mat}

private theorem linear (h : ∀ i, Potential K (fun x => v x i) (fun x => M x i)) (a : Coord) :
    Potential K (fun x => cov a (v x)) (fun x => (M x)ᵀ *ᵥ a) := by
  convert ((h 0).scale (a 0)).add (((h 1).scale (a 1)).add ((h 2).scale (a 2))) using 1
  · funext x
    simp [cov_apply, dotProduct, Fin.sum_univ_succ]
  · funext x i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm]

private theorem product (h : ∀ i, Potential K (fun x => v x i) (fun x => M x i))
    (a b : Coord) (p : ℝ[X]) :
    Potential K (fun x => p.eval (cov a (v x)) * cov b (v x))
      (fun x => (M x)ᵀ *ᵥ productGrad a b p (v x)) := by
  convert (linear h a).poly_mul (linear h b) p using 1
  funext x i
  simp only [productGrad, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]

private theorem cutoff (hU : IsOpen U) (hK : IsCompact K) (hs : K ⊆ U) :
    ∃ χ : Space → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨V, hv, hkv, hvu, hc⟩ := exists_open_between_and_isCompact_closure hK hU hs
  obtain ⟨W, hw, hkw, hwv⟩ := normal_exists_closure_subset hK.isClosed hv hkv
  obtain ⟨χ, hχ, _, supp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hv isClosed_closure hwv
  have he : tsupport χ = closure V := congrArg closure supp
  refine ⟨χ, hχ, by rwa [HasCompactSupport, he], by rwa [he], ?_⟩
  intro x hx
  filter_upwards [hw.mem_nhds (hkw hx)] with y hy using (hone y).mp (subset_closure hy)

variable {χ φ : Space → ℝ}

private theorem cut_component (hu : WeakGradient U u G) (hc : ContinuousOn u U)
    (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (ht : tsupport χ ⊆ U) (i : Fin 3) :
    Potential (tsupport χ) (fun x => u x i * χ x)
      (fun x j => G x i j * χ x + u x i * diff χ j x) := by
  have hv := hu.val i _ ht hs.isCompact
  refine ⟨hs.isCompact, ((continuous_apply i).comp_continuousOn (hc.mono ht)).mul
    hχ.continuous.continuousOn, mul_cont hs.isCompact hv hχ.continuous.continuousOn, fun j =>
      (mul_cont hs.isCompact (hu.grad i j _ ht hs.isCompact) hχ.continuous.continuousOn).add
      (mul_cont hs.isCompact hv (diff_smooth hχ j).continuous.continuousOn), ?_⟩
  intro ψ hψ _ j
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [diff, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx])]
  refine Eq.trans (integral_congr_ae ?_) (hu.ibp i j (χ * ψ) (hχ.mul hψ) hs.mul_right
    (tsupport_mul_subset_left.trans ht))
  filter_upwards with x
  change (u x i * χ x - 0) * diff ψ j x + (G x i j * χ x + u x i * diff χ j x) * ψ x =
    u x i * diff (χ * ψ) j x + G x i j * (χ * ψ) x
  rw [Box.diff_mul hχ hψ, Pi.mul_apply]
  ring

private theorem cutoff_potential (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    Potential (tsupport χ) χ (fun x j => diff χ j x) := by
  have h := smooth_weak (U := univ) (f := fun _ _ => 1) (fun _ => contDiff_const)
  simpa [Colloid.derivativeMatrix] using
    cut_component h continuousOn_const hχ hs (subset_univ _) 0

private theorem Potential.unique (hf : Potential K f g) (hk : Potential K k l)
    (he : EqOn f k K) : ∀ᵐ x ∂volume.restrict K, g x = l x := by
  have h := hf.add (hk.scale (-1))
  have hz (j : Fin 3) : ∀ᵐ x ∂volume.restrict K, g x j + -1 * l x j = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((h.weak.2.1 j).locallyIntegrable (by norm_num))
    intro ψ hψ hs
    refine Eq.trans (integral_congr_ae ?_) (h.weak.2.2 ψ hψ hs j)
    filter_upwards [ae_restrict_mem hf.compact.measurableSet] with x hx
    simp [he hx, mul_comm]
  filter_upwards [ae_all_iff.mpr hz] with x hx
  funext j
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hx j)

/-- Differentiate the identity v · v = χ² for the cut-off map v. -/
private theorem tangent (hv : ∀ i, Potential K (fun x => v x i) (fun x => M x i))
    (hχ : Potential K χ g) (he : ∀ x ∈ K, v x ⬝ᵥ v x = χ x * χ x) :
    ∀ᵐ x ∂volume.restrict K, (M x)ᵀ *ᵥ v x = χ x • g x := by
  have hs := ((hv 0).mul (hv 0)).add (((hv 1).mul (hv 1)).add ((hv 2).mul (hv 2)))
  have h := hs.unique (hχ.mul hχ) (fun x hx => by
    simpa [dotProduct, Fin.sum_univ_succ] using he x hx)
  filter_upwards [h] with x hx
  funext j
  have heq := congrFun hx j
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three,
    Pi.smul_apply, smul_eq_mul]
  linear_combination heq / 2

private theorem localize (hU : IsOpen U) (hu : WeakGradient U u G) (hc : ContinuousOn u U)
    (hn : ∀ x ∈ U, u x ⬝ᵥ u x = 1) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ U) :
    ∃ (K : Set Space) (v : Space → Coord) (M : Space → Mat),
      tsupport φ ⊆ K ∧ (∀ i, Potential K (fun x => v x i) (fun x => M x i)) ∧
      ∀ᵐ x ∂volume.restrict K, x ∈ tsupport φ →
        v x = u x ∧ M x = G x ∧ (G x)ᵀ *ᵥ u x = 0 := by
  obtain ⟨χ, hχ, hk, hi, he⟩ := cutoff hU hs.isCompact ht
  let v := fun x i => u x i * χ x
  let M := fun x => Matrix.of fun i j => G x i j * χ x + u x i * diff χ j x
  have hv : ∀ i, Potential (tsupport χ) (fun x => v x i) (fun x => M x i) :=
    cut_component hu hc hχ hk hi
  have hnorm (x : Space) (hx : x ∈ tsupport χ) : v x ⬝ᵥ v x = χ x * χ x := by
    have e : v x = χ x • u x := funext fun i => mul_comm _ _
    rw [e, smul_dotProduct, dotProduct_smul, hn x (hi hx), smul_eq_mul, smul_eq_mul, mul_one]
  refine ⟨tsupport χ, v, M, fun x hx => ?_, hv, ?_⟩
  · exact subset_tsupport χ (show χ x ≠ 0 by rw [(he x hx).eq_of_nhds]; norm_num)
  filter_upwards [tangent hv (cutoff_potential hχ hk) hnorm] with x hx h
  have heq : χ x = 1 := (he x h).eq_of_nhds
  have hd (j : Fin 3) : diff χ j x = 0 := by
    rw [diff, (he x h).fderiv_eq, fderiv_const_apply]
    rfl
  have h1 : v x = u x := by funext i; simp [v, heq]
  have h2 : M x = G x := by ext i j; simp [M, heq, hd]
  refine ⟨h1,h2,?_⟩
  rw [h1, h2, heq, one_smul] at hx
  exact hx.trans (funext hd)

/-- On tangent matrices the adjugate only sees the normal component.
Apply it to the vector triple product with two copies of the normal. -/
private theorem cross_normal (n : Coord) (A : Mat) (hn : n ⬝ᵥ n = 1)
    (ht : Aᵀ *ᵥ n = 0) (a b : Coord) :
    ((Aᵀ *ᵥ a) ⨯₃ (Aᵀ *ᵥ b)) = (n ⬝ᵥ (a ⨯₃ b)) • Colloid.topVector n A := by
  have htop : Colloid.topVector n A = A.adjugate *ᵥ n := by
    funext i
    fin_cases i <;>
      simp [Colloid.topVector, cross_apply, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ] <;> ring
  have h := cross_transpose A n (n ⨯₃ (a ⨯₃ b))
  rw [ht, map_zero, LinearMap.zero_apply, cross_cross_eq_smul_sub_smul' n n, hn,
    one_smul, Matrix.mulVec_sub, Matrix.mulVec_smul] at h
  rw [cross_transpose, htop]
  exact (sub_eq_zero.mp h.symm).symm

private theorem change_ae {D : Body} {f k : Space → ℝ} (h : Vanishes D f)
    (he : f =ᵐ[D.μ] k) : Vanishes D k :=
  ⟨h.1.congr he, (integral_congr_ae he.symm).trans h.2⟩

private theorem polynomial_test (hv : ∀ i, Potential K (fun x => v x i) (fun x => M x i))
    (he : ∀ᵐ x ∂volume.restrict K, x ∈ tsupport φ →
      v x = u x ∧ M x = G x ∧ (G x)ᵀ *ᵥ u x = 0)
    (hn : ∀ x ∈ tsupport φ, u x ⬝ᵥ u x = 1)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (a : Coord) (ha : a ⬝ᵥ a = 1)
    (p : ℝ[X]) (hp : (∫ t in (-1:ℝ)..1, p.eval t) = 0) :
    Vanishes ⟨K,0,0⟩ (fun x => p.eval (u x ⬝ᵥ a) * fderiv ℝ φ x (top u G x)) := by
  obtain ⟨q,hq⟩ := factor_primitive p hp
  have hK := (hv 0).compact
  have h (i : Fin 3) := cross_test (D := ⟨K,0,0⟩) hK.measurableSet hK.isBounded
    (product hv a (basis i) q).weak (linear hv (a ⨯₃ basis i)).weak hφ hs
  refine change_ae (Vanishes.sum _ h) ?_
  filter_upwards [he] with x hx
  by_cases ht : x ∈ tsupport φ
  · obtain ⟨h1,h2,h3⟩ := hx ht
    simp only [h1,h2,cross_normal _ _ (hn x ht) h3]
    have hlin (r : ℝ) : fderiv ℝ φ x (WithLp.toLp 2 (r • Colloid.topVector (u x) (G x))) =
        r * fderiv ℝ φ x (top u G x) := map_smul (fderiv ℝ φ x) r (top u G x)
    simp only [hlin, ← Finset.sum_mul, axial_form a (u x) ha (hn x ht), hq]
  · simp [fderiv_of_notMem_tsupport ℝ ht]

/-- Odd continuous weight equal to one on the cap t ≥ 1/2. -/
private theorem cap_weight :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∫ t in (-1:ℝ)..1, F t) = 0 ∧
      ∀ t : ℝ, 1/2 < t → F t = 1 := by
  let r := fun t : ℝ => min 1 (max 0 (2*t))
  have hr : Continuous r := by unfold r; fun_prop
  have hm : Continuous (fun t => r (-t)) := hr.comp continuous_neg
  refine ⟨fun t => r t - r (-t), hr.sub hm, ?_, ?_⟩
  · rw [intervalIntegral.integral_sub (hr.intervalIntegrable _ _) (hm.intervalIntegrable _ _),
      intervalIntegral.integral_comp_neg, neg_neg, sub_self]
  intro t ht
  have ht' : 1 ≤ 2*t := by linarith
  simp [r, max_eq_right (zero_le_one.trans ht'), min_eq_left ht',
    max_eq_left (show -(2*t) ≤ 0 by linarith)]

private theorem cap_test (hU : IsOpen U) (hu : WeakGradient U u G) (hc : ContinuousOn u U)
    (hn : ∀ x ∈ U, u x ⬝ᵥ u x = 1) (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ U)
    (a : Coord) (ha : a ⬝ᵥ a = 1) (hp : ∀ x ∈ tsupport φ, 1/2 < u x ⬝ᵥ a) :
    Vanishes ⟨U,0,0⟩ (fun x => fderiv ℝ φ x (top u G x)) := by
  obtain ⟨K,v,M,hK,hv,he⟩ := localize hU hu hc hn hs ht
  let J := fun x => fderiv ℝ φ x (top u G x)
  let t := fun x => min 1 (max 0 (u x ⬝ᵥ a))
  have ht' (x : Space) : t x ∈ Icc (-1:ℝ) 1 :=
    ⟨le_min (by norm_num) ((by norm_num : (-1:ℝ) ≤ 0).trans (le_max_left _ _)), min_le_left _ _⟩
  have hlat (x : Space) (hx : x ∈ tsupport φ) : t x = u x ⬝ᵥ a := by
    have h : 0 ≤ (u x - a) ⬝ᵥ (u x - a) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hn x (ht hx), ha, dotProduct_comm a] at h
    unfold t
    rw [max_eq_right (show 0 ≤ u x ⬝ᵥ a by linarith [hp x hx]),
      min_eq_right (by linarith)]
  have hz (x : Space) (hx : x ∉ tsupport φ) : J x = 0 := by
    simp [J, fderiv_of_notMem_tsupport ℝ hx]
  have htest (p : ℝ[X]) (hmean : (∫ y in (-1:ℝ)..1, p.eval y) = 0) :
      Vanishes ⟨K,0,0⟩ (fun x => p.eval (t x) * J x) := by
    apply (polynomial_test hv he (fun x hx => hn x (ht hx)) hφ hs a ha p hmean).congr
    intro x
    change p.eval (u x ⬝ᵥ a) * J x = _
    by_cases hx : x ∈ tsupport φ
    · rw [hlat x hx]
    · rw [hz x hx, mul_zero, mul_zero]
  -- The linear latitude already bounds the unweighted pairing on this cap.
  have hi : Integrable (fun x => t x * J x) (volume.restrict K) := by
    simpa only [eval_X, Body.μ] using
      (htest X (by simp only [eval_X]; rw [integral_id]; norm_num)).1
  have hb (x : Space) : ‖J x‖ ≤ 2 * ‖t x * J x‖ := by
    by_cases hx : x ∈ tsupport φ
    · rw [norm_mul, hlat x hx, Real.norm_eq_abs (u x ⬝ᵥ a),
        abs_of_pos (show 0 < u x ⬝ᵥ a by linarith [hp x hx]), ← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [hp x hx])
    · simp [hz x hx]
  obtain ⟨F,hF,hmean,hcap⟩ := cap_weight
  have hw : Vanishes ⟨K,0,0⟩ J := by
    apply (continuous_tests ht' (hi.norm.const_mul 2) hb F hF.continuousOn
      (fun p h => htest p (h.trans hmean)) (D := ⟨K,0,0⟩)).congr
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [hlat x hx, hcap _ (hp x hx), one_mul]
    · rw [hz x hx, mul_zero]
  have hj : Function.support J ⊆ tsupport φ := fun x hx => by_contra fun h => hx (hz x h)
  refine ⟨((integrableOn_iff_integrable_of_support_subset (hj.trans hK)).mp hw.1).restrict, ?_⟩
  change (∫ x in U, J x) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x (mt (@ht x) hx)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx => hz x (mt (@hK x) hx))]
  exact hw.2

/-- Test a current on an open patch, keeping the integration domain fixed. -/
private def OnPatch (U : Set Space) (J : Space → Space) (V : Set Space) : Prop :=
  ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
    Vanishes ⟨U,0,0⟩ (fun x => fderiv ℝ ψ x (J x))

private theorem OnPatch.union {J : Space → Space} {V W : Set Space}
    (hV : IsOpen V) (hW : IsOpen W) (hv : OnPatch U J V) (hw : OnPatch U J W) :
    OnPatch U J (V ∪ W) := by
  intro ψ hψ hs ht
  obtain ⟨χ,hχ,hk,hi,he⟩ := cutoff hV (hs.isCompact.diff hW)
    (fun x hx => (ht hx.1).resolve_right hx.2)
  have hm : ContDiff ℝ ∞ (χ * ψ) := hχ.mul hψ
  have h₁ := hv (χ * ψ) hm hk.mul_right (tsupport_mul_subset_left.trans hi)
  have h₂ : tsupport (ψ - χ * ψ) ⊆ W := by
    intro x hx
    by_contra hn
    have hx' : x ∈ tsupport ψ :=
      ((tsupport_sub ψ (χ * ψ)).trans (union_subset Subset.rfl tsupport_mul_subset_right)) hx
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [he x ⟨hx',hn⟩] with y hy
    simp [hy]
  apply (h₁.add (hw (ψ - χ * ψ) (hψ.sub hm) (hs.sub hk.mul_right) h₂)).congr
  intro x
  rw [fderiv_sub (hψ.differentiable (by simp) x) (hm.differentiable (by simp) x)]
  change fderiv ℝ (χ * ψ) x (J x) +
    (fderiv ℝ ψ x (J x) - fderiv ℝ (χ * ψ) x (J x)) = _
  ring

private theorem of_patches {J : Space → Space}
    (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ OnPatch U J V) : OnPatch U J U := by
  intro ψ hψ hs ht
  let P := fun S : Set Space => ∃ V, IsOpen V ∧ S ⊆ V ∧ OnPatch U J V
  have hP : P (tsupport ψ) := by
    refine hs.isCompact.induction_on (p := P) ?_ ?_ ?_ ?_
    · refine ⟨∅,isOpen_empty,Subset.rfl,?_⟩
      intro φ _ _ hf
      have hz := tsupport_eq_empty_iff.mp (eq_empty_of_subset_empty hf)
      subst φ
      simp [Vanishes]
    · rintro S T hst ⟨V,hV,hti,hv⟩
      exact ⟨V,hV,hst.trans hti,hv⟩
    · rintro S T ⟨V,hV,hsi,hv⟩ ⟨W,hW,hti,hw⟩
      exact ⟨V ∪ W,hV.union hW,union_subset_union hsi hti,OnPatch.union hV hW hv hw⟩
    · intro x hx
      obtain ⟨V,hV,hm,hv⟩ := h x (ht hx)
      exact ⟨V,mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hm),V,hV,Subset.rfl,hv⟩
  obtain ⟨V,_,hi,hv⟩ := hP
  exact hv ψ hψ hs hi

private theorem all_tests (hU : IsOpen U) (hu : WeakGradient U u G) (hc : ContinuousOn u U)
    (hn : ∀ x ∈ U, u x ⬝ᵥ u x = 1) : OnPatch U (top u G) U := by
  apply of_patches
  intro x hx
  let t := fun y => u y ⬝ᵥ u x
  have ht : ContinuousOn t U := by
    simp only [t, dotProduct]
    fun_prop
  refine ⟨U ∩ t ⁻¹' Ioi (1/2),ht.isOpen_inter_preimage hU isOpen_Ioi,
    ⟨hx,by change 1/2 < u x ⬝ᵥ u x; rw [hn x hx]; norm_num⟩,?_⟩
  intro ψ hψ hs hi
  exact cap_test hU hu hc hn hψ hs (hi.trans inter_subset_left) (u x) (hn x hx)
    (fun _ hy => (hi hy).2)

end BCL

/-- The BCL pairing is integrable and has zero integral for every interior test. -/
theorem WeakGradient.bcl_pairing {U : Set Space} {u : Space → Coord} {G : Space → Mat}
    (hu : WeakGradient U u G) (hU : IsOpen U) (hc : ContinuousOn u U)
    (hn : ∀ x ∈ U, u x ⬝ᵥ u x = 1) {φ : Space → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ U) :
    IntegrableOn (fun x => fderiv ℝ φ x (top u G x)) U ∧
      (∫ x in U, fderiv ℝ φ x (top u G x)) = 0 :=
  BCL.all_tests hU hu hc hn φ hφ hs ht

/-- A continuous, locally H¹ sphere-valued map has divergence-free BCL current
on every open subset of three-space. -/
theorem continuousBCL : ContinuousBCL := by
  intro U hU u G hu hc hn φ hφ hs ht
  exact (hu.bcl_pairing hU hc hn hφ hs ht).2

/-- The automatic physical condition (A2) for a continuous anchored director. -/
theorem physical_of_continuous_wall {R L w c s : ℝ} {d : Director}
    (hr : 0 < R) (hd : d.H1 (body R L)) (ht : WallTrace R L w c s d)
    (hc : ChainTrace (body R L)) (hn : ContinuousOn d.n (withWall R L)) :
    PhysicalA2 R L w c s d :=
  physical_of_continuous continuousBCL hr hd ht hc hn

end Nematic.Extension
