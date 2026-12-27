-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Dipole

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

private lemma weightW_even (m b u : ℝ) : weightW m b (-u) = weightW m b u := by
  unfold weightW
  rw [neg_sq]

private lemma weightW_bounds (m b u : ℝ) (hm : 0 < m) (hb : 0 < b) (hu : u ^ 2 ≤ 1) :
    Real.sqrt (m * min m b) ≤ weightW m b u ∧ weightW m b u ≤ Real.sqrt (m * max m b) := by
  have hlo : min m b ≤ b + (m - b) * u ^ 2 := by
    have h1 : 0 ≤ (b - min m b) * (1 - u ^ 2) :=
      mul_nonneg (sub_nonneg.mpr (min_le_right m b)) (sub_nonneg.mpr hu)
    have h2 : 0 ≤ (m - min m b) * u ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (min_le_left m b)) (sq_nonneg u)
    have hsum : b + (m - b) * u ^ 2 - min m b =
        (b - min m b) * (1 - u ^ 2) + (m - min m b) * u ^ 2 := by ring
    linarith
  have hhi : b + (m - b) * u ^ 2 ≤ max m b := by
    have h3 : 0 ≤ (max m b - b) * (1 - u ^ 2) :=
      mul_nonneg (sub_nonneg.mpr (le_max_right m b)) (sub_nonneg.mpr hu)
    have h4 : 0 ≤ (max m b - m) * u ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (le_max_left m b)) (sq_nonneg u)
    have hsum : max m b - (b + (m - b) * u ^ 2) =
        (max m b - b) * (1 - u ^ 2) + (max m b - m) * u ^ 2 := by ring
    linarith
  exact ⟨Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlo hm.le),
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hhi hm.le)⟩

private lemma weightW_pos (m b u : ℝ) (hm : 0 < m) (hb : 0 < b) (hu : u ^ 2 ≤ 1) :
    0 < weightW m b u :=
  Real.sqrt_pos.mpr (weightW_arg_pos m b u hm hb hu)

private lemma weightW_continuous (m b : ℝ) : Continuous (weightW m b) := by
  unfold weightW
  exact Real.continuous_sqrt.comp
    (continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_pow 2))))

private lemma sq_lt_one_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) : u ^ 2 < 1 := by
  have h : 0 < (1 - u) * (1 + u) := mul_pos (sub_pos.mpr hu.2) (by linarith [hu.1])
  have heq : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
  linarith

private lemma speed_even (m b : ℝ) (twist : Bool) (u : ℝ) :
    speed m b twist (-u) = speed m b twist u := by
  unfold speed
  rw [neg_sq, weightW_even]

private lemma speed_pos (m b : ℝ) (hm : 0 < m) (hb : 0 < b) (twist : Bool)
    {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) :
    0 < speed m b twist u := by
  have hsq : u ^ 2 < 1 := sq_lt_one_of_mem_Ioo hu
  have hW : 0 < weightW m b u := weightW_pos m b u hm hb hsq.le
  unfold speed
  apply mul_pos (sub_pos.mpr hsq)
  split_ifs
  · exact div_pos hW hm
  · exact div_pos hm hW

private lemma speed_le (m b : ℝ) (hm : 0 < m) (hb : 0 < b) (twist : Bool) :
    ∃ C > 0, ∀ u ∈ Ioo (-1:ℝ) 1, speed m b twist u ≤ C * (1 - u ^ 2) := by
  have hmin_pos : 0 < Real.sqrt (m * min m b) :=
    Real.sqrt_pos.mpr (mul_pos hm (lt_min hm hb))
  have hmax_pos : 0 < Real.sqrt (m * max m b) :=
    Real.sqrt_pos.mpr (mul_pos hm (lt_max_of_lt_left hm))
  refine ⟨max (Real.sqrt (m * max m b) / m) (m / Real.sqrt (m * min m b)),
    lt_max_of_lt_left (div_pos hmax_pos hm), ?_⟩
  intro u hu
  have hsq : u ^ 2 < 1 := sq_lt_one_of_mem_Ioo hu
  have hW := weightW_bounds m b u hm hb hsq.le
  unfold speed
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hsq.le)
  split_ifs
  · exact le_trans (div_le_div_of_nonneg_right hW.2 hm.le) (le_max_left _ _)
  · exact le_trans (div_le_div_of_nonneg_left hm.le hmin_pos hW.1) (le_max_right _ _)

private def clamp (M t : ℝ) : ℝ := max (-M) (min M t)

private lemma clamp_mem_Icc {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : clamp M t ∈ Icc (-M) M :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clamp_mem_Ioo {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1) (t : ℝ) :
    clamp M t ∈ Ioo (-1:ℝ) 1 := by
  have h := clamp_mem_Icc hM0 t
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma clamp_eq_self {M t : ℝ} (ht : t ∈ Icc (-M) M) : clamp M t = t := by
  unfold clamp
  rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma clamp_continuous (M : ℝ) : Continuous (clamp M) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma inv_speed_clamp_continuous (m b : ℝ) (hm : 0 < m) (hb : 0 < b) (twist : Bool)
    {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1) :
    Continuous (fun t => (speed m b twist (clamp M t))⁻¹) := by
  have hcl : Continuous (clamp M) := clamp_continuous M
  have hW : Continuous (fun t => weightW m b (clamp M t)) :=
    (weightW_continuous m b).comp hcl
  have hW_ne : ∀ t, weightW m b (clamp M t) ≠ 0 := fun t =>
    ne_of_gt (weightW_pos m b (clamp M t) hm hb
      (sq_lt_one_of_mem_Ioo (clamp_mem_Ioo hM0 hM1 t)).le)
  have hspd_cont : Continuous (fun t => speed m b twist (clamp M t)) := by
    unfold speed
    have h1 : Continuous (fun t => 1 - clamp M t ^ 2) :=
      continuous_const.sub (hcl.pow 2)
    apply h1.mul
    by_cases ht : twist = true
    · simp only [if_pos ht]
      exact hW.div_const m
    · simp only [if_neg ht]
      exact continuous_const.div hW hW_ne
  exact hspd_cont.inv₀ fun t =>
    ne_of_gt (speed_pos m b hm hb twist (clamp_mem_Ioo hM0 hM1 t))

private def prim (m b : ℝ) (twist : Bool) (u : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..u, (speed m b twist t)⁻¹

private lemma prim_zero (m b : ℝ) (twist : Bool) : prim m b twist 0 = 0 :=
  intervalIntegral.integral_same

private lemma prim_neg (m b : ℝ) (twist : Bool) (u : ℝ) :
    prim m b twist (-u) = -prim m b twist u := by
  unfold prim
  have h1 : ∫ t in (0:ℝ)..u, (speed m b twist (-t))⁻¹ =
      ∫ t in (-u)..(-(0:ℝ)), (speed m b twist t)⁻¹ :=
    intervalIntegral.integral_comp_neg (fun t => (speed m b twist t)⁻¹)
  simp only [speed_even, neg_zero] at h1
  have h2 : ∫ t in (-u)..(0:ℝ), (speed m b twist t)⁻¹ =
      -∫ t in (0:ℝ)..(-u), (speed m b twist t)⁻¹ :=
    intervalIntegral.integral_symm (0:ℝ) (-u)
  linarith

private lemma prim_hasDerivAt (m b : ℝ) (hm : 0 < m) (hb : 0 < b) (twist : Bool)
    {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (prim m b twist) ((speed m b twist u)⁻¹) u := by
  let M : ℝ := (1 + |u|) / 2
  have hM : M = (1 + |u|) / 2 := rfl
  have habs : |u| < 1 := abs_lt.mpr hu
  have hM0 : 0 ≤ M := by linarith [abs_nonneg u]
  have hM1 : M < 1 := by linarith
  have huM : u ∈ Ioo (-M) M := abs_lt.mp (by linarith)
  have hg : Continuous (fun t => (speed m b twist (clamp M t))⁻¹) :=
    inv_speed_clamp_continuous m b hm hb twist hM0 hM1
  have hmeas : StronglyMeasurableAtFilter
      (fun t => (speed m b twist (clamp M t))⁻¹) (𝓝 u) volume := by
    first
    | exact hg.stronglyMeasurableAtFilter (𝓝 u) volume
    | exact hg.stronglyMeasurableAtFilter (𝓝 u)
    | exact hg.stronglyMeasurableAtFilter
    | exact hg.stronglyMeasurable.stronglyMeasurableAtFilter (𝓝 u) volume
    | exact hg.stronglyMeasurable.stronglyMeasurableAtFilter (𝓝 u)
    | exact hg.stronglyMeasurable.stronglyMeasurableAtFilter
  have hderiv : HasDerivAt (fun x => ∫ t in (0:ℝ)..x, (speed m b twist (clamp M t))⁻¹)
      ((speed m b twist (clamp M u))⁻¹) u :=
    intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 u) hmeas hg.continuousAt
  rw [clamp_eq_self ⟨huM.1.le, huM.2.le⟩] at hderiv
  have hEq : prim m b twist =ᶠ[𝓝 u]
      (fun x => ∫ t in (0:ℝ)..x, (speed m b twist (clamp M t))⁻¹) := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds huM) fun x hx => ?_
    unfold prim
    apply intervalIntegral.integral_congr
    intro t ht
    have htM : t ∈ Icc (-M) M :=
      ⟨le_trans (le_min (by linarith) hx.1.le) ht.1,
       le_trans ht.2 (max_le hM0 hx.2.le)⟩
    exact congrArg (fun z => (speed m b twist z)⁻¹) (clamp_eq_self htM).symm
  exact hderiv.congr_of_eventuallyEq hEq

private lemma prim_continuousOn (m b : ℝ) (hm : 0 < m) (hb : 0 < b) (twist : Bool) :
    ContinuousOn (prim m b twist) (Ioo (-1:ℝ) 1) :=
  fun u hu => (prim_hasDerivAt m b hm hb twist hu).continuousAt.continuousWithinAt

private lemma prim_strictMonoOn (m b : ℝ) (hm : 0 < m) (hb : 0 < b) (twist : Bool) :
    StrictMonoOn (prim m b twist) (Ioo (-1:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (-1:ℝ) 1) (prim_continuousOn m b hm hb twist)
  intro x hx
  have hx' : x ∈ Ioo (-1:ℝ) 1 := interior_subset hx
  rw [(prim_hasDerivAt m b hm hb twist hx').deriv]
  exact inv_pos.mpr (speed_pos m b hm hb twist hx')

private lemma prim_lower_bound (m b : ℝ) (hm : 0 < m) (hb : 0 < b) (twist : Bool) :
    ∃ C > 0, ∀ u ∈ Ico (0:ℝ) 1, (2 * C)⁻¹ * (-Real.log (1 - u)) ≤ prim m b twist u := by
  obtain ⟨C, hC, hspd⟩ := speed_le m b hm hb twist
  refine ⟨C, hC, fun u hu => ?_⟩
  let M : ℝ := (1 + u) / 2
  have hM : M = (1 + u) / 2 := rfl
  have hM0 : 0 ≤ M := by linarith [hu.1]
  have hM1 : M < 1 := by linarith [hu.2]
  have huM : u ≤ M := by linarith [hu.2]
  have hg : Continuous (fun t => (speed m b twist (clamp M t))⁻¹) :=
    inv_speed_clamp_continuous m b hm hb twist hM0 hM1
  have hh : Continuous (fun t => (2 * C)⁻¹ * (1 - clamp M t)⁻¹) :=
    continuous_const.mul ((continuous_const.sub (clamp_continuous M)).inv₀ fun t => by
      have hct : clamp M t ≤ M := (clamp_mem_Icc hM0 t).2
      show 1 - clamp M t ≠ 0
      linarith)
  have hmono : ∫ t in (0:ℝ)..u, (2 * C)⁻¹ * (1 - clamp M t)⁻¹ ≤
      ∫ t in (0:ℝ)..u, (speed m b twist (clamp M t))⁻¹ := by
    apply intervalIntegral.integral_mono_on hu.1
      (hh.intervalIntegrable 0 u) (hg.intervalIntegrable 0 u)
    intro t ht
    have htM : t ∈ Icc (-M) M := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_Ioo : t ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2, hu.2]⟩
    rw [clamp_eq_self htM]
    have hspd_t : speed m b twist t ≤ (2 * C) * (1 - t) := by
      have h1 : speed m b twist t ≤ C * (1 - t ^ 2) := hspd t ht_Ioo
      have h2 : 1 - t ^ 2 ≤ 2 * (1 - t) := by
        have hsq : 2 * (1 - t) - (1 - t ^ 2) = (1 - t) ^ 2 := by ring
        linarith [sq_nonneg (1 - t)]
      have h3 : C * (1 - t ^ 2) ≤ C * (2 * (1 - t)) := mul_le_mul_of_nonneg_left h2 hC.le
      linarith
    have hinv : ((2 * C) * (1 - t))⁻¹ ≤ (speed m b twist t)⁻¹ :=
      inv_anti₀ (speed_pos m b hm hb twist ht_Ioo) hspd_t
    have heq : ((2 * C) * (1 - t))⁻¹ = (2 * C)⁻¹ * (1 - t)⁻¹ := by
      rw [mul_inv_rev, mul_comm]
    linarith
  have hrhs : ∫ t in (0:ℝ)..u, (speed m b twist (clamp M t))⁻¹ = prim m b twist u := by
    unfold prim
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu.1] at ht
    have htM : t ∈ Icc (-M) M := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact congrArg (fun z => (speed m b twist z)⁻¹) (clamp_eq_self htM)
  have hlhs : ∫ t in (0:ℝ)..u, (2 * C)⁻¹ * (1 - clamp M t)⁻¹ =
      (2 * C)⁻¹ * (-Real.log (1 - u)) := by
    have hftc : ∫ t in (0:ℝ)..u, (2 * C)⁻¹ * (1 - clamp M t)⁻¹ =
        (2 * C)⁻¹ * (-Real.log (1 - u)) - (2 * C)⁻¹ * (-Real.log (1 - 0)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => (2 * C)⁻¹ * (-Real.log (1 - x))) _ (hh.intervalIntegrable 0 u)
      intro t ht
      rw [uIcc_of_le hu.1] at ht
      rw [clamp_eq_self ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      have h1t : 1 - t ≠ 0 := by linarith [ht.2, hu.2]
      have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
        (hasDerivAt_id t).const_sub (1:ℝ)
      have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t :=
        hd1.log h1t
      have hd3 : HasDerivAt (fun x : ℝ => (2 * C)⁻¹ * (-Real.log (1 - x)))
          ((2 * C)⁻¹ * (-((-1) / (1 - t)))) t :=
        (hd2.neg).const_mul (2 * C)⁻¹
      have hd_eq : (2 * C)⁻¹ * (-((-1) / (1 - t))) = (2 * C)⁻¹ * (1 - t)⁻¹ := by ring
      rwa [hd_eq] at hd3
    simpa using hftc
  linarith

private lemma prim_unbounded_above (m b : ℝ) (hm : 0 < m) (hb : 0 < b) (twist : Bool) (R : ℝ) :
    ∃ u ∈ Ioo (0:ℝ) 1, R ≤ prim m b twist u := by
  obtain ⟨C, hC, hlb⟩ := prim_lower_bound m b hm hb twist
  let e : ℝ := Real.exp (-(2 * C * max R 0))
  have he_eq : e = Real.exp (-(2 * C * max R 0)) := rfl
  have he : 0 < e := Real.exp_pos _
  let u₀ : ℝ := max 0 (1 - e)
  have hu₀0 : 0 ≤ u₀ := le_max_left _ _
  have hu₀1 : u₀ < 1 := max_lt zero_lt_one (by linarith)
  let u : ℝ := (u₀ + 1) / 2
  have hu_eq : u = (u₀ + 1) / 2 := rfl
  have hu0 : 0 < u := by linarith
  have hu1 : u < 1 := by linarith
  refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_lt : 1 - u < Real.exp (-(2 * C * max R 0)) := by
    have : 1 - e ≤ u₀ := le_max_right _ _
    linarith
  have hlog : Real.log (1 - u) < -(2 * C * max R 0) := by
    have := Real.log_lt_log h1u_pos h1u_lt
    rwa [Real.log_exp] at this
  have h2C : 0 < 2 * C := by linarith
  have hmul : max R 0 ≤ (2 * C)⁻¹ * (-Real.log (1 - u)) := by
    have hneg : 2 * C * max R 0 ≤ -Real.log (1 - u) := by linarith
    have hmul' := mul_le_mul_of_nonneg_left hneg (inv_nonneg.mpr h2C.le)
    rw [← mul_assoc, inv_mul_cancel₀ h2C.ne', one_mul] at hmul'
    exact hmul'
  exact le_trans (le_max_left R 0) (le_trans hmul (hlb u ⟨hu0.le, hu1⟩))

private lemma prim_unbounded_below (m b : ℝ) (hm : 0 < m) (hb : 0 < b) (twist : Bool) (R : ℝ) :
    ∃ u ∈ Ioo (-1:ℝ) 0, prim m b twist u ≤ R := by
  obtain ⟨v, hv, hRv⟩ := prim_unbounded_above m b hm hb twist (-R)
  refine ⟨-v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_⟩
  rw [prim_neg]
  linarith

private lemma prim_surj (m b : ℝ) (hm : 0 < m) (hb : 0 < b) (twist : Bool) (s : ℝ) :
    ∃ u ∈ Ioo (-1:ℝ) 1, prim m b twist u = s := by
  obtain ⟨a, ha, has⟩ := prim_unbounded_below m b hm hb twist s
  obtain ⟨c, hc, hcs⟩ := prim_unbounded_above m b hm hb twist s
  have hac : a ≤ c := by linarith [ha.2, hc.1]
  have hsub : Icc a c ⊆ Ioo (-1:ℝ) 1 := fun x hx =>
    ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hc.2⟩
  have hcont : ContinuousOn (prim m b twist) (Icc a c) :=
    (prim_continuousOn m b hm hb twist).mono hsub
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hac hcont ⟨has, hcs⟩
  exact ⟨u, hsub hu_mem, hu_eq⟩

theorem profile_exists (m b : ℝ) (hm : 0 < m) (hb : 0 < b) (twist : Bool) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ (∀ s, u s ∈ Ioo (-1:ℝ) 1 ∧ HasDerivAt u (speed m b twist (u s)) s) ∧
       Tendsto u atBot (𝓝 (-1)) ∧ Tendsto u atTop (𝓝 1) := by
  let F : ℝ → ℝ := prim m b twist
  have hF_mono : StrictMonoOn F (Ioo (-1:ℝ) 1) := prim_strictMonoOn m b hm hb twist
  have hsurj : ∀ s : ℝ, ∃ x ∈ Ioo (-1:ℝ) 1, F x = s := prim_surj m b hm hb twist
  let u : ℝ → ℝ := fun s => Classical.choose (hsurj s)
  have hu_mem : ∀ s, u s ∈ Ioo (-1:ℝ) 1 := fun s => (Classical.choose_spec (hsurj s)).1
  have hFu : ∀ s, F (u s) = s := fun s => (Classical.choose_spec (hsurj s)).2
  have hu0 : u 0 = 0 := by
    apply hF_mono.injOn (hu_mem 0) ⟨by norm_num, by norm_num⟩
    rw [hFu 0]
    exact (prim_zero m b twist).symm
  have hu_mono : StrictMono u := by
    intro s₁ s₂ hs
    by_contra hle
    rw [not_lt] at hle
    have hFle : F (u s₂) ≤ F (u s₁) := hF_mono.monotoneOn (hu_mem s₂) (hu_mem s₁) hle
    rw [hFu s₁, hFu s₂] at hFle
    linarith
  have hu_cont : ∀ s, ContinuousAt u s := by
    intro s
    rw [ContinuousAt, tendsto_order]
    constructor
    · intro a' ha'
      let c : ℝ := (max (-1) a' + u s) / 2
      have hc_eq : c = (max (-1) a' + u s) / 2 := rfl
      have hmax_lt : max (-1) a' < u s := max_lt (hu_mem s).1 ha'
      have hc_mem : c ∈ Ioo (-1:ℝ) 1 :=
        ⟨by linarith [le_max_left (-1:ℝ) a'], by linarith [(hu_mem s).2]⟩
      have hc_lt : c < u s := by linarith
      have ha'_lt_c : a' < c := by linarith [le_max_right (-1:ℝ) a']
      have hFc : F c < s := by
        rw [← hFu s]
        exact hF_mono hc_mem (hu_mem s) hc_lt
      refine Filter.eventually_of_mem (Ioi_mem_nhds hFc) fun t (ht : F c < t) => ?_
      have hct : c < u t := by
        by_contra hle
        rw [not_lt] at hle
        have hFle : F (u t) ≤ F c := hF_mono.monotoneOn (hu_mem t) hc_mem hle
        rw [hFu t] at hFle
        linarith
      exact lt_trans ha'_lt_c hct
    · intro a' ha'
      let c : ℝ := (u s + min 1 a') / 2
      have hc_eq : c = (u s + min 1 a') / 2 := rfl
      have hlt_min : u s < min 1 a' := lt_min (hu_mem s).2 ha'
      have hc_mem : c ∈ Ioo (-1:ℝ) 1 :=
        ⟨by linarith [(hu_mem s).1], by linarith [min_le_left (1:ℝ) a']⟩
      have hlt_c : u s < c := by linarith
      have hc_lt_a' : c < a' := by linarith [min_le_right (1:ℝ) a']
      have hFc : s < F c := by
        rw [← hFu s]
        exact hF_mono (hu_mem s) hc_mem hlt_c
      refine Filter.eventually_of_mem (Iio_mem_nhds hFc) fun t (ht : t < F c) => ?_
      have htc : u t < c := by
        by_contra hle
        rw [not_lt] at hle
        have hFle : F c ≤ F (u t) := hF_mono.monotoneOn hc_mem (hu_mem t) hle
        rw [hFu t] at hFle
        linarith
      exact lt_trans htc hc_lt_a'
  have hu_deriv : ∀ s, HasDerivAt u (speed m b twist (u s)) s := by
    intro s
    have h1 : Tendsto (slope F (u s)) (𝓝[≠] (u s)) (𝓝 (speed m b twist (u s))⁻¹) :=
      hasDerivAt_iff_tendsto_slope.mp (prim_hasDerivAt m b hm hb twist (hu_mem s))
    have h2 : Tendsto u (𝓝[≠] s) (𝓝[≠] (u s)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(hu_cont s).tendsto.mono_left nhdsWithin_le_nhds,
         Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
           hu_mono.injective.ne ht⟩
    have h3 : Tendsto (fun t => (slope F (u s) (u t))⁻¹) (𝓝[≠] s)
        (𝓝 (speed m b twist (u s))⁻¹⁻¹) :=
      (h1.comp h2).inv₀ (inv_ne_zero (ne_of_gt (speed_pos m b hm hb twist (hu_mem s))))
    have h_eq : (fun t => (slope F (u s) (u t))⁻¹) = slope u s := by
      ext t
      rw [slope_def_field, slope_def_field, hFu t, hFu s, inv_div]
    rw [h_eq, inv_inv] at h3
    exact hasDerivAt_iff_tendsto_slope.mpr h3
  have hu_bot : Tendsto u atBot (𝓝 (-1)) := by
    rw [tendsto_order]
    constructor
    · intro a' ha'
      exact Filter.Eventually.of_forall fun s => lt_trans ha' (hu_mem s).1
    · intro a' ha'
      let c : ℝ := min 0 a'
      have hc_mem : c ∈ Ioo (-1:ℝ) 1 :=
        ⟨lt_min (by norm_num) ha', lt_of_le_of_lt (min_le_left (0:ℝ) a') zero_lt_one⟩
      refine Filter.eventually_atBot.mpr ⟨F c - 1, fun s hs => ?_⟩
      have hsc : u s < c := by
        by_contra hle
        rw [not_lt] at hle
        have hFle : F c ≤ F (u s) := hF_mono.monotoneOn hc_mem (hu_mem s) hle
        rw [hFu s] at hFle
        linarith
      exact lt_of_lt_of_le hsc (min_le_right (0:ℝ) a')
  have hu_top : Tendsto u atTop (𝓝 1) := by
    rw [tendsto_order]
    constructor
    · intro a' ha'
      let c : ℝ := max 0 a'
      have hc_mem : c ∈ Ioo (-1:ℝ) 1 :=
        ⟨lt_of_lt_of_le (by norm_num) (le_max_left (0:ℝ) a'), max_lt zero_lt_one ha'⟩
      refine Filter.eventually_atTop.mpr ⟨F c + 1, fun s hs => ?_⟩
      have hcs : c < u s := by
        by_contra hle
        rw [not_lt] at hle
        have hFle : F (u s) ≤ F c := hF_mono.monotoneOn (hu_mem s) hc_mem hle
        rw [hFu s] at hFle
        linarith
      exact lt_of_le_of_lt (le_max_right (0:ℝ) a') hcs
    · intro a' ha'
      exact Filter.Eventually.of_forall fun s => lt_trans (hu_mem s).2 ha'
  exact ⟨u, hu0, fun s => ⟨hu_mem s, hu_deriv s⟩, hu_bot, hu_top⟩

end Nematic
