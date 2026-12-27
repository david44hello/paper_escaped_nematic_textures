-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Infimum
public import Nematic.IdealTube

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff Matrix

namespace Nematic.Pair

open Tubes RigidMove IdealTube

/-! The jet of the polar construction is only certified off the axis.
Transport the classical derivatives of the smooth field itself, including
on the axis. The determinant in the twist law fixes the handedness. -/

private lemma rotate_twist (Q : Frame) (v : Coord) (M : Mat) :
    axialCurl (Q.O *ᵥ v) (Q.O * M * Q.Oᵀ) = axialCurl v M := by
  calc
    _ = Q.O.det * axialCurl v M := by
      simp only [axialCurl, Matrix.det_fin_three, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    _ = _ := by rw [Q.orient, one_mul]

private lemma move_invariants (Q : Frame) (n : Space) {d : Director} {y : Space}
    (hs : ContDiffAt ℝ ∞ d.n y) :
    splay (transport Q n d).n (place Q n y) = splay d.n y ∧
    twist (transport Q n d).n (place Q n y) = twist d.n y := by
  have hd : HasFDerivAt d.n (differential (gradient d.n y))
      ((place Q n).symm (place Q n y)) := by
    rw [AffineIsometryEquiv.symm_apply_apply]
    exact hasFDerivAt_matrix (hs.differentiableAt (by simp)) (fun _ _ => rfl)
  have hb := hasFDerivAt_back Q n (place Q n y)
  have hc : HasFDerivAt (transport Q n d).n
      (differential (Q.O * gradient d.n y * Q.Oᵀ)) (place Q n y) := by
    have h := hd.comp (place Q n y) hb
    rw [show (transport Q n d).n = act Q.O ∘ d.n ∘ (place Q n).symm from
      funext (transport_n Q n d)]
    convert (act Q.O).hasFDerivAt.comp (place Q n y) h using 1
    ext u i
    change ((Q.O * gradient d.n y * Q.Oᵀ) *ᵥ u.ofLp) i =
      (Q.O *ᵥ (gradient d.n y *ᵥ (Q.Oᵀ *ᵥ u.ofLp))) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hg : gradient (transport Q n d).n (place Q n y) = Q.O * gradient d.n y * Q.Oᵀ := by
    ext i l
    rw [IdealTube.gradient, Matrix.of_apply, component_derivative hc, differential_single]
  rw [splay, splay, twist, twist, hg, transport_n, AffineIsometryEquiv.symm_apply_apply,
    rotate_twist, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Q.ortho, one_mul]
  exact ⟨rfl, rfl⟩

variable {p n : Space} {v : Coord} {Q : Frame} {P : Profile} {d : Director}
    {s t k q α b β L R ε δ : ℝ}

/-- Smooth matching makes the radial derivative vanish even at the cutoff. -/
private lemma cut_deriv_zero (P : Profile) {η r : ℝ} (he : 0 < η) (hr : 1/2 ≤ η*r) :
    deriv (cut P standardCut η) r = 0 := by
  have ht : Tendsto (deriv (cut P standardCut η)) (𝓝[>] r)
      (𝓝 (deriv (cut P standardCut η) r)) :=
    ((cut_smooth P standardCut η).continuous_deriv (by simp)).continuousAt.continuousWithinAt
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (cut_outside P standardCut (hr.trans_lt (mul_lt_mul_of_pos_left hy he))).symm

/-- The taper never enlarges the inner radius. Consequently the exterior
of the middle core radius picks up exactly the whole matching layer. -/
private lemma layer_indicator {S : Taper L δ} {M : Distance L δ}
    (hd : 0 < δ) (hu : δ < 1)
    (hj : d.jet = jet S M P standardCut standardSwitch β δ α b) (s t k q : ℝ) (y : Space) :
    {x | δ^2 / 2 ≤ distSeg L x}.indicator (fun x => (d.jet x).energy s t k q) y =
      layerEnergy M standardSwitch s t k q α b y := by
  by_cases hy : δ^2 / 2 ≤ distSeg L y
  · rw [indicator_of_mem (show y ∈ {x | δ^2 / 2 ≤ distSeg L x} from hy), hj,
      split_energy S M P standardCut standardSwitch s t k q β α b hd hu hd]
    unfold slab
    split
    · rename_i hz
      rw [dist_eq (Ioo_subset_Icc_self hz)] at hy
      have hr : δ^2 * S.s (height y) / 2 ≤ radius y := by
        nlinarith [mul_le_mul_of_nonneg_left (S.range _ hz).2 (sq_nonneg δ)]
      have hc : 1/2 ≤ δ * (radius y / scale S δ (height y)) := by
        rw [← mul_div_assoc, le_div_iff₀ (scale_pos S hd hd hz), scale]
        nlinarith [mul_le_mul_of_nonneg_left hr hd.le]
      simp [innerEnergy, innerJet, axialSlope, cut_large P standardCut hc,
        cut_deriv_zero P hd hc, cylJet, Jet.energy, Jet.det]
    · exact zero_add _
  · rw [indicator_of_notMem (show y ∉ {x | δ^2 / 2 ≤ distSeg L x} from hy)]
    have hm : M.d y ≤ δ^2 := by linarith [(abs_le.mp (M.approx y)).2, sq_nonneg δ]
    simp [layerEnergy, layerJet, angle_off standardSwitch hd hu α (M.pos y) (.inl hm),
      meridian, Jet.energy, Jet.det]

private lemma move_layer (hL : 0 < ‖p - n‖) (hp : place Q n (tip ‖p - n‖) = p)
    (hd : 0 < δ) (hu : δ < 1) (ha : AtScale P ‖p - n‖ δ δ s t k q α b β d) :
    |∫ x in {x | δ^2 / 2 ≤ Metric.infDist x (segment ℝ n p)},
      ((transport Q n d).jet x).energy s t k q| ≤
      stiffness s t k q * (4*α*standardSwitch.B)^2 * shell ‖p - n‖ δ := by
  obtain ⟨S, M, hj⟩ := ha.jet_eq
  let A := {y | δ^2 / 2 ≤ distSeg ‖p - n‖ y}
  have hm : MeasurableSet A := measurableSet_le measurable_const (dist_cont _).measurable
  have he : {x | δ^2 / 2 ≤ Metric.infDist x (segment ℝ n p)} = (place Q n).symm ⁻¹' A := by
    ext x
    simp only [mem_preimage, A, mem_ofPred_eq, distance_segment hL, distance_back Q hp]
  rw [he, ← integral_indicator (hm.preimage (place Q n).symm.continuous.measurable)]
  refine le_trans (le_of_eq (congrArg abs ?_))
    (layer_integral M standardSwitch (steiner_formula hL) hd hu s t k q α b).2
  rw [← integral_back Q n (layerEnergy M standardSwitch s t k q α b)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => layer_indicator hd hu hj s t k q ((place Q n).symm x)

/-- Transfer all the approximation data while keeping the chosen director. -/
private lemma move_estimate (hL : 0 < ‖p - n‖) (hp : place Q n (tip ‖p - n‖) = p)
    (hv : polar b α = Q.Oᵀ *ᵥ v) (hd : 0 < δ) (hu : δ < 1/8) (hR : upper δ ≤ R)
    (he : error P standardCut standardSwitch ‖p - n‖ s t k q α δ δ < ε)
    (hlay : stiffness s t k q * (4*α*standardSwitch.B)^2 * shell ‖p - n‖ δ < ε)
    (ha : AtScale P ‖p - n‖ δ δ s t k q α b β d) :
    let a := transport Q n d
    Competitor p n v a ∧ Index a.n p 1 ∧ Index a.n n (-1) ∧
    (¬ ContinuousAt a.n n ∧ ¬ ContinuousAt a.n p) ∧
    (∀ x, R ≤ Metric.infDist x (segment ℝ n p) → a.n x = v) ∧
    Integrable (fun x => (a.jet x).energy s t k q) ∧
    |Global.energy a s t k q - 4*π*keff (min s t) k*‖p - n‖| < ε ∧
    |∫ x in {x | δ^2 / 2 ≤ Metric.infDist x (segment ℝ n p)}, (a.jet x).energy s t k q| < ε := by
  have had := ha.admissible
  rw [hv] at had
  have hs (x : Space) (hn : x ≠ 0) (ht : x ≠ tip ‖p - n‖) :=
    had.1 x (off_endpoints hn ht)
  have hc := had.2.2.2.1
  obtain ⟨hpos, hneg⟩ := indices (p := p) (n := n) (d := transport Q n d)
    ⟨Q, d, hp, rfl, aligned_transport Q n d, hc, hc.face_flux⟩
  refine ⟨⟨?_, gradient_transport Q n ?_ had.2.1,
    (volume_back Q n).integrable_comp_of_integrable had.2.2.1,
    compact_transport Q n d v (had.compact hL), hpos, hneg⟩, hpos, hneg, ⟨?_, ?_⟩, ?_,
    (volume_back Q n).integrable_comp_of_integrable ha.finite, ?_,
    (move_layer hL hp hd (by linarith) ha).trans_lt hlay⟩
  · intro x hx
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
    apply ContDiffAt.contDiffWithinAt
    apply smooth_transport
    apply hs
    · intro h
      apply hx.2
      rw [← (place Q n).apply_symm_apply x, h, place_zero]
    · intro h
      apply hx.1
      rw [← (place Q n).apply_symm_apply x, h, hp]
  · filter_upwards [volume.ae_ne (0 : Space), volume.ae_ne (tip ‖p - n‖)] with y hy hz
    exact (hs y hy hz).differentiableAt (by simp)
  · simpa only [place_zero] using singular_transport Q n d 0 hc.singular.1
  · simpa only [hp] using singular_transport Q n d (tip ‖p - n‖) hc.singular.2
  · intro x hx
    have hdist : upper δ ≤ distSeg ‖p - n‖ ((place Q n).symm x) := by
      rw [distance_segment hL, distance_back Q hp]
      exact hR.trans hx
    rw [transport_n, had.2.2.2.2 _ hdist, Matrix.mulVec_mulVec,
      mul_eq_one_comm.mp Q.ortho, Matrix.one_mulVec]
  · change |Global.energy (transport Q n d) s t k q - target ‖p - n‖ s t k| < ε
    rw [Global.energy, ← elastic_eq, elastic_transport]
    exact ha.bound.trans_lt he

/-- Keep the angular equation when selecting the ideal planar profile. -/
private lemma ode_profile (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (bloch : Bool)
    (hc : (if bloch then t else s) = min s t) :
    ∃ P : Profile, P.θ 1 = π / 2 ∧
      (∀ r : ℝ, 0 < r → deriv P.θ r = -Escape.angularRate (min s t) k bloch (P.θ r) / r) ∧
      ∀ β, Phase bloch β → Ideal P s t k (min s t) β := by
  have hm := lt_min hs ht
  obtain ⟨u, h⟩ := Escape.full_exists hm hk bloch
  refine ⟨profile hm hk h, ?_, ?_, fun _ hβ => ideal hm hk h hc hβ _⟩
  · change AxisSmooth.theta (min s t) k bloch u 1 = π / 2
    rw [AxisSmooth.theta_eq_arccos hm hk h zero_lt_one, Real.log_one, h.zero, Real.arccos_zero]
  · intro r hr
    simp only [IdealTube.profile]
    rw [deriv_theta hm hk h hr, (h.ode _).deriv,
      Escape.speed_to_angle hm hk bloch (h.mem _), AxisSmooth.theta_eq_arccos hm hk h hr]

/-- On the inner half of the core radius, the cutoff is identically one.
Rescaling preserves the angular equation and places the equator there. -/
private lemma core_angle {m : ℝ} {bloch : Bool} (hP : P.θ 1 = π / 2)
    (hode : ∀ r : ℝ, 0 < r → deriv P.θ r = -Escape.angularRate m k bloch (P.θ r) / r)
    (hd : 0 < δ) (hu : δ < 1/8) :
    let θ := fun r => cut P standardCut δ (r / (δ * δ^2))
    let w := δ^2 / 2
    ContDiff ℝ ∞ θ ∧ θ 0 = π ∧ θ w = 0 ∧ (∃ r ∈ Ioo 0 (w/2), θ r = π/2) ∧
    ∀ r ∈ Ioo 0 (w/2), r * deriv θ r = -Escape.angularRate m k bloch (θ r) := by
  have hp : 0 < δ * δ^2 := by positivity
  refine ⟨(cut_smooth P standardCut δ).comp (contDiff_id.div_const _), ?_, ?_, ?_, ?_⟩
  · simp only [zero_div, cut_zero]
  · apply cut_large
    exact le_of_eq (by field_simp)
  · refine ⟨δ * δ^2, ⟨hp, ?_⟩, ?_⟩
    · nlinarith [mul_lt_mul_of_pos_right hu (sq_pos_of_pos hd)]
    · dsimp only
      rw [div_self hp.ne', (cut_small P standardCut (show δ * 1 < 1/4 by linarith)).1, hP]
  · intro r hr
    have hr' := hr.1
    have hc : δ * (r / (δ * δ^2)) < 1/4 := by
      rw [← mul_div_assoc, div_lt_iff₀ hp]
      nlinarith [mul_lt_mul_of_pos_left hr.2 hd]
    obtain ⟨hcut, hder⟩ := cut_small P standardCut hc
    have h := ((cut_smooth P standardCut δ).differentiable (by simp) (r / (δ * δ^2))).hasDerivAt
    have hchain := (h.comp r ((hasDerivAt_id' r).div_const (δ * δ^2))).deriv
    dsimp only [Function.comp_def] at hchain ⊢
    rw [hchain, hcut, hder, hode _ (div_pos hr' hp)]
    field_simp

private lemma face_radius (z φ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    radius (facePoint z r φ) = r := by
  change Real.sqrt ((r * Real.cos φ)^2 + (r * Real.sin φ)^2) = r
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr]

private lemma move_core (Q : Frame) (n : Space) (hd : 0 < δ)
    (ha : AtScale P L δ δ s t k q α b β d)
    {z r : ℝ} (hz : z ∈ Icc δ (L - δ)) (hr : r ∈ Icc 0 (δ^2 / 2)) (φ : ℝ) :
    let y := facePoint z r φ
    let x := place Q n y
    (transport Q n d).n x = Q.O *ᵥ polar (φ + β) (cut P standardCut δ (r / (δ * δ^2))) ∧
    splay (transport Q n d).n x = splay d.n y ∧
    twist (transport Q n d).n x = twist d.n y := by
  have hy : height (facePoint z r φ) ∈ Icc δ (L - δ) := hz
  have hρ := face_radius z φ hr.1
  refine ⟨?_, move_invariants Q n (ha.smooth_middle hd hy)⟩
  rw [transport_n, AffineIsometryEquiv.symm_apply_apply,
    ha.core _ hy (hρ.le.trans hr.2), hρ]
  rcases hr.1.eq_or_lt with h | h
  · subst r
    simp [cut_zero, disk, polar]
  · rw [on_disk _ _ _ _ _ h]

/-- Synchronize the two error bounds when both modes are available. Each
mode can use its own planar profile, fixed before shrinking the tube. -/
private lemma common_scale (s t k q α : ℝ) (hL : 0 < L) (hR : 0 < R) (he : 0 < ε)
    {A B : ℝ → ℝ → Prop} :
    let realize := fun (F : ℝ → ℝ → Prop) => ∃ P : Profile,
      ∀ δ : ℝ, 0 < δ → δ < 1/8 → 2*δ < L → upper δ ≤ R →
        error P standardCut standardSwitch L s t k q α δ δ < ε →
        stiffness s t k q * (4*α*standardSwitch.B)^2 * shell L δ < ε → F δ (δ^2 / 2)
    (s ≤ t → realize A) → (t ≤ s → realize B) →
      ∃ δ w : ℝ, 0 < δ ∧ δ < R ∧ 2*δ < L ∧ 0 < w ∧ w < R ∧
        (s ≤ t → A δ w) ∧ (t ≤ s → B δ w) := by
  intro realize hA hB
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < δ ∧ δ < 1/8 ∧ 2*δ < L ∧ upper δ ≤ R := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hL)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hR))] with δ hd hu hl hr
    exact ⟨hd, hu, by linarith, by unfold upper; linarith⟩
  have layer : Tendsto (fun δ => stiffness s t k q * (4*α*standardSwitch.B)^2 * shell L δ)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (shell_tendsto L).const_mul (stiffness s t k q * (4*α*standardSwitch.B)^2)
  have fit {C : Prop} {F : ℝ → ℝ → Prop} (h : C → realize F) :
      ∀ᶠ δ : ℝ in 𝓝[>] 0, C → F δ (δ^2 / 2) := by
    by_cases hc : C
    · obtain ⟨P, hP⟩ := h hc
      filter_upwards [small, (error_tendsto P standardCut standardSwitch L s t k q α).eventually
        (gt_mem_nhds he), layer.eventually (gt_mem_nhds he)] with δ hδ herr hlay
      exact fun _ => hP δ hδ.1 hδ.2.1 hδ.2.2.1 hδ.2.2.2 herr hlay
    · exact Eventually.of_forall fun _ h' => (hc h').elim
  obtain ⟨δ, ⟨hd, hu, hl, hr⟩, ha, hb⟩ := (small.and ((fit hA).and (fit hB))).exists
  unfold upper at hr
  refine ⟨δ, δ^2 / 2, hd, by linarith, hl, by positivity, ?_, ha, hb⟩
  nlinarith

/-- Theorem 1(b). In one proper frame pointing from n to p, the approximants
have the stated profiles on the closed middle cylinder, including its axis.
The angular ODE holds for 0 < r < w/2. The region at distance at least w
from the segment contains the full matching layer, and its energy has
absolute value below ε. At equal moduli all three fields share the same
cylinder. -/
theorem recovery_profiles {p n : Space} {v : Coord} (hv : UnitVec v)
    (hL : 0 < ‖p - n‖) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (R ε : ℝ) (hR : 0 < R) (he : 0 < ε) :
    ∃ Q : Frame, ‖p - n‖ • (WithLp.toLp 2 Q.axis : Space) + n = p ∧
    ∃ δ w : ℝ, 0 < δ ∧ δ < R ∧ 2*δ < ‖p - n‖ ∧ 0 < w ∧ w < R ∧
      let approx := fun d : Director =>
        Competitor p n v d ∧ Index d.n p 1 ∧ Index d.n n (-1) ∧
        (¬ ContinuousAt d.n n ∧ ¬ ContinuousAt d.n p) ∧
        (∀ x, R ≤ Metric.infDist x (segment ℝ n p) → d.n x = v) ∧
        Integrable (fun x => (d.jet x).energy s t k q) ∧
        |Global.energy d s t k q - 4*π*keff (min s t) k*‖p - n‖| < ε ∧
        |∫ x in {x | w ≤ Metric.infDist x (segment ℝ n p)}, (d.jet x).energy s t k q| < ε
      let core := fun F : Space → ℝ → ℝ → Prop =>
        ∀ z ∈ Icc δ (‖p - n‖ - δ), ∀ r ∈ Icc 0 w, ∀ φ : ℝ,
          F (chart Q n (WithLp.toLp 2 ![r*Real.cos φ, r*Real.sin φ, z])) r φ
      let u := fun φ a : ℝ =>
        Q.O *ᵥ ![Real.sin a * Real.cos φ, Real.sin a * Real.sin φ, Real.cos a]
      let angle := fun θ rate : ℝ → ℝ =>
        ContDiff ℝ ∞ θ ∧ θ 0 = π ∧ θ w = 0 ∧ (∃ r ∈ Ioo 0 (w/2), θ r = π/2) ∧
        ∀ r ∈ Ioo 0 (w/2), r * deriv θ r = -rate (θ r)
      (s ≤ t → ∃ (d : Director) (θ : ℝ → ℝ), approx d ∧
        angle θ (fun a => √s * Real.sin a / √(s * Real.cos a ^ 2 + k * Real.sin a ^ 2)) ∧
        core fun x r φ => d.n x = u φ (θ r) ∧ twist d.n x = 0) ∧
      (t ≤ s → ∃ (a b : Director) (θ : ℝ → ℝ), approx a ∧ approx b ∧
        angle θ (fun c => Real.sin c * √(Real.cos c ^ 2 + (k/t) * Real.sin c ^ 2)) ∧
        a.n ≠ b.n ∧ Global.energy a s t k q = Global.energy b s t k q ∧
        (∀ x, (a.jet x).energy s t k q = (b.jet x).energy s t k q) ∧
        core fun x r φ => a.n x = u (φ + π/2) (θ r) ∧ b.n x = u (φ - π/2) (θ r) ∧
          splay a.n x = 0 ∧ splay b.n x = 0 ∧ twist a.n x = -twist b.n x) := by
  obtain ⟨Q, hp⟩ := align p n hL
  obtain ⟨α, b, _, hb⟩ := far_angles (unit_back Q hv)
  refine ⟨Q, (place_tip Q n _).symm.trans hp, ?_⟩
  apply common_scale s t k q α hL hR he
  · intro hst
    obtain ⟨P, hP, hode, hi⟩ := ode_profile hs ht hk false (min_eq_left hst).symm
    rw [min_eq_left hst] at hode
    refine ⟨P, ?_⟩
    intro δ hd hu hl hr herr hlay
    obtain ⟨d, ha, htwi⟩ :=
      recover_neel_of_ideal hP (hi 0 rfl) hd (by linarith) hl hd hu q α b
    refine ⟨transport Q n d, _, move_estimate hL hp hb hd hu hr herr hlay ha,
      core_angle hP hode hd hu, ?_⟩
    intro z hz r hρ φ
    obtain ⟨hmap, _, ht'⟩ := move_core Q n hd ha hz hρ φ
    rw [add_zero] at hmap
    have hrad := (face_radius z φ hρ.1).le.trans hρ.2
    exact ⟨hmap, ht'.trans (htwi (facePoint z r φ) hz hrad).2⟩
  · intro hts
    obtain ⟨P, hP, hode, hi⟩ := ode_profile hs ht hk true (min_eq_right hts).symm
    rw [min_eq_right hts] at hode
    refine ⟨P, ?_⟩
    intro δ hd hu hl hr herr hlay
    obtain ⟨a, c, ha, hc, hne, heq, hden, hcore⟩ :=
      recover_bloch_of_ideal hP (hi _ (.inl rfl)) (hi _ (.inr rfl)) hd (by linarith) hl hd hu q α b
    refine ⟨transport Q n a, transport Q n c, _, move_estimate hL hp hb hd hu hr herr hlay ha,
      move_estimate hL hp hb hd hu hr herr hlay hc, core_angle hP hode hd hu, ?_, ?_,
      fun x => hden ((place Q n).symm x), ?_⟩
    · intro h
      apply hne
      rw [← aligned_transport Q n a, ← aligned_transport Q n c]
      exact congrArg (inChart Q n) h
    · rw [Global.energy, Global.energy, ← elastic_eq, ← elastic_eq, elastic_transport,
        elastic_transport, heq]
    · intro z hz r hρ φ
      obtain ⟨h₁, hs₁, ht₁⟩ := move_core Q n hd ha hz hρ φ
      obtain ⟨h₂, hs₂, ht₂⟩ := move_core Q n hd hc hz hρ φ
      obtain ⟨_, _, _, hsa, hsc, htw⟩ :=
        hcore (facePoint z r φ) hz ((face_radius z φ hρ.1).le.trans hρ.2)
      exact ⟨h₁, h₂, hs₁.trans hsa, hs₂.trans hsc,
        ht₁.trans (htw.trans (congrArg Neg.neg ht₂.symm))⟩

end Nematic.Pair
