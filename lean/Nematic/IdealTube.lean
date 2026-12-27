-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.AxisSmooth
public import Nematic.EscapeArea
public import Nematic.Tubes
public import Nematic.IdealTubeCore

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff

namespace Nematic.IdealTube

open Tubes

/-! Step 1.5. Transfer the full logarithmic profile to the smooth radial
angle used in the recovery. The two constructions use different adapted
frames, so we compare their scalar densities with the polar Jacobian. -/

variable {s t k β : ℝ}

section Profiles

variable {m : ℝ} {twist : Bool} {u : ℝ → ℝ}

/-- The two circular orientations and the radial orientation. -/
def Phase (twist : Bool) (β : ℝ) : Prop :=
  if twist then β = π / 2 ∨ β = -(π / 2) else β = 0

/-- Convert the logarithmic angular derivative to physical radius at R = 1. -/
theorem deriv_theta (hm : 0 < m) (hk : 0 < k) (h : Escape.Full m k twist u)
    {r : ℝ} (hr : 0 < r) :
    deriv (AxisSmooth.theta m k twist u) r =
      Escape.angleSpeed (u (Real.log r)) (deriv u (Real.log r)) / r := by
  have he : AxisSmooth.theta m k twist u =ᶠ[𝓝 r] Escape.angle u ∘ Real.log := by
    filter_upwards [Ioi_mem_nhds hr] with a ha
    exact AxisSmooth.theta_eq_arccos hm hk h ha
  have hd := Escape.angle_deriv (h.mem (Real.log r)) (h.hasDeriv (Real.log r))
  rw [he.deriv_eq, (hd.comp r (Real.hasDerivAt_log hr.ne')).deriv, div_eq_mul_inv]

private lemma compare_energy (hβ : Phase twist β) (s t k q θ d r : ℝ) :
    (cylJet β θ (d/r) (Real.sin θ/r) 0).energy s t k q =
      (Escape.axisJet twist r (Real.sin θ) (Real.cos θ) d).energy s t k q := by
  cases twist
  · change β = 0 at hβ
    subst β
    simp [cylJet, Escape.axisJet, Jet.energy, Jet.det]
    ring
  · change β = π / 2 ∨ β = -(π / 2) at hβ
    rcases hβ with rfl | rfl <;>
      simp [cylJet, Escape.axisJet, Jet.energy, Jet.det] <;> ring

/-- The pointwise bridge holds for every null coefficient, before integration. -/
theorem radial_energy (hm : 0 < m) (hk : 0 < k) (h : Escape.Full m k twist u)
    (hβ : Phase twist β) (s t b q : ℝ) {r : ℝ} (hr : 0 < r) :
    radialEnergy s t b q β (AxisSmooth.theta m k twist u) r =
      (Escape.radialJet twist u 1 r).energy s t b q := by
  have hx := h.mem (Real.log r)
  rw [radialEnergy, deriv_theta hm hk h hr, compare_energy hβ,
    AxisSmooth.theta_eq_arccos hm hk h hr, Real.sin_arccos,
    Real.cos_arccos hx.1.le hx.2.le, Escape.radialJet, Escape.logRadius, div_one]
  rfl

/-- At equal constants the energy comparison is exactly the comparison of
the squared gradients, including the weight in the polar integral. -/
theorem finite_plane (hm : 0 < m) (hk : 0 < k) (h : Escape.Full m k twist u) :
    FinitePlane (radialGrad (AxisSmooth.theta m k twist u)) := by
  have hβ : Phase twist (if twist then π / 2 else 0) := by
    cases twist <;> simp [Phase]
  have he : EqOn (fun r => 2 * π * r * radialGrad (AxisSmooth.theta m k twist u) r)
      (Escape.radialGrad twist u 1) (Ioi 0) := by
    intro r hr
    have ha := radial_energy hm hk h hβ 1 1 1 1 hr
    rw [radialEnergy, Jet.equal_energy, Jet.equal_energy, cyl_grad] at ha
    dsimp only [Escape.radialGrad, radialGrad]
    exact congrArg (fun e => 2 * π * r * e) (by linarith only [ha])
  exact (integrableOn_congr_fun he measurableSet_Ioi).mpr (h.finite_grad hm hk zero_lt_one).1

/-- The smooth extension fixes the angle at the origin. Only the positive
half-line enters the full cross section. -/
def profile (hm : 0 < m) (hk : 0 < k) (h : Escape.Full m k twist u) : Profile where
  θ := AxisSmooth.theta m k twist u
  smooth := AxisSmooth.smooth_theta hm hk h
  atZero := AxisSmooth.theta_zero ..
  finite := finite_plane hm hk h
  A := (AxisSmooth.tail hm hk h).choose
  tail := (AxisSmooth.tail hm hk h).choose_spec

theorem axis (hm : 0 < m) (hk : 0 < k) (h : Escape.Full m k twist u) (β : ℝ) :
    AxisRegular (profile hm hk h) β :=
  AxisSmooth.axis_regular hm hk h β

/-- The full energy identity for the same angle as in the smooth extension. -/
theorem plane_energy (hm : 0 < m) (hk : 0 < k) (h : Escape.Full m k twist u)
    (hβ : Phase twist β) (hc : (if twist then t else s) = m) (q : ℝ) :
    plane (radialEnergy s t k q β (profile hm hk h).θ) = 4 * π * keff m k := by
  refine Eq.trans ?_ (h.radial_full hm hk s t q zero_lt_one hc).2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  exact congrArg (fun e => 2 * π * r * e) (radial_energy hm hk h hβ s t k q hr)

/-- A single smooth profile works for every handedness of the selected
mode and every null coefficient. -/
theorem ideal (hm : 0 < min s t) (hk : 0 < k) (h : Escape.Full (min s t) k twist u)
    (hc : (if twist then t else s) = min s t) (hβ : Phase twist β) (q : ℝ) :
    Ideal (profile hm hk h) s t k q β :=
  ⟨axis hm hk h β, plane_energy hm hk h hβ hc q⟩

/-- The reference circle is the equator. Its image distinguishes the two
Bloch fields even after the outer cutoff and the matching layer are added. -/
theorem exists_profile (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (twist : Bool)
    (hc : (if twist then t else s) = min s t) :
    ∃ P : Profile, P.θ 1 = π / 2 ∧ ∀ β, Phase twist β → Ideal P s t k (min s t) β := by
  have hm := lt_min hs ht
  obtain ⟨u, h⟩ := Escape.full_exists hm hk twist
  refine ⟨profile hm hk h, ?_, fun _ hβ => ideal hm hk h hc hβ _⟩
  change AxisSmooth.theta (min s t) k twist u 1 = π / 2
  rw [AxisSmooth.theta_eq_arccos hm hk h zero_lt_one, Real.log_one, h.zero, Real.arccos_zero]

theorem neel (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hst : s ≤ t) :
    ∃ P : Profile, Ideal P s t k (min s t) 0 := by
  obtain ⟨P, _, h⟩ := exists_profile hs ht hk false (min_eq_left hst).symm
  exact ⟨P, h 0 rfl⟩

theorem bloch (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hts : t ≤ s) :
    ∃ P : Profile, Ideal P s t k (min s t) (π / 2) ∧
      Ideal P s t k (min s t) (-(π / 2)) := by
  obtain ⟨P, _, h⟩ := exists_profile hs ht hk true (min_eq_right hts).symm
  exact ⟨P, h _ (.inl rfl), h _ (.inr rfl)⟩

/-- Input for recovery when the orientation is immaterial. At a tie both
`neel` and `bloch` apply, with their respective radial profiles. -/
theorem exists_ideal (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    ∃ (P : Profile) (β : ℝ), Ideal P s t k (min s t) β := by
  rcases le_total s t with hst | hts
  · obtain ⟨P, h⟩ := neel hs ht hk hst
    exact ⟨P, 0, h⟩
  · obtain ⟨P, h, _⟩ := bloch hs ht hk hts
    exact ⟨P, π / 2, h⟩

end Profiles

section Core

variable {L δ η α b : ℝ} {P : Profile} {S : Taper L δ} {M : Distance L δ}
  {C : Cutoff} {U : Switch} {d dPos dNeg : Director}

/-- Inside the untapered core, the director itself is the cut planar field.
This holds all the way to the axis, where the polar map is regular. -/
theorem core_map (hn : d.n = texture S M P C U β η α b)
    (hd : 0 < δ) (hu : δ < 1) (x : Space) (hz : height x ∈ Icc δ (L - δ))
    (hx : radius x ≤ δ^2 / 2) :
    d.n x = disk β (cut P C η (radius x / (η * δ^2))) x := by
  have hz' : height x ∈ Ioo 0 L := ⟨hd.trans_le hz.1, by linarith [hz.2]⟩
  have hr : distSeg L x ≤ 7/8 * δ^2 := by
    rw [dist_eq (Ioo_subset_Icc_self hz')]
    nlinarith
  rw [hn, texture, outer_off M U α b hd hu hr, add_sub_cancel_right, innerMap,
    ite_eq_left hz', scale, (S.middle _ hz).1, mul_one]

/-- Vanishing twist in the Néel core, for the jet of the recovered director. -/
theorem core_neel (hj : d.jet = jet S M P C U 0 η α b)
    (hd : 0 < δ) (x : Space) (hz : height x ∈ Icc δ (L - δ)) (hx : radius x ≤ δ^2 / 2) :
    (d.jet x).c - (d.jet x).b = 0 := by
  rw [hj, core_jet S M C U η α b hd x hz hx]
  exact neel_twist ..

/-- Vanishing splay for both handednesses and opposite signed core twists. -/
theorem core_bloch (hjPos : dPos.jet = jet S M P C U (π / 2) η α b)
    (hjNeg : dNeg.jet = jet S M P C U (-(π / 2)) η α b)
    (hd : 0 < δ) (x : Space) (hz : height x ∈ Icc δ (L - δ)) (hx : radius x ≤ δ^2 / 2) :
    (dPos.jet x).a + (dPos.jet x).d = 0 ∧ (dNeg.jet x).a + (dNeg.jet x).d = 0 ∧
    (dPos.jet x).c - (dPos.jet x).b = -((dNeg.jet x).c - (dNeg.jet x).b) := by
  rw [hjPos, hjNeg, core_jet (β := π / 2) S M C U η α b hd x hz hx,
    core_jet (β := -(π / 2)) S M C U η α b hd x hz hx]
  refine ⟨bloch_splay _ _ _ Real.cos_pi_div_two, bloch_splay _ _ _ (by simp), ?_⟩
  simp [cylJet]
  ring

/-- Equal energy density everywhere, even where the taper has nonzero
axial derivative. The outer matching layer does not depend on handedness. -/
theorem bloch_energy (hjPos : dPos.jet = jet S M P C U (π / 2) η α b)
    (hjNeg : dNeg.jet = jet S M P C U (-(π / 2)) η α b) (s t k q : ℝ) (x : Space) :
    (dPos.jet x).energy s t k q = (dNeg.jet x).energy s t k q := by
  rw [hjPos, hjNeg, jet, jet]
  split
  · simp only [innerJet, cylJet, Jet.energy, Jet.det, Real.cos_neg, Real.sin_neg]
    ring
  · rfl

end Core

section Recovery

variable {L δ η α b q : ℝ} {P : Profile} {d : Director} {x : Space}

/-- Quantitative recovery at fixed scales. The equator is inside the region
where the cutoff is one, so it records the physical azimuthal orientation. -/
structure AtScale (P : Profile) (L δ η s t k q α b β : ℝ) (d : Director) : Prop where
  admissible : Admissible L (polar b α) (upper δ) d
  valid : ∀ x, 0 < radius x → Valid d.n (d.jet x) x
  finite : Integrable (fun x => (d.jet x).energy s t k q)
  bound : |d.elastic whole s t k q - target L s t k| ≤
    error P standardCut standardSwitch L s t k q α δ η
  core : ∀ x, height x ∈ Icc δ (L - δ) → radius x ≤ δ^2 / 2 →
    d.n x = disk β (cut P standardCut η (radius x / (η * δ^2))) x
  equator : ∀ z ∈ Icc δ (L - δ), ∀ φ, d.n (facePoint z (η * δ^2) φ) = polar (φ + β) (π / 2)
  jet_eq : ∃ (S : Taper L δ) (M : Distance L δ),
    d.jet = jet S M P standardCut standardSwitch β η α b

theorem AtScale.smooth_middle (h : AtScale P L δ η s t k q α b β d)
    (hd : 0 < δ) (hz : height x ∈ Icc δ (L - δ)) : ContDiffAt ℝ ∞ d.n x :=
  h.admissible.1 x (.inr ⟨(hd.trans_le hz.1).ne', (show height x < L by linarith [hz.2]).ne⟩)

theorem AtScale.splay_zero (h : AtScale P L δ η s t k q α b β d) (hd : 0 < δ)
    (hj : ∀ y, height y ∈ Icc δ (L - δ) → radius y ≤ δ^2 / 2 →
      (d.jet y).a + (d.jet y).d = 0)
    (hz : height x ∈ Icc δ (L - δ)) (hx : radius x ≤ δ^2 / 2) : splay d.n x = 0 := by
  apply core_extend hd hz hx (continuous_invariants (h.smooth_middle hd hz)).1
  intro y hy hr hp
  exact (classical_invariants (h.smooth_middle hd hy) (h.valid y hp)).1.trans (hj y hy hr)

/-- Keep the jet identity from the recovery theorem to evaluate the invariants
on the same field that satisfies the energy estimate. -/
theorem at_scale (S : Taper L δ) (M : Distance L δ)
    (hd : 0 < δ) (hu : δ < 1) (hl : 2 * δ < L) (he : 0 < η) (he' : η < 1/8)
    (hP : P.θ 1 = π / 2) (I : Ideal P s t k (min s t) β) (q α b : ℝ) :
    ∃ d : Director, AtScale P L δ η s t k q α b β d ∧
      d.jet = jet S M P standardCut standardSwitch β η α b := by
  have hL : 0 < L := by linarith
  obtain ⟨d, hn, hj, ha, hi, hb⟩ := Tubes.recover S M P standardCut standardSwitch
    polar_formula (steiner_formula hL) hd hu hl he he' s t k q β α b (I.change_null q)
  have hc := core_map hn hd hu
  have hv : ∀ x, 0 < radius x → Valid d.n (d.jet x) x := by
    rw [hn, hj]
    exact jet_valid S M P standardCut standardSwitch β α b hd hu he
  refine ⟨d, ⟨ha, hv, hi, hb, hc, ?_, ⟨S, M, hj⟩⟩, hj⟩
  intro z hz φ
  have hw : 0 < η * δ^2 := by positivity
  obtain ⟨hz', hr⟩ := face_coords z (η * δ^2) φ hw
  have hs : η * δ^2 ≤ δ^2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show η ≤ 1/2 by linarith) (sq_nonneg δ)]
  rw [hc _ (hz'.symm ▸ hz) (hr.le.trans hs), hr, div_self hw.ne',
    (cut_small P standardCut (show η * 1 < 1/4 by linarith)).1, hP, on_disk _ _ _ _ _ hw]

/-- Recover the specified radial profile so its differential equation
can be used on the part of the core where the cutoff is one. -/
theorem recover_neel_of_ideal (hP : P.θ 1 = π / 2) (h : Ideal P s t k (min s t) 0)
    (hd : 0 < δ) (hu : δ < 1) (hl : 2 * δ < L) (he : 0 < η) (he' : η < 1/8)
    (q α b : ℝ) :
    ∃ d : Director, AtScale P L δ η s t k q α b 0 d ∧
      ∀ x, height x ∈ Icc δ (L - δ) → radius x ≤ δ^2 / 2 →
        (d.jet x).c - (d.jet x).b = 0 ∧ twist d.n x = 0 := by
  have hL : 0 < L := by linarith
  obtain ⟨d, ha, hj⟩ := at_scale (standardTaper hd hl) (standardDistance hL hd)
    hd hu hl he he' hP h q α b
  refine ⟨d, ha, fun x hz hx => ⟨core_neel hj hd x hz hx, ?_⟩⟩
  apply core_extend hd hz hx (continuous_invariants (ha.smooth_middle hd hz)).2
  intro y hy hr hp
  exact (classical_invariants (ha.smooth_middle hd hy) (ha.valid y hp)).2.trans
    (core_neel hj hd y hy hr)

/-- Near-minimizers in the radial mode with vanishing twist throughout the
untapered core. The profile is fixed before choosing the two small scales. -/
theorem recover_neel (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hst : s ≤ t) :
    ∃ P : Profile, Ideal P s t k (min s t) 0 ∧
      ∀ {L δ η : ℝ}, 0 < δ → δ < 1 → 2 * δ < L → 0 < η → η < 1/8 →
      ∀ q α b : ℝ, ∃ d : Director, AtScale P L δ η s t k q α b 0 d ∧
        ∀ x, height x ∈ Icc δ (L - δ) → radius x ≤ δ^2 / 2 →
          (d.jet x).c - (d.jet x).b = 0 ∧ twist d.n x = 0 := by
  obtain ⟨P, hP, h⟩ := exists_profile hs ht hk false (min_eq_left hst).symm
  exact ⟨P, h 0 rfl, fun {_ _ _} => recover_neel_of_ideal hP (h 0 rfl)⟩

/-- Both handednesses for a specified common circular profile. -/
theorem recover_bloch_of_ideal (hP : P.θ 1 = π / 2)
    (hp : Ideal P s t k (min s t) (π / 2)) (hn : Ideal P s t k (min s t) (-(π / 2)))
    (hd : 0 < δ) (hu : δ < 1) (hl : 2 * δ < L) (he : 0 < η) (he' : η < 1/8)
    (q α b : ℝ) :
    ∃ dPos dNeg : Director,
      AtScale P L δ η s t k q α b (π / 2) dPos ∧
      AtScale P L δ η s t k q α b (-(π / 2)) dNeg ∧
      dPos.n ≠ dNeg.n ∧
      dPos.elastic whole s t k q = dNeg.elastic whole s t k q ∧
      (∀ x, (dPos.jet x).energy s t k q = (dNeg.jet x).energy s t k q) ∧
      ∀ x, height x ∈ Icc δ (L - δ) → radius x ≤ δ^2 / 2 →
        (dPos.jet x).a + (dPos.jet x).d = 0 ∧ (dNeg.jet x).a + (dNeg.jet x).d = 0 ∧
        (dPos.jet x).c - (dPos.jet x).b = -((dNeg.jet x).c - (dNeg.jet x).b) ∧
        splay dPos.n x = 0 ∧ splay dNeg.n x = 0 ∧ twist dPos.n x = -twist dNeg.n x := by
  have hL : 0 < L := by linarith
  obtain ⟨dPos, hap, hjp⟩ := at_scale (standardTaper hd hl) (standardDistance hL hd)
    hd hu hl he he' hP hp q α b
  obtain ⟨dNeg, han, hjn⟩ := at_scale (standardTaper hd hl) (standardDistance hL hd)
    hd hu hl he he' hP hn q α b
  have heqE := bloch_energy hjp hjn s t k q
  refine ⟨dPos, dNeg, hap, han, ?_, ?_, heqE, ?_⟩
  · intro heq
    have hz : δ ∈ Icc δ (L - δ) := ⟨le_rfl, by linarith⟩
    have heq' := congrFun heq (facePoint δ (η * δ^2) 0)
    rw [hap.equator δ hz, han.equator δ hz] at heq'
    have hy := congrFun heq' 1
    norm_num [polar] at hy
  · rw [elastic_eq, elastic_eq, funext heqE]
  intro x hz hx
  have hc := core_bloch hjp hjn hd
  obtain ⟨hp, hn, ht⟩ := hc x hz hx
  refine ⟨hp, hn, ht, hap.splay_zero hd (fun y hy hr => (hc y hy hr).1) hz hx,
    han.splay_zero hd (fun y hy hr => (hc y hy hr).2.1) hz hx, ?_⟩
  rw [← add_eq_zero_iff_eq_neg]
  apply core_extend (f := fun y => twist dPos.n y + twist dNeg.n y) hd hz hx
    ((continuous_invariants (hap.smooth_middle hd hz)).2.add
      (continuous_invariants (han.smooth_middle hd hz)).2)
  intro y hy hr hy'
  rw [(classical_invariants (hap.smooth_middle hd hy) (hap.valid y hy')).2,
    (classical_invariants (han.smooth_middle hd hy) (han.valid y hy')).2,
    (hc y hy hr).2.2, neg_add_cancel]

/-- For the same profile, scales and exterior data the two circular fields
are distinct, have identical energies, and are splay-free in the core. -/
theorem recover_bloch (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hts : t ≤ s) :
    ∃ P : Profile, Ideal P s t k (min s t) (π / 2) ∧ Ideal P s t k (min s t) (-(π / 2)) ∧
      ∀ {L δ η : ℝ}, 0 < δ → δ < 1 → 2 * δ < L → 0 < η → η < 1/8 →
      ∀ q α b : ℝ, ∃ dPos dNeg : Director,
        AtScale P L δ η s t k q α b (π / 2) dPos ∧
        AtScale P L δ η s t k q α b (-(π / 2)) dNeg ∧
        dPos.n ≠ dNeg.n ∧
        dPos.elastic whole s t k q = dNeg.elastic whole s t k q ∧
        (∀ x, (dPos.jet x).energy s t k q = (dNeg.jet x).energy s t k q) ∧
        ∀ x, height x ∈ Icc δ (L - δ) → radius x ≤ δ^2 / 2 →
          (dPos.jet x).a + (dPos.jet x).d = 0 ∧ (dNeg.jet x).a + (dNeg.jet x).d = 0 ∧
          (dPos.jet x).c - (dPos.jet x).b = -((dNeg.jet x).c - (dNeg.jet x).b) ∧
          splay dPos.n x = 0 ∧ splay dNeg.n x = 0 ∧ twist dPos.n x = -twist dNeg.n x := by
  obtain ⟨P, hP, h⟩ := exists_profile hs ht hk true (min_eq_right hts).symm
  have hp := h (π / 2) (.inl rfl)
  have hn := h (-(π / 2)) (.inr rfl)
  exact ⟨P, hp, hn, fun {_ _ _} => recover_bloch_of_ideal hP hp hn⟩

end Recovery

end Nematic.IdealTube
