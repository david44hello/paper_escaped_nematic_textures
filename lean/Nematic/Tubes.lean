-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesDistance
public import Nematic.TubesNull
public import Nematic.TubesSteiner
public import Nematic.TubesFlux

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

/-!
Theorem 1(b), Step 1.5, in the simultaneous oriented coordinates of the paper
(a₋ = 0 and a₊ = L e₃). No restriction on the far field in those coordinates.

* The cylindrical change of variables and segment coarea formulas are
  proved in TubesCoarea and TubesSteiner from Mathlib's radial integration,
  translation invariance and Fubini.
* Profile records smoothness, the initial value, a finite radial Dirichlet
  integral and decay. Ideal adds axis regularity and the exact planar integral.
  The profile equation enters separately in ProfileRecovery. The identities
  neel_density and bloch_density describe the integrands for q₀ = min s t.
* All smoothing choices are constructed. The regularized distance uses a
  smooth ramp in the axial coordinate instead of convolution. The cap degrees
  use small enclosing cylinders. The diagonal η = δ is justified quantitatively.
-/

variable {L s t k q₀ β : ℝ} {P : Profile} {v : Coord}

/-- Shrinking tubes with convergence of the actual physical elastic energy. -/
theorem recovery_sequence (hL : 0 < L)
    (I : Ideal P s t k q₀ β) (hv : UnitVec v) (q : ℝ) :
    Sequence L s t k q v :=
  sequence_of_smoothing P standardCut standardSwitch polar_formula (steiner_formula hL)
    (fun _ hd hl => ⟨standardTaper hd hl⟩)
    (fun _ hd => ⟨standardDistance hL hd⟩) hL s t k q β (I.change_null q) v hv

/-- For every prescribed tube radius and tolerance, there is an actual
director inside that radius with the stated defects and energy. -/
theorem recovery (hL : 0 < L)
    (I : Ideal P s t k q₀ β) (hv : UnitVec v) (q : ℝ) {R ε : ℝ}
    (hR : 0 < R) (he : 0 < ε) :
    ∃ d : Director, Admissible L v R d ∧
      Integrable (fun x => (d.jet x).energy s t k q) ∧
      |d.elastic whole s t k q - 4*π*keff (min s t) k*L| < ε := by
  obtain ⟨_,⟨d,ha,hi,rfl⟩,hh⟩ := (recovery_sequence hL I hv q).approx hR he
  exact ⟨d,ha,hi,hh⟩

lemma norm_bound (hL : 0 < L) (x : Space) : ‖x‖ ≤ L + distSeg L x := by
  rcases le_total (height x) 0 with h|h
  · rw [dist_left hL h]
    linarith
  rcases le_total L (height x) with h'|h'
  · have htip : ‖tip L‖ = L := by
      simp [tip,EuclideanSpace.single, abs_of_pos hL]
    rw [dist_right hL h', add_comm]
    simpa [htip] using norm_add_le (x - tip L) (tip L)
  rw [dist_eq (show height x ∈ Icc 0 L from ⟨h,h'⟩)]
  have hn := radius_nn x
  have he : ‖x‖^2 = radius x ^ 2 + height x ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), radius, Real.sq_sqrt (by positivity)]
    simp [height,Fin.sum_univ_succ,add_assoc]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith)

theorem Admissible.compact {d : Director} {R : ℝ} (hd : Admissible L v R d) (hL : 0 < L) :
    HasCompactSupport (fun x => d.n x - v) := by
  apply (isCompact_closedBall (0 : Space) (L+R)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hh : distSeg L x < R := lt_of_not_ge fun h =>
    hx (sub_eq_zero.mpr (hd.2.2.2.2 x h))
  linarith [norm_bound hL x]

lemma segment_image (hL : 0 < L) : segment ℝ (0:Space) (tip L) = tip '' Icc 0 L := by
  have hs (t : ℝ) : t • tip L = tip (t*L) := by
    ext i
    fin_cases i <;> simp [tip,EuclideanSpace.single]
  rw [segment_eq_image ℝ]
  ext y
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a*L, ⟨mul_nonneg ha.1 hL.le, mul_le_of_le_one_left hL.le ha.2⟩, by
      simp [hs]⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z/L, ⟨div_nonneg hz.1 hL.le, (div_le_one hL).mpr hz.2⟩, by
      simp [hs, div_mul_cancel₀ _ hL.ne']⟩

lemma dist_tip (x : Space) (z : ℝ) :
    dist x (tip z) = Real.sqrt (radius x^2+(height x-z)^2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, radius, Real.sq_sqrt (by positivity)]
  simp [height, Fin.sum_univ_succ, add_assoc, tip, EuclideanSpace.single, PiLp.single_apply]

/-- The radius used by the recovery and coarea arguments is the actual
Euclidean distance from the line segment. -/
theorem distance_segment (hL : 0 < L) (x : Space) :
    distSeg L x = Metric.infDist x (segment ℝ (0:Space) (tip L)) := by
  rw [segment_image hL]
  have hn : (tip '' Icc 0 L).Nonempty := ⟨_,0,⟨le_rfl,hL.le⟩,rfl⟩
  apply le_antisymm
  · apply (Metric.le_infDist hn).mpr
    rintro _ ⟨z,hz,rfl⟩
    rw [dist_tip, distSeg]
    apply Real.sqrt_le_sqrt
    apply add_le_add le_rfl
    rw [sq_le_sq, abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (max_le (by linarith [hz.1,neg_le_abs (height x-z)])
      (by linarith [hz.2,le_abs_self (height x-z)]))
  let z := max 0 (min L (height x))
  have hz : z ∈ Icc 0 L := ⟨le_max_left .., max_le hL.le (min_le_left ..)⟩
  apply (Metric.infDist_le_dist_of_mem (x := x) (mem_image_of_mem tip hz)).trans
  rw [dist_tip, distSeg]
  apply le_of_eq
  rcases le_total (height x) 0 with h|h
  · rw [show z = 0 by unfold z; rw [min_eq_right (by linarith),max_eq_left h],
      max_eq_left (show height x-L ≤ -height x by linarith), max_eq_right (by linarith),
      neg_sq,sub_zero]
  rcases le_total (height x) L with h'|h'
  · rw [show z = height x by unfold z; rw [min_eq_right h', max_eq_right h], sub_self,
      max_eq_left (max_le (neg_nonpos.mpr h) (sub_nonpos.mpr h'))]
  · rw [show z = L by unfold z; rw [min_eq_left h', max_eq_right hL.le],
      max_eq_right (show -height x ≤ height x-L by linarith), max_eq_right (sub_nonneg.mpr h')]
lemma south_on_axis {a : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hh : faceDegree f a = -1) : Real.cos (f 0) = -1 := by
  have hd : ∀ r : ℝ, HasDerivAt (fun x => -2*π*Real.cos (f x))
      (2*π*Real.sin (f r)*deriv f r) r := by
    intro r
    convert ((hf.differentiable (by simp) r).hasDerivAt.cos.const_mul (-2*π)) using 1
    ring
  have hc : Continuous (fun r => 2*π*Real.sin (f r)*deriv f r) :=
    (continuous_const.mul (Real.continuous_sin.comp hf.continuous)).mul
      (hf.continuous_deriv (by simp))
  rw [faceDegree, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _), div_eq_iff (by positivity)] at hh
  have h : Real.cos (f 0) = Real.cos (f a) - 2 := by
    apply mul_left_cancel₀ Real.pi_pos.ne'
    linarith
  linarith [Real.neg_one_le_cos (f 0), Real.cos_le_one (f a)]

lemma tip_coords (a : ℝ) : radius (tip a) = 0 ∧ height (tip a) = a := by
  simp [radius, height, tip, EuclideanSpace.single]

lemma tip_continuous : Continuous tip := by
  have he : tip = fun a : ℝ => a • tip 1 := by
    funext a
    ext i
    fin_cases i <;> simp [tip,EuclideanSpace.single]
  rw [he]
  fun_prop

lemma end_jump {n : Space → Coord} {z : ℝ} {u w : ℝ → ℝ}
    (hu : Tendsto u (𝓝[>] 0) (𝓝 z)) (hw : Tendsto w (𝓝[>] 0) (𝓝 z))
    (hj : ∀ᶠ a in 𝓝[>] (0:ℝ), n (tip (u a)) 2 = -1 ∧ n (tip (w a)) 2 = 1) :
    ¬ ContinuousAt n (tip z) := by
  intro hn
  have hc : ContinuousAt (fun y => n y 2) (tip z) := (continuousAt_pi.mp hn) 2
  have ht : Tendsto (fun a => n (tip (u a)) 2) (𝓝[>] 0) (𝓝 (n (tip z) 2)) :=
    hc.tendsto.comp (tip_continuous.continuousAt.tendsto.comp hu)
  have ht' : Tendsto (fun a => n (tip (w a)) 2) (𝓝[>] 0) (𝓝 (n (tip z) 2)) :=
    hc.tendsto.comp (tip_continuous.continuousAt.tendsto.comp hw)
  have h1 : (-1:ℝ) = n (tip z) 2 :=
    tendsto_nhds_unique tendsto_const_nhds (ht.congr' (hj.mono fun _ h => h.1))
  have h2 : (1:ℝ) = n (tip z) 2 :=
    tendsto_nhds_unique tendsto_const_nhds (ht'.congr' (hj.mono fun _ h => h.2))
  linarith

theorem Charges.singular {n : Space → Coord} (hc : Charges L n) :
    ¬ ContinuousAt n 0 ∧ ¬ ContinuousAt n (tip L) := by
  have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : ∀ᶠ a : ℝ in 𝓝[>] 0,
      (n (tip a) 2 = -1 ∧ n (tip (-a)) 2 = 1) ∧
      (n (tip (L-a)) 2 = -1 ∧ n (tip (L+a)) 2 = 1) := by
    filter_upwards [hc,self_mem_nhdsWithin] with a h ha
    obtain ⟨f,g,β,hf,hg,h1,h2,hx⟩ := h
    have h0 (z : ℝ) := hx (tip z) (by rw [(tip_coords z).1]; exact le_of_lt ha)
    have h3 := south_on_axis hf h1
    have h4 := south_on_axis hg (by linarith : faceDegree g a = -1)
    rw [(h0 a).1 (tip_coords _).2, (h0 (L-a)).2.1 (tip_coords _).2,
      (h0 (-a)).2.2.1 (.inl (tip_coords _).2), (h0 (L+a)).2.2.1 (.inr (tip_coords _).2)]
    simp [disk,axial,(tip_coords _).1,h3,h4]
  constructor
  · have hz : tip 0 = 0 := by simp [tip, EuclideanSpace.single]
    rw [← hz]
    exact end_jump ht (by simpa using ht.neg : Tendsto (fun a => -a) (𝓝[>] (0:ℝ)) (𝓝 0))
      (hh.mono fun _ h => h.1)
  · exact end_jump (u := fun a => L-a) (w := fun a => L+a)
      (by simpa using ht.const_sub L) (by simpa using ht.const_add L)
      (hh.mono fun _ h => h.2)

lemma off_endpoints {x : Space} (hx : x ≠ 0) (hy : x ≠ tip L) : regular L x := by
  by_cases h : radius x = 0
  · have he : x 0^2 + x 1^2 = 0 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ x 0^2+x 1^2)]
      exact (congrArg (fun a : ℝ => a^2) h).trans (by norm_num)
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    right
    constructor
    · intro hz
      apply hx
      change x 2 = 0 at hz
      ext i
      fin_cases i <;> simp [h0,h1,hz]
    · intro hz
      apply hy
      change x 2 = L at hz
      ext i
      fin_cases i <;> simp [tip, EuclideanSpace.single,h0,h1,hz]
  exact .inl h

/-- Recovery with geometry and charges exposed, without the intermediate
Admissible or Sequence predicates. The two fluxes are on the nonconstant
faces, the other faces being constant as certified by Charges. -/
theorem recovery_full (hL : 0 < L) (I : Ideal P s t k q₀ β) (hv : UnitVec v)
    (q : ℝ) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ∃ d : Director,
      (∀ x, x ≠ 0 → x ≠ tip L → ContDiffAt ℝ ∞ d.n x) ∧
      (¬ ContinuousAt d.n 0 ∧ ¬ ContinuousAt d.n (tip L)) ∧
      (∀ x, R ≤ Metric.infDist x (segment ℝ (0:Space) (tip L)) → d.n x = v) ∧
      HasCompactSupport (fun x => d.n x - v) ∧
      Charges L d.n ∧
      (∀ᶠ a : ℝ in 𝓝[>] 0, faceFlux d.n a a = -1 ∧ -faceFlux d.n (L-a) a = 1) ∧
      (∀ᵐ x, ∀ i l : Fin 3, d.G x i l =
        fderiv ℝ (fun y => d.n y i) x (EuclideanSpace.single l 1)) ∧
      Integrable (fun x => (d.jet x).grad) ∧
      Integrable (fun x => (d.jet x).energy s t k q) ∧
      |d.elastic whole s t k q - 4*π*keff (min s t) k*L| < ε := by
  obtain ⟨d,ha,hi,hh⟩ := recovery hL I hv q hR he
  have hc := ha.2.2.2.1
  refine ⟨d, fun x hx hy => ha.1 x (off_endpoints hx hy), hc.singular, ?_,
    ha.compact hL, hc, hc.face_flux, ha.2.1, ha.2.2.1, hi, hh⟩
  intro x h
  rw [← distance_segment hL] at h
  exact ha.2.2.2.2 x h

/-- The identity in the core, where neither end taper nor matching layer
changes the cylindrical jet. -/
lemma core_jet {δ : ℝ} (S : Taper L δ) (M : Distance L δ) (C : Cutoff) (U : Switch)
    (η α b : ℝ) (hd : 0 < δ) (x : Space) (hz : height x ∈ Icc δ (L-δ))
    (hx : radius x ≤ δ^2/2) :
    let w := η*δ^2
    let r := radius x/w
    let f := cut P C η
    jet S M P C U β η α b x = cylJet β (f r) (deriv f r/w)
      ((Real.sin (f r)/r)/w) 0 := by
  have h : height x ∈ Ioo 0 L := ⟨hd.trans_le hz.1, by linarith [hz.2]⟩
  have ha : active L δ x := ⟨h,by rw [dist_eq (Ioo_subset_Icc_self h)]; nlinarith⟩
  dsimp only
  rw [jet, ite_eq_left ha, innerJet, axialSlope, scale_deriv, (S.middle _ hz).2]
  simp [scale,(S.middle _ hz).1]

lemma neel_twist (θ u w : ℝ) :
    (cylJet 0 θ u w 0).c - (cylJet 0 θ u w 0).b = 0 := by simp [cylJet]

lemma bloch_splay (θ u w : ℝ) (hb : Real.cos β = 0) :
    (cylJet β θ u w 0).a + (cylJet β θ u w 0).d = 0 := by simp [cylJet,hb]

end Nematic.Tubes
