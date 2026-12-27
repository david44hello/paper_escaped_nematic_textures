-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesFrames

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

variable {L δ η : ℝ} (S : Taper L δ) (M : Distance L δ)
    (P : Profile) (C : Cutoff) (U : Switch)

/-- In the open overlap both gradients vanish, so the branch point may be
chosen anywhere between the two active regions. -/
def active (L δ : ℝ) (x : Space) := height x ∈ Ioo 0 L ∧ distSeg L x ≤ 5/8*δ^2
open Classical in
def jet (β η α b : ℝ) (x : Space) :=
  if active L δ x then innerJet β (scale S η) (cut P C η) (height x) (radius x)
  else layerJet M U α b x

lemma inactive_axis (hd : 0 < δ) {x : Space} (hr : 0 < radius x) (h : ¬active L δ x) :
    δ^2*S.s (height x)/2 < radius x := by
  by_cases hz : height x ∈ Ioo 0 L
  · have hh := lt_of_not_ge fun ha => h ⟨hz,ha⟩
    rw [dist_eq (Ioo_subset_Icc_self hz)] at hh
    nlinarith [mul_le_mul_of_nonneg_left (S.range _ hz).2 (sq_nonneg δ)]
  have hn : S.s (height x) ≤ 0 := by
    by_cases ha : height x ≤ 0
    · rw [S.left _ (by linarith)]
      exact div_nonpos_of_nonpos_of_nonneg ha hd.le
    · have hb : L ≤ height x := le_of_not_gt fun hh => hz ⟨lt_of_not_ge ha,hh⟩
      rw [S.right _ (by linarith)]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn) (by norm_num)) hr

theorem jet_valid (β α b : ℝ) (hd : 0 < δ) (hu : δ < 1) (he : 0 < η)
    (x : Space) (hr : 0 < radius x) :
    Valid (texture S M P C U β η α b) (jet S M P C U β η α b x) x := by
  unfold jet
  split
  next h =>
    refine (scaled_valid β ((scale_smooth S η).differentiable (by simp))
      ((cut_smooth P C η).differentiable (by simp)) hr (scale_pos S hd he h.1)).congr ?_
    have hh : distSeg L x < 7/8*δ^2 := by nlinarith [h.2]
    filter_upwards [height_cont.continuousAt.eventually (isOpen_Ioo.mem_nhds h.1),
      (dist_cont L).continuousAt.eventually (gt_mem_nhds hh)] with y hz hy
    rw [texture, outer_off M U α b hd hu hy.le, add_sub_cancel_right, innerMap, ite_eq_left (show height y ∈ Ioo 0 L from hz)]
    rfl
  next h =>
    apply (outer_valid M U α b hd x).congr
    filter_upwards [inside_eventually S P C β hd he (inactive_axis S hd hr h)] with y hy
    rw [texture, hy, add_comm, add_sub_cancel_right]

lemma split_energy (s t k q β α b : ℝ) (hd : 0 < δ) (hu : δ < 1) (he : 0 < η) (x : Space) :
    (jet S M P C U β η α b x).energy s t k q =
      slab 0 L (innerEnergy s t k q β (scale S η) (cut P C η)) x +
      layerEnergy M U s t k q α b x := by
  unfold jet slab
  split
  next h =>
    have hm : M.d x ≤ δ^2 := by linarith [h.2, (abs_le.mp (M.approx x)).2, sq_nonneg δ]
    have hz : layerEnergy M U s t k q α b x = 0 := by
      simp [layerEnergy, layerJet, angle_off U hd hu α (M.pos x) (.inl hm),
        meridian, Jet.energy, Jet.det]
    rw [ite_eq_left h.1, hz, add_zero]
    rfl
  next h =>
    split
    next hz =>
      have hh := lt_of_not_ge fun ha => h ⟨hz,ha⟩
      rw [dist_eq (Ioo_subset_Icc_self hz)] at hh
      have hr : 0 < radius x := by nlinarith
      have hi := inactive_axis S hd hr h
      have hc : 1/2 < η*(radius x/scale S η (height x)) := by
        rw [← mul_div_assoc, lt_div_iff₀ (scale_pos S hd he hz), scale]
        nlinarith [mul_lt_mul_of_pos_left hi he]
      simp [innerEnergy, innerJet, axialSlope, cut_large P C hc.le, cut_outside P C hc,
        cylJet, Jet.energy, Jet.det, layerEnergy]
    rw [zero_add]; rfl

lemma off_axis_ae : ∀ᵐ x : Space, 0 < radius x := by
  let K := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap
  have hn : K ≠ ⊤ := by
    intro h
    have hh : (EuclideanSpace.single (0:Fin 3) (1:ℝ)) ∈ K := by rw [h]; trivial
    change (EuclideanSpace.single (0:Fin 3) (1:ℝ)) 0 = 0 at hh
    simp [EuclideanSpace.single] at hh
  apply ae_iff.mpr
  apply measure_mono_null _ (Measure.addHaar_submodule volume K hn)
  intro x hx
  change x 0 = 0
  by_contra h
  exact hx (Real.sqrt_pos.mpr (by positivity))

/-- An actual director with its laboratory gradient. The set ρ=0 is null. -/
theorem realize {n : Space → Coord} {j : Space → Jet}
    (hn : ∀ x, UnitVec (n x)) (hs : ∀ x, regular L x → ContDiffAt ℝ ∞ n x)
    (hj : ∀ x, 0 < radius x → Valid n (j x) x) :
    ∃ d : Director, d.n = n ∧ d.jet = j ∧
      ∀ᵐ x, ∀ i l : Fin 3, d.G x i l =
        fderiv ℝ (fun y => d.n y i) x (EuclideanSpace.single l 1) := by
  have hE (x : Space) : ∃ E : Frame, E.axis = n x ∧ (0 < radius x →
      ∀ l i, HasDerivAt (fun t => n (line x l t) i) (E.lab (j x) i l) 0) := by
    by_cases h : 0 < radius x
    · obtain ⟨E,ha,hb⟩ := hj x h
      exact ⟨E,ha,fun _ => hb⟩
    obtain ⟨α,b,_,hh⟩ := far_angles (hn x)
    refine ⟨frame (Real.cos b) (Real.sin b) α (Real.cos_sq_add_sin_sq b),?_,
      fun h' => (h h').elim⟩
    rw [← hh]
    funext i
    fin_cases i <;> simp [frame, Frame.axis, frameMat, polar, mul_comm]
  choose E hE using hE
  let d : Director := ⟨E,j,n⟩
  have he : d.n = n := funext fun x => (hE x).1
  refine ⟨d,he,rfl,?_⟩
  rw [he]
  filter_upwards [off_axis_ae] with x hr
  intro i l
  have hc : DifferentiableAt ℝ (fun y => n y i) (line x l 0) := by
    rw [line_zero]
    exact (contDiffAt_pi.mp (hs x (.inl hr.ne')) i).differentiableAt (by simp)
  have hh := hc.hasFDerivAt.comp_hasDerivAt 0 (line_deriv x l)
  rw [line_zero] at hh
  exact ((hE x).2 hr l i).unique hh

/-- Whole-space volume, with no wall. -/
def whole : Body := ⟨univ,0,fun _ => axial 0⟩

lemma elastic_eq (d : Director) (s t k q : ℝ) :
    d.elastic whole s t k q = ∫ x, (d.jet x).energy s t k q := by
  simp [Director.elastic, Body.μ, whole]

/-- Finite-Dirichlet-energy director smooth off the two endpoints.
The degree certificate uses the actual map on shrinking enclosing surfaces. -/
def Admissible (L : ℝ) (v : Coord) (R : ℝ) (d : Director) : Prop :=
  (∀ x, regular L x → ContDiffAt ℝ ∞ d.n x) ∧
  (∀ᵐ x, ∀ i l : Fin 3, d.G x i l =
    fderiv ℝ (fun y => d.n y i) x (EuclideanSpace.single l 1)) ∧
  Integrable (fun x => (d.jet x).grad) ∧ Charges L d.n ∧
  ∀ x, R ≤ distSeg L x → d.n x = v

end Nematic.Tubes
