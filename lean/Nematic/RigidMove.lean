-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Tubes

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff Matrix InnerProductSpace
namespace Nematic.RigidMove

open Tubes

/-- The polar frame gives a proper rotation even for either pole. -/
theorem exists_frame {w : Coord} (hw : UnitVec w) : ∃ Q : Frame, Q.axis = w := by
  obtain ⟨α,b,_,rfl⟩ := far_angles hw
  refine ⟨frame (Real.cos b) (Real.sin b) α (Real.cos_sq_add_sin_sq b), ?_⟩
  funext i
  fin_cases i <;> simp [frame, Frame.axis, frameMat, polar, mul_comm]

/-- The spatial linear isometry whose matrix is the given proper frame. -/
def rotation (Q : Frame) : Space ≃ₗᵢ[ℝ] Space where
  toLinearEquiv :=
    { Q.O.toEuclideanLin with
      invFun := Q.Oᵀ.toEuclideanLin
      left_inv := by
        intro x
        change WithLp.toLp 2 (Q.Oᵀ *ᵥ (Q.O *ᵥ x.ofLp)) = x
        rw [Matrix.mulVec_mulVec, Q.ortho, Matrix.one_mulVec, WithLp.toLp_ofLp]
      right_inv := by
        intro x
        change WithLp.toLp 2 (Q.O *ᵥ (Q.Oᵀ *ᵥ x.ofLp)) = x
        rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp Q.ortho, Matrix.one_mulVec,
          WithLp.toLp_ofLp] }
  norm_map' := by
    intro x
    change ‖(WithLp.toLp 2 (Q.O *ᵥ x.ofLp) : Space)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [← Matrix.dotProduct_transpose_mulVec Q.O, Matrix.mulVec_mulVec,
      Q.ortho, Matrix.one_mulVec]

theorem rotation_det (Q : Frame) : (rotation Q).toLinearEquiv.toLinearMap.det = 1 := by
  change (Q.O.toLpLin 2 2).det = 1
  rw [LinearMap.det_toLpLin, Q.orient]

theorem rotation_apply (Q : Frame) (x : Space) :
    (rotation Q x).ofLp = Q.O *ᵥ x.ofLp := rfl

theorem rotation_symm_apply (Q : Frame) (x : Space) :
    ((rotation Q).symm x).ofLp = Q.Oᵀ *ᵥ x.ofLp := rfl

lemma unit_iff (x : Space) : UnitVec x.ofLp ↔ ‖x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg x) zero_le_one, PiLp.norm_sq_eq_of_L2]
  simp [UnitVec, Fin.sum_univ_succ, add_assoc]

lemma unit_back (Q : Frame) {v : Coord} (hv : UnitVec v) : UnitVec (Q.Oᵀ *ᵥ v) := by
  let x : Space := WithLp.toLp 2 v
  change UnitVec ((rotation Q).symm x).ofLp
  rw [unit_iff, LinearIsometryEquiv.norm_map]
  exact (unit_iff x).mp hv

/-- Aligned coordinates to physical space. The origin is translated to n. -/
def place (Q : Frame) (n : Space) : Space ≃ᵃⁱ[ℝ] Space :=
  (rotation Q).toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ n)

theorem place_apply (Q : Frame) (n x : Space) :
    place Q n x = rotation Q x + n := rfl

theorem place_symm_apply (Q : Frame) (n x : Space) :
    (place Q n).symm x = (rotation Q).symm (x - n) := rfl

@[simp] theorem place_zero (Q : Frame) (n : Space) : place Q n 0 = n := by
  rw [place_apply, map_zero, zero_add]

theorem place_tip (Q : Frame) (n : Space) (L : ℝ) :
    place Q n (tip L) = L • (WithLp.toLp 2 Q.axis : Space) + n := by
  rw [place_apply]
  congr 1
  ext i
  change (Q.O *ᵥ (tip L).ofLp) i = L * Q.O i 2
  simp [tip, EuclideanSpace.single, Matrix.mulVec, dotProduct, PiLp.single_apply, mul_comm]

/-- Select a proper frame taking the positive axial tip to p. -/
theorem align (p n : Space) (hL : 0 < ‖p - n‖) :
    ∃ Q : Frame, place Q n (tip ‖p - n‖) = p := by
  let u : Space := ‖p - n‖⁻¹ • (p - n)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL,
      inv_mul_cancel₀ hL.ne']
  obtain ⟨Q,hQ⟩ := exists_frame ((unit_iff u).mpr hu)
  refine ⟨Q, ?_⟩
  rw [place_tip, hQ, WithLp.toLp_ofLp, show u = ‖p - n‖⁻¹ • (p - n) from rfl,
    smul_inv_smul₀ hL.ne', sub_add_cancel]

theorem volume_place (Q : Frame) (n : Space) :
    MeasurePreserving (place Q n) volume volume :=
  (measurePreserving_add_right volume n).comp (rotation Q).measurePreserving

theorem volume_back (Q : Frame) (n : Space) :
    MeasurePreserving (place Q n).symm volume volume :=
  (rotation Q).symm.measurePreserving.comp (measurePreserving_sub_right volume n)

theorem integral_back (Q : Frame) (n : Space) (f : Space → ℝ) :
    (∫ x, f ((place Q n).symm x)) = ∫ y, f y :=
  (volume_back Q n).integral_comp (place Q n).symm.toHomeomorph.measurableEmbedding f

theorem integral_place (Q : Frame) (n : Space) (f : Space → ℝ) :
    (∫ x, f (place Q n x)) = ∫ y, f y :=
  (volume_place Q n).integral_comp (place Q n).toHomeomorph.measurableEmbedding f

theorem distance_back (Q : Frame) {n p : Space} {L : ℝ}
    (hp : place Q n (tip L) = p) (x : Space) :
    Metric.infDist ((place Q n).symm x) (segment ℝ (0 : Space) (tip L)) =
      Metric.infDist x (segment ℝ n p) := by
  have hs : place Q n '' segment ℝ (0 : Space) (tip L) = segment ℝ n p := by
    have h : place Q n '' segment ℝ (0 : Space) (tip L) =
        segment ℝ (place Q n 0) (place Q n (tip L)) :=
      image_segment ℝ (place Q n).toAffineEquiv.toAffineMap 0 (tip L)
    rw [place_zero, hp] at h
    exact h
  rw [← Metric.infDist_image (place Q n).isometry, hs, AffineIsometryEquiv.apply_symm_apply]

/-- Rotate all three columns of the moving frame together. -/
def turn (Q E : Frame) : Frame where
  O := Q.O * E.O
  ortho := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q.Oᵀ, Q.ortho, one_mul,
      E.ortho]
  orient := by rw [Matrix.det_mul, Q.orient, E.orient, one_mul]

theorem turn_axis (Q E : Frame) : (turn Q E).axis = Q.O *ᵥ E.axis := by
  funext i
  exact Matrix.mul_apply

theorem turn_lab (Q E : Frame) (j : Jet) :
    (turn Q E).lab j = Q.O * E.lab j * Q.Oᵀ := by
  simp only [Frame.lab, turn, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Push forward the frame and trace, retaining the entries of the jet in
the moving frame. Both rotations use the same proper matrix. -/
def transport (Q : Frame) (n : Space) (d : Director) : Director where
  frame x := turn Q (d.frame ((place Q n).symm x))
  jet x := d.jet ((place Q n).symm x)
  tr x := Q.O *ᵥ d.tr ((place Q n).symm x)

theorem transport_n (Q : Frame) (n : Space) (d : Director) (x : Space) :
    (transport Q n d).n x = Q.O *ᵥ d.n ((place Q n).symm x) :=
  turn_axis Q _

theorem transport_G (Q : Frame) (n : Space) (d : Director) (x : Space) :
    (transport Q n d).G x = Q.O * d.G ((place Q n).symm x) * Q.Oᵀ :=
  turn_lab Q _ _

/-- Expression of a physical director field in aligned coordinates. -/
def aligned (Q : Frame) (n : Space) (d : Director) (y : Space) : Coord :=
  Q.Oᵀ *ᵥ d.n (place Q n y)

theorem aligned_transport (Q : Frame) (n : Space) (d : Director) :
    aligned Q n (transport Q n d) = d.n := by
  funext y
  rw [aligned, transport_n, AffineIsometryEquiv.symm_apply_apply,
    Matrix.mulVec_mulVec, Q.ortho, Matrix.one_mulVec]

theorem elastic_transport (Q : Frame) (n : Space) (d : Director) (s t k q : ℝ) :
    (transport Q n d).elastic whole s t k q = d.elastic whole s t k q := by
  rw [elastic_eq, elastic_eq]
  exact integral_back Q n (fun y => (d.jet y).energy s t k q)

theorem grad_transport (Q : Frame) (n : Space) (d : Director) :
    (transport Q n d).grad whole = d.grad whole := by
  simp only [Director.grad, Body.μ, whole, Measure.restrict_univ]
  exact integral_back Q n (fun y => (d.jet y).grad)

/-- Matrix action on the target in its product coordinates. -/
def act (A : Mat) : Coord →L[ℝ] Coord := A.mulVecLin.toContinuousLinearMap

theorem smooth_back (Q : Frame) (n : Space) : ContDiff ℝ ∞ (place Q n).symm :=
  (rotation Q).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)

theorem smooth_transport (Q : Frame) (n : Space) (d : Director) (x : Space)
    (h : ContDiffAt ℝ ∞ d.n ((place Q n).symm x)) :
    ContDiffAt ℝ ∞ (transport Q n d).n x := by
  have he : (transport Q n d).n = act Q.O ∘ d.n ∘ (place Q n).symm :=
    funext (transport_n Q n d)
  rw [he]
  exact (act Q.O).contDiff.contDiffAt.comp x (h.comp x (smooth_back Q n).contDiffAt)

theorem singular_transport (Q : Frame) (n : Space) (d : Director) (y : Space)
    (h : ¬ ContinuousAt d.n y) : ¬ ContinuousAt (transport Q n d).n (place Q n y) := by
  intro hc
  apply h
  rw [← aligned_transport Q n d]
  exact (act Q.Oᵀ).continuous.continuousAt.comp
    (hc.comp (place Q n).continuous.continuousAt)

theorem compact_transport (Q : Frame) (n : Space) (d : Director) (v : Coord)
    (h : HasCompactSupport (fun x => d.n x - Q.Oᵀ *ᵥ v)) :
    HasCompactSupport (fun x => (transport Q n d).n x - v) := by
  have h' := (h.comp_homeomorph (place Q n).symm.toHomeomorph).comp_left
    (g := fun w => Q.O *ᵥ w) (Matrix.mulVec_zero _)
  simpa only [Function.comp_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp Q.ortho, Matrix.one_mulVec, transport_n,
    AffineIsometryEquiv.coe_toHomeomorph] using h'

/-- Interpret the laboratory matrix as a Fréchet derivative from Euclidean
space to the three product coordinates of a director. -/
def differential (A : Mat) : Space →L[ℝ] Coord :=
  (A.mulVecLin.comp (WithLp.linearEquiv 2 ℝ Coord).toLinearMap).toContinuousLinearMap

theorem differential_apply (A : Mat) (h : Space) :
    differential A h = A *ᵥ h.ofLp := rfl

lemma differential_single (A : Mat) (l i : Fin 3) :
    differential A (EuclideanSpace.single l 1) i = A i l := by
  change (A *ᵥ Pi.single l 1) i = _
  rw [Matrix.mulVec_single_one]
  rfl

lemma component_derivative {f : Space → Coord} {x : Space} {D : Space →L[ℝ] Coord}
    (h : HasFDerivAt f D x) (i : Fin 3) (u : Space) :
    fderiv ℝ (fun y => f y i) x u = D u i := by
  let e : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he : fderiv ℝ (fun y => f y i) x = e.comp D :=
    (e.hasFDerivAt.comp x h).fderiv
  rw [he]
  rfl

/-- Identification from componentwise physical partial derivatives. -/
theorem hasFDerivAt_matrix {f : Space → Coord} {x : Space} {A : Mat}
    (hf : DifferentiableAt ℝ f x)
    (h : ∀ i l, A i l = fderiv ℝ (fun y => f y i) x (EuclideanSpace.single l 1)) :
    HasFDerivAt f (differential A) x := by
  have he : fderiv ℝ f x = differential A := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro l
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change fderiv ℝ f x (EuclideanSpace.single l 1) =
      differential A (EuclideanSpace.single l 1)
    funext i
    rw [differential_single, h, component_derivative hf.hasFDerivAt]
  rw [← he]
  exact hf.hasFDerivAt

/-- The derivative of the inverse coordinate change is the transpose
rotation, independent of the translation. -/
theorem hasFDerivAt_back (Q : Frame) (n x : Space) :
    HasFDerivAt (place Q n).symm
      (rotation Q).symm.toContinuousLinearEquiv.toContinuousLinearMap x := by
  let B := (rotation Q).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h : HasFDerivAt (fun z : Space => z - n) (ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).sub_const n
  exact B.hasFDerivAt.comp x h

/-- Chain rule under simultaneous rotation. In the lab the derivative
is conjugated, whereas the adapted jet itself is unchanged. -/
theorem hasFDerivAt_transport (Q : Frame) (n : Space) (d : Director) (x : Space)
    (h : HasFDerivAt d.n (differential (d.G ((place Q n).symm x))) ((place Q n).symm x)) :
    HasFDerivAt (transport Q n d).n (differential ((transport Q n d).G x)) x := by
  have hc := (act Q.O).hasFDerivAt.comp x (h.comp x (hasFDerivAt_back Q n x))
  rw [show (transport Q n d).n = act Q.O ∘ d.n ∘ (place Q n).symm from
    funext (transport_n Q n d), transport_G]
  convert hc using 1
  ext u i
  change ((Q.O * d.G ((place Q n).symm x) * Q.Oᵀ) *ᵥ u.ofLp) i =
    (Q.O *ᵥ (d.G ((place Q n).symm x) *ᵥ (Q.Oᵀ *ᵥ u.ofLp))) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The a.e. physical gradient identity passes to the moved director. -/
theorem gradient_transport (Q : Frame) (n : Space) {d : Director}
    (hs : ∀ᵐ y, DifferentiableAt ℝ d.n y)
    (hg : ∀ᵐ y, ∀ i l : Fin 3, d.G y i l =
      fderiv ℝ (fun z => d.n z i) y (EuclideanSpace.single l 1)) :
    ∀ᵐ x, ∀ i l : Fin 3, (transport Q n d).G x i l =
      fderiv ℝ (fun z => (transport Q n d).n z i) x (EuclideanSpace.single l 1) := by
  filter_upwards [(volume_back Q n).quasiMeasurePreserving.ae (hs.and hg)] with x h
  have hd := hasFDerivAt_transport Q n d x (hasFDerivAt_matrix h.1 h.2)
  intro i l
  rw [component_derivative hd, differential_single]

/-- The source field and its two nonconstant faces are exhibited in a
proper coordinate system based at n. In particular the two fluxes have
their original signs. -/
def ChargeCertificate (p n : Space) (d : Director) : Prop :=
  ∃ (Q : Frame) (a : Director),
    place Q n (tip ‖p - n‖) = p ∧
    d = transport Q n a ∧ aligned Q n d = a.n ∧
    Nematic.Tubes.Charges ‖p - n‖ a.n ∧
    (∀ᶠ r : ℝ in 𝓝[>] 0, faceFlux a.n r r = -1 ∧
      -faceFlux a.n (‖p - n‖ - r) r = 1)

/-- Read the charges directly on the physical field in the new coordinates. -/
theorem ChargeCertificate.in_coordinates {p n : Space} {d : Director}
    (hc : ChargeCertificate p n d) :
    ∃ Q : Frame, (rotation Q).toLinearEquiv.toLinearMap.det = 1 ∧
      place Q n 0 = n ∧ place Q n (tip ‖p - n‖) = p ∧
      Nematic.Tubes.Charges ‖p - n‖ (aligned Q n d) ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0, faceFlux (aligned Q n d) r r = -1 ∧
        -faceFlux (aligned Q n d) (‖p - n‖ - r) r = 1) := by
  obtain ⟨Q,a,hp,_,ha,hc',hf⟩ := hc
  refine ⟨Q, rotation_det Q, place_zero Q n, hp, ?_⟩
  rw [ha]
  exact ⟨hc',hf⟩

/-- Theorem 1(b), recovery for arbitrary ordered endpoints. The far field v
is prescribed in physical coordinates, so we solve the axial problem
with its inverse rotation. The positive charge is at p and the negative
charge at n. -/
theorem recovery_full (p n : Space) (hL : 0 < ‖p - n‖)
    {P : Profile} {s t k q₀ β : ℝ} (I : Ideal P s t k q₀ β)
    {v : Coord} (hv : UnitVec v) (q : ℝ) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ∃ d : Director,
      (∀ x, x ≠ n → x ≠ p → ContDiffAt ℝ ∞ d.n x) ∧
      (¬ ContinuousAt d.n n ∧ ¬ ContinuousAt d.n p) ∧
      (∀ x, R ≤ Metric.infDist x (segment ℝ n p) → d.n x = v) ∧
      HasCompactSupport (fun x => d.n x - v) ∧
      ChargeCertificate p n d ∧
      (∀ᵐ x, ∀ i l : Fin 3, d.G x i l =
        fderiv ℝ (fun y => d.n y i) x (EuclideanSpace.single l 1)) ∧
      Integrable (fun x => (d.jet x).grad) ∧
      Integrable (fun x => (d.jet x).energy s t k q) ∧
      |d.elastic whole s t k q - 4*π*keff (min s t) k*‖p - n‖| < ε := by
  obtain ⟨Q,hp⟩ := align p n hL
  obtain ⟨a,hs,⟨hn,hplus⟩,hout,hc,hcharges,hflux,hG,hgrad,henergy,he'⟩ :=
    Tubes.recovery_full hL I (unit_back Q hv) q hR he
  refine ⟨transport Q n a, ?_, ⟨?_,?_⟩, ?_, compact_transport Q n a v hc,
    ⟨Q,a,hp,rfl,aligned_transport Q n a,hcharges,hflux⟩, gradient_transport Q n ?_ hG,
    (volume_back Q n).integrable_comp_of_integrable hgrad,
    (volume_back Q n).integrable_comp_of_integrable henergy, ?_⟩
  · intro x hx hy
    apply smooth_transport
    apply hs
    · intro h
      apply hx
      rw [← (place Q n).apply_symm_apply x, h, place_zero]
    · intro h
      apply hy
      rw [← (place Q n).apply_symm_apply x, h, hp]
  · simpa only [place_zero] using singular_transport Q n a 0 hn
  · simpa only [hp] using singular_transport Q n a (tip ‖p - n‖) hplus
  · intro x hx
    rw [transport_n, hout _ (by rwa [distance_back Q hp]), Matrix.mulVec_mulVec,
      mul_eq_one_comm.mp Q.ortho, Matrix.one_mulVec]
  · filter_upwards [volume.ae_ne (0 : Space), volume.ae_ne (tip ‖p - n‖)] with y hy hz
    exact (hs y hy hz).differentiableAt (by simp)
  · rw [elastic_transport]
    exact he'

end Nematic.RigidMove
