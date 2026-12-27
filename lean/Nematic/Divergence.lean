-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.ColloidCurrent
public import Nematic.Phi
public import Nematic.PhysicalScaleEnergy

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix InnerProductSpace Topology
namespace Nematic.Divergence

open Colloid

/-! Step 1.1 and the pointwise calibration. See `divergence_hV` for the invariant
identity, `divergence_hV_aligned` for the printed components and
`pointwise_calibration` for the inequality of the abstract. All differentiations
are in laboratory coordinates. The tangent frame is used only at the base point. -/

/-- In the tangent frame, applying the gradient to the saddle-splay vector
gives precisely the two transverse components of the current. -/
theorem gradient_saddle (d : Director) (x : Space) :
    d.G x *ᵥ saddle (d.n x) (d.G x) = (current d x).ofLp - (d.jet x).det • d.n x := by
  let f := d.frame x
  let j := d.jet x
  have hn : f.O *ᵥ axial 1 = f.axis := by
    funext i
    simp [Frame.axis, axial, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hj : j.matrix *ᵥ saddle (axial 1) j.matrix = minors j - j.det • axial 1 := by
    funext i
    fin_cases i <;> simp [saddle, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.trace, Jet.matrix, axial, minors, Jet.dx, Jet.dy] <;> ring
  have ht : (f.lab j).trace = j.matrix.trace := by
    rw [Frame.lab, Matrix.trace_mul_comm, ← Matrix.mul_assoc, f.ortho, one_mul]
  have hg (v : Coord) : f.lab j *ᵥ (f.O *ᵥ v) = f.O *ᵥ (j.matrix *ᵥ v) := by
    rw [Frame.lab, Matrix.mulVec_mulVec, Matrix.mul_assoc, f.ortho, mul_one,
      Matrix.mulVec_mulVec]
  change f.lab j *ᵥ saddle f.axis (f.lab j) = f.O *ᵥ minors j - j.det • f.axis
  rw [← hn, saddle, hg, ht, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, hg,
    show j.matrix *ᵥ (j.matrix *ᵥ axial 1 - j.matrix.trace • axial 1) = _ from hj,
    Matrix.mulVec_sub, Matrix.mulVec_smul]

/-- Equation (nonlin_div_id) without aligning the frame to the axis.
The contraction identity does not require a unit axis. -/
theorem contraction (d : Director) (e x : Space) :
    ((d.G x)ᵀ *ᵥ e.ofLp) ⬝ᵥ saddle (d.n x) (d.G x) =
      d.ax e x - d.u e x * (d.jet x).det := by
  rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec, gradient_saddle, dotProduct_comm,
    sub_dotProduct, smul_dotProduct, smul_eq_mul, Pullback.dot_ax, Pullback.dot_axis, mul_comm]

private theorem latitude_sq (d : Director) (e x : Space) (he : ‖e‖ = 1) :
    d.u e x ^ 2 ≤ 1 := by
  linarith only [(projection_parts d e x he).1, sq_nonneg ((d.frame x).proj e 0),
    sq_nonneg ((d.frame x).proj e 1)]

/-- The expanded calibration with the printed functions, including an arbitrary
original saddle-splay coefficient q. This is a first-order jet inequality. -/
theorem expanded_calibration (d : Director) (e x : Space) (he : ‖e‖ = 1)
    {s t k : ℝ} (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (q : ℝ) :
    let m := min s t
    let u := d.u e x
    let A := d.ax e x
    let D := (d.jet x).det
    PhiStar m k u * A + (PhiH m k u - q) * D -
      deriv (PhiH m k) u * (A - u * D) / 2 ≤ (d.jet x).energy s t k q := by
  have hm := lt_min hs ht
  have hu := latitude_sq d e x he
  have h := general_calibration d e x he s t k q 1 hs ht hk (.inl rfl)
  rw [one_mul, one_mul, Director.trans, ← axialCoeff, transverse_identity,
    axial_identity _ _ _ _ hm hk hu, Phi_pStar] at h
  dsimp only
  rw [eq_sub_of_add_eq (Phi_two_mul hm hk hu).symm]
  linarith only [h]

open Global (axisVector)

variable {n : Space → Coord} {x e : Space}

private theorem dcomponent (hn : ContDiffAt ℝ 2 n x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => n y i) x :=
  (contDiffAt_pi.mp hn i).differentiableAt (by norm_num)

private theorem dgradient (hn : ContDiffAt ℝ 2 n x) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => derivativeMatrix n y i j) x :=
  (((contDiffAt_pi.mp hn i).fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := axisVector j))).differentiableAt_one

private theorem mixed (hn : ContDiffAt ℝ 2 n x) (i j : Fin 3) :
    fderiv ℝ (fun y => derivativeMatrix n y i j) x (axisVector i) =
      fderiv ℝ (fun y => derivativeMatrix n y i i) x (axisVector j) := by
  have hi := contDiffAt_pi.mp hn i
  have hd := (hi.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  change fderiv ℝ (fun y => fderiv ℝ (fun z => n z i) y (axisVector j)) x _ =
    fderiv ℝ (fun y => fderiv ℝ (fun z => n z i) y (axisVector i)) x _
  rw [fderiv_clm_apply hd (differentiableAt_const (axisVector j)),
    fderiv_clm_apply hd (differentiableAt_const (axisVector i))]
  simpa using (hi.isSymmSndFDerivAt (by simp)).eq (axisVector i) (axisVector j)

private theorem V_component (n : Space → Coord) (y : Space) (i : Fin 3) :
    V n y i = ∑ j, (derivativeMatrix n y i j * n y j - derivativeMatrix n y j j * n y i) := by
  simp only [V, saddle, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.sum_sub_distrib]

private theorem dV (hn : ContDiffAt ℝ 2 n x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => V n y i) x := by
  simp_rw [V_component]
  exact DifferentiableAt.fun_sum fun j _ =>
    ((dgradient hn i j).mul (dcomponent hn j)).sub ((dgradient hn j j).mul (dcomponent hn i))

/-- The unweighted identity holds even before imposing the unit constraint.
The terms containing second derivatives cancel after exchanging i and j. -/
theorem divergence_V (hn : ContDiffAt ℝ 2 n x) :
    divergence (V n) x = nullTerm (derivativeMatrix n x) := by
  let G := derivativeMatrix n
  let F := fun i j : Fin 3 => n x i * fderiv ℝ (fun y => G y j j) x (axisVector i)
  calc
    divergence (V n) x = ∑ i, ∑ j,
        ((G x i j * G x j i - G x j j * G x i i) + (F j i - F i j)) := by
      rw [divergence, Matrix.trace]
      apply Finset.sum_congr rfl
      intro i _
      change fderiv ℝ (fun y => V n y i) x (axisVector i) = _
      simp_rw [V_component]
      rw [fderiv_fun_sum (A := fun j y => G y i j * n y j - G y j j * n y i)
        (fun j _ => ((dgradient hn i j).mul (dcomponent hn j)).sub
          ((dgradient hn j j).mul (dcomponent hn i))), _root_.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [fderiv_fun_sub ((dgradient hn i j).fun_mul (dcomponent hn j))
        ((dgradient hn j j).fun_mul (dcomponent hn i)),
        fderiv_fun_mul (dgradient hn i j) (dcomponent hn j),
        fderiv_fun_mul (dgradient hn j j) (dcomponent hn i)]
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, mixed hn i j]
      dsimp only [F, G, derivativeMatrix, Matrix.of_apply, Global.axisVector]
      ring
    _ = nullTerm (derivativeMatrix n x) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := F), sub_self, add_zero]
      simp only [nullTerm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq,
        Finset.sum_mul, Finset.mul_sum, G]

private theorem du (hn : ContDiffAt ℝ 2 n x) (e : Space) :
    DifferentiableAt ℝ (u n e) x ∧ ∀ i : Fin 3,
      fderiv ℝ (u n e) x (axisVector i) = ((derivativeMatrix n x)ᵀ *ᵥ e.ofLp) i := by
  have hd (j : Fin 3) := (dcomponent hn j).mul_const (e j)
  unfold u dotProduct
  refine ⟨DifferentiableAt.fun_sum (fun j _ => hd j), ?_⟩
  intro i
  rw [fderiv_fun_sum (A := fun j y => n y j * e j) (fun j _ => hd j), _root_.sum_apply,
    Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_mul_const (dcomponent hn j)]
  exact mul_comm _ _

/-- Product and chain rules in laboratory coordinates. Only the derivative
of h within the range of the latitude is needed, even at a pole. -/
theorem product_rule (hn : ContDiffAt ℝ 2 n x) {h : ℝ → ℝ} {h' : ℝ}
    (hu : ∀ᶠ y in 𝓝 x, u n e y ∈ Icc (-1 : ℝ) 1)
    (hh : HasDerivWithinAt h h' (Icc (-1 : ℝ) 1) (u n e x)) :
    divergence (fun y => h (u n e y) • V n y) x =
      h (u n e x) * nullTerm (derivativeMatrix n x) +
        h' * (((derivativeMatrix n x)ᵀ *ᵥ e.ofLp) ⬝ᵥ V n x) := by
  obtain ⟨hd, he⟩ := du hn e
  have hc := hh.comp_hasFDerivAt x hd.hasFDerivAt hu
  rw [← divergence_V hn]
  unfold divergence
  rw [Matrix.trace, Matrix.trace, dotProduct, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change fderiv ℝ (fun y => (h ∘ u n e) y * V n y i) x (axisVector i) =
    h (u n e x) * fderiv ℝ (fun y => V n y i) x (axisVector i) + _
  rw [fderiv_fun_mul hc.differentiableAt (dV hn i), hc.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, he]
  ring

private theorem frame_of_unit {v : Coord} (hv : v ⬝ᵥ v = 1) :
    ∃ f : Frame, f.axis = v := by
  have hv' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hv
  refine ⟨⟨Global.rotation v, Global.rotation_ortho v hv', Global.rotation_det v hv'⟩, ?_⟩
  funext i
  fin_cases i <;> rfl

private theorem latitude_mem (he : ‖e‖ = 1) (hn : n x ⬝ᵥ n x = 1) :
    u n e x ∈ Icc (-1 : ℝ) 1 := by
  have nn (v : Coord) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have lo := nn (n x + e.ofLp)
  have hi := nn (n x - e.ofLp)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    dotProduct_comm e.ofLp (n x), Pullback.axis_dot_self he, hn] at lo hi
  unfold u
  exact ⟨by linarith, by linarith⟩

private theorem tangent (hn : ContDiffAt ℝ 2 n x)
    (hunit : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1) (j : Fin 3) :
    ∑ i, n x i * derivativeMatrix n x i j = 0 := by
  have heq : (fun y => ∑ i, n y i * n y i) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hunit
  have hz : fderiv ℝ (fun y => ∑ i, n y i * n y i) x (axisVector j) = 0 := by
    rw [heq.fderiv_eq]
    simp
  rw [fderiv_fun_sum (A := fun i y => n y i * n y i)
    (fun i _ => (dcomponent hn i).mul (dcomponent hn i)), _root_.sum_apply] at hz
  simp only [fun i => fderiv_fun_mul (dcomponent hn i) (dcomponent hn i),
    add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib] at hz
  change ∑ i, n x i * fderiv ℝ (fun y => n y i) x (axisVector j) = 0
  linarith only [hz]

/-- Realize the value and derivative of a sphere-valued map by a tangent
jet at x. No regularity or compatibility away from x is needed of the frame. -/
theorem tangent_jet (hn : ContDiffAt ℝ 2 n x)
    (hunit : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1) :
    ∃ d : Director, d.n x = n x ∧ d.G x = derivativeMatrix n x := by
  obtain ⟨f, hf⟩ := frame_of_unit hunit.self_of_nhds
  let G := derivativeMatrix n x
  let B := f.Oᵀ * G * f.O
  have hz (i : Fin 3) : (f.Oᵀ * G) 2 i = 0 := by
    change ∑ l, f.axis l * G l i = 0
    rw [hf]
    exact tangent hn hunit i
  have hb (i : Fin 3) : B 2 i = 0 := by
    unfold B
    rw [Matrix.mul_apply]
    simp [hz]
  let j : Jet := ⟨B 0 0, B 0 1, B 1 0, B 1 1, -B 0 2, -B 1 2⟩
  have hj : j.matrix = B := by
    ext i l
    fin_cases i <;> fin_cases l <;> simp [j, Jet.matrix, hb]
  refine ⟨⟨fun _ => f, fun _ => j, fun _ => 0⟩, hf, ?_⟩
  change f.O * j.matrix * f.Oᵀ = G
  have ho := mul_eq_one_comm.mp f.ortho
  rw [hj]
  unfold B
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ho, one_mul, Matrix.mul_assoc, ho, mul_one]

private theorem bcl_eq {d : Director} (hv : d.n x = n x) (hG : d.G x = derivativeMatrix n x) :
    bcl n x = current d x := by
  rw [bcl, ← hv, ← hG, Director.n, Director.G, frame_current]
  rfl

/-- Step 1.1, in invariant form. D₃ is the component of the cyclic BCL
minors along n. The term in parentheses is −sin(θ) D₁ in the aligned
frame, and vanishes at both poles. -/
theorem divergence_hV (hn : ContDiffAt ℝ 2 n x)
    (hunit : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1) (he : ‖e‖ = 1)
    {h : ℝ → ℝ} {h' : ℝ} (hh : HasDerivWithinAt h h' (Icc (-1 : ℝ) 1) (u n e x)) :
    let D₃ := n x ⬝ᵥ (bcl n x).ofLp
    divergence (fun y => h (u n e y) • V n y) x =
      -2 * h (u n e x) * D₃ + h' * (⟪e, bcl n x⟫_ℝ - u n e x * D₃) := by
  obtain ⟨d, hv, hG⟩ := tangent_jet hn hunit
  dsimp only
  rw [product_rule hn (hunit.mono fun _ hy => latitude_mem he hy) hh, V,
    bcl_eq hv hG, ← hG, ← hv, Pullback.dot_det, contraction,
    show nullTerm (d.G x) = _ from (d.frame x).lab_null (d.jet x),
    show u n e x = d.u e x by rw [u, ← hv, Pullback.dot_axis]]
  unfold Director.ax
  ring

/-- Step 1.1 in the paper's frame, with e having components (−sin θ, 0, u).
Only the value of the stored gradient at x is used. The vector field
being differentiated is built from the classical derivatives of d.n. -/
theorem divergence_hV_aligned (d : Director) (hn : ContDiffAt ℝ 2 d.n x)
    (hG : d.G x = derivativeMatrix d.n x) (he : ‖e‖ = 1)
    (ha : (d.frame x).proj e 1 = 0) (hv : 0 ≤ d.v e x)
    {h : ℝ → ℝ} {h' : ℝ} (hh : HasDerivWithinAt h h' (Icc (-1 : ℝ) 1) (d.u e x)) :
    divergence (fun y => h (d.u e y) • V d.n y) x =
      -2 * h (d.u e x) * (d.jet x).det -
        Real.sqrt (1 - d.u e x ^ 2) * h' * (d.jet x).dx := by
  have hp : d.u e x ^ 2 + d.v e x ^ 2 = 1 := (d.frame x).proj_norm e he ha
  have hsin : Real.sqrt (1 - d.u e x ^ 2) = d.v e x := by
    rw [show 1 - d.u e x ^ 2 = d.v e x ^ 2 by linarith only [hp], Real.sqrt_sq hv]
  have hunit := Eventually.of_forall (f := 𝓝 x) (Pullback.unit_dot d)
  have hdiv := divergence_hV hn hunit he (h := h) (h' := h') hh
  dsimp only at hdiv
  rw [show u d.n e = d.u e from rfl, bcl_eq (d := d) rfl hG, Pullback.dot_det,
    ← axial_current d e x ha, Jet.axialFlux] at hdiv
  rw [hdiv, hsin]
  ring

/-- With the original Oseen–Frank density the divergence coefficient is
h★ − q. The saddle-splay constant q is unrestricted. -/
theorem pointwise_calibration_shifted (hn : ContDiffAt ℝ 2 n x)
    (hunit : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1) (he : ‖e‖ = 1)
    {s t k : ℝ} (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (q : ℝ) :
    let m := min s t
    PhiStar m k (u n e x) * ⟪e, bcl n x⟫_ℝ ≤
      bulk n s t k x + q / 2 * nullTerm (derivativeMatrix n x) +
        divergence (fun y => (PhiH m k (u n e y) - q) • V n y) x / 2 := by
  obtain ⟨d, hv, hG⟩ := tangent_jet hn hunit
  have hu : u n e x = d.u e x := by rw [u, ← hv, Pullback.dot_axis]
  have hsq : u n e x ^ 2 ≤ 1 := hu.symm ▸ latitude_sq d e x he
  have hh := (PhiH_hasDerivAt (lt_min hs ht) hk hsq).differentiableAt.hasDerivAt
  have hf : bulk n s t k x + q / 2 * nullTerm (derivativeMatrix n x) =
      (d.jet x).energy s t k q := by
    rw [bulk, ← hG, ← hv]
    change PhysicalScale.f₀ d s t k x + q / 2 * nullTerm (d.G x) = _
    rw [PhysicalScale.f₀_eq, Director.G, Frame.lab_null, Jet.energy, Jet.energy]
    ring
  dsimp only
  rw [divergence_hV hn hunit he (hh.sub_const q).hasDerivWithinAt, hf, bcl_eq hv hG, ← hv,
    Pullback.dot_det, hu]
  have h := expanded_calibration d e x he hs ht hk q
  dsimp only [Director.ax] at h
  linarith only [h]

/-- The pointwise calibration of the abstract. The map need only be C² at
x and sphere-valued near x. The axis is arbitrary, including at the poles.
The left side uses the cyclic BCL minors and the right side uses the
classical divergence of the nonlinear saddle-splay vector. -/
theorem pointwise_calibration (hn : ContDiffAt ℝ 2 n x)
    (hunit : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1) (he : ‖e‖ = 1)
    {s t k : ℝ} (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    let m := min s t
    PhiStar m k (u n e x) * ⟪e, bcl n x⟫_ℝ ≤
      bulk n s t k x + divergence (fun y => PhiH m k (u n e y) • V n y) x / 2 := by
  simpa only [zero_div, zero_mul, add_zero, sub_zero] using
    pointwise_calibration_shifted hn hunit he hs ht hk 0

end Nematic.Divergence
