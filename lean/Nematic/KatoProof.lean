-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SpectralKato

@[expose] public section

noncomputable section
open Filter Set
open scoped Real Topology ContDiff
namespace Nematic.Spectral

/-! ## The leading spectral projector in dimension three

The implicit function theorem gives a normalized analytic eigenpair
near each diagonal base point. Positivity of the shifted quadratic
form on the orthogonal complement identifies this eigenline with the
Rayleigh maximizers. Thus one choice of maximizer for the symmetric
part of each input gives the same projector as every local branch.
We take the open domain to be the locus of analyticity of this map. -/

namespace KatoProof

private def axis : Coord := fun a => if a = 0 then 1 else 0

private def diag (d : Coord) := entries (Matrix.diagonal d)

private def equation (p : Entries × Coord × ℝ) : Coord × ℝ :=
  (fun i => (∑ j, p.1 i j * p.2.1 j) - p.2.2 * p.2.1 i,
   (∑ j, p.2.1 j * p.2.1 j) - 1)

private def origin (d : Coord) : Entries × Coord × ℝ := (diag d, axis, d 0)

private theorem equation_zero (d : Coord) : equation (origin d) = 0 := by
  ext i
  · by_cases hi : i = 0 <;>
      simp [origin, equation, diag, entries, Matrix.diagonal_apply, axis, hi]
  · simp [origin, equation, axis]

private theorem equation_smooth (d : Coord) :
    ContDiffAt ℝ ω equation (origin d) := by
  unfold equation
  fun_prop

/-- Differentiate only in the last two slots, in the direction (w, s). -/
private theorem partial_apply (d w : Coord) (s : ℝ) :
    (fderiv ℝ equation (origin d) ∘L ContinuousLinearMap.inr ℝ Entries (Coord × ℝ)) (w, s) =
      (fun i => d i * w i - (s * axis i + d 0 * w i), w 0 + w 0) := by
  let v : ℝ → Coord := fun t => axis + t • w
  let r : ℝ → ℝ := fun t => d 0 + t * s
  have hv : HasDerivAt v w 0 := by
    simpa [v] using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add axis)
  have hr : HasDerivAt r s 0 := by
    simpa [r] using (((hasDerivAt_id' (0 : ℝ)).mul_const s).const_add (d 0))
  have hp := (hasDerivAt_const (0 : ℝ) (diag d)).prodMk (hv.prodMk hr)
  have he := ((equation_smooth d).differentiableAt (by simp)).hasFDerivAt
  have h := he.comp_hasDerivAt_of_eq 0 hp (by simp [origin, v, r])
  apply h.unique
  apply HasDerivAt.prodMk
  · apply hasDerivAt_pi.mpr
    intro i
    have hv' := hasDerivAt_pi.mp hv i
    simpa [equation, diag, entries, Matrix.diagonal_apply, v, r] using
      (hv'.const_mul (d i)).fun_sub (hr.fun_mul hv')
  · have hv' := hasDerivAt_pi.mp hv
    simpa [equation, v, axis, Finset.sum_add_distrib] using
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hv' i).mul (hv' i)).sub_const 1

/-- The normalization fixes the axial component, and the remaining
components use only the gaps from the leading eigenvalue. -/
private theorem invertible (d : Coord) (hlt : ∀ i, i ≠ 0 → d i < d 0) :
    (fderiv ℝ equation (origin d) ∘L
      ContinuousLinearMap.inr ℝ Entries (Coord × ℝ)).IsInvertible := by
  let L := (fderiv ℝ equation (origin d) ∘L
    ContinuousLinearMap.inr ℝ Entries (Coord × ℝ)).toLinearMap
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, s⟩ h
    change (fderiv ℝ equation (origin d) ∘L _) (w, s) = 0 at h
    rw [partial_apply, Prod.mk_eq_zero] at h
    have hw : w 0 = 0 := by linarith [h.2]
    ext i
    · by_cases hi : i = 0
      · simpa [hi] using hw
      have he := congrFun h.1 i
      simp [axis, hi] at he
      exact (mul_eq_zero.mp (show (d i - d 0) * w i = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr (hlt i hi).ne)
    · simpa [axis, hw] using congrFun h.1 0
  have hb : Function.Bijective L := ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨(LinearEquiv.ofBijective L hb).toContinuousLinearEquiv, rfl⟩

private theorem local_pair (d : Coord) (hlt : ∀ i, i ≠ 0 → d i < d 0) :
    ∃ g : Entries → Coord × ℝ, g (diag d) = (axis, d 0) ∧
      ContDiffAt ℝ ω g (diag d) ∧ ∀ᶠ A in 𝓝 (diag d), equation (A, g A) = 0 := by
  have hf := equation_smooth d
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi := invertible d hlt
  refine ⟨hf.implicitFunction hn hi, hf.implicitFunction_apply_self hn hi,
    hf.contDiffAt_implicitFunction hn hi, ?_⟩
  exact (hf.eventually_apply_implicitFunction hn hi).mono fun A h => h.trans (equation_zero d)

/-! The shifted quadratic form, corrected along the eigenvector, stays
positive on all nonzero vectors. Compactness here uses the ambient
sup norm on coordinates, independently of Euclidean normalization. -/

open scoped Matrix

private def form (A : Entries) (p : Coord × ℝ) (w : Coord) : ℝ :=
  p.2 * (w ⬝ᵥ w) - w ⬝ᵥ (Matrix.of A *ᵥ w) + (w ⬝ᵥ p.1)^2

private theorem form_base (d : Coord) (hlt : ∀ i, i ≠ 0 → d i < d 0)
    (w : Coord) (hw : w ≠ 0) : 0 < form (diag d) (axis, d 0) w := by
  have he : form (diag d) (axis, d 0) w =
      (w 0)^2 + (d 0 - d 1) * (w 1)^2 + (d 0 - d 2) * (w 2)^2 := by
    simp [form, diag, entries, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      axis, Fin.sum_univ_three]
    ring
  rw [he]
  have h1 := sub_pos.mpr (hlt 1 (by decide))
  have h2 := sub_pos.mpr (hlt 2 (by decide))
  by_cases h : w 0 ≠ 0
  · positivity
  by_cases k : w 1 ≠ 0
  · positivity
  have l : w 2 ≠ 0 := by
    intro hl
    apply hw
    funext i
    fin_cases i <;> simp_all
  positivity

private theorem form_pos (A : Entries) (p : Coord × ℝ)
    (h : ∀ w ∈ Metric.sphere (0 : Coord) 1, 0 < form A p w) :
    ∀ w, w ≠ 0 → 0 < form A p w := by
  intro w hw
  have ht : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : Coord) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have he : form A p (‖w‖⁻¹ • w) = (‖w‖⁻¹)^2 * form A p w := by
    simp only [form, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  exact pos_of_mul_pos_right (he ▸ h _ ht) (sq_nonneg _)

private theorem form_near (d : Coord) (hlt : ∀ i, i ≠ 0 → d i < d 0)
    (g : Entries → Coord × ℝ) (hg : g (diag d) = (axis, d 0))
    (hc : ContinuousAt g (diag d)) :
    ∀ᶠ A in 𝓝 (diag d), ∀ w, w ≠ 0 → 0 < form A (g A) w := by
  have hu : ∀ᶠ A in 𝓝 (diag d), ∀ w ∈ Metric.sphere (0 : Coord) 1, 0 < form A (g A) w := by
    apply (isCompact_sphere (0 : Coord) 1).eventually_forall_of_forall_eventually
    intro w hw
    have hw' : w ≠ 0 := by
      intro h
      simp [h] at hw
    have hc' : ContinuousAt (fun z : Entries × Coord => g z.1) (diag d, w) :=
      hc.comp_of_eq (continuousAt_fst (p := (diag d, w))) rfl
    have hf : ContinuousAt (fun z : Entries × Coord => form z.1 (g z.1) z.2) (diag d, w) := by
      simp only [form, Matrix.mulVec, dotProduct, Matrix.of_apply]
      fun_prop
    exact hf.eventually (lt_mem_nhds (by simpa only [hg] using form_base d hlt w hw'))
  exact hu.mono fun A h => form_pos A _ h

/-- Removing the component along v converts the corrected form
exactly into the deficit in the Rayleigh quotient. -/
private theorem rayleigh (A : Mat) (v : Coord) (r : ℝ) (hs : Aᵀ = A)
    (hv : v ⬝ᵥ v = 1) (he : A *ᵥ v = r • v)
    (hf : ∀ z, z ≠ 0 → 0 < form (entries A) (v, r) z)
    (w : Coord) (hw : w ⬝ᵥ w = 1) :
    w ⬝ᵥ (A *ᵥ w) ≤ r ∧ (r ≤ w ⬝ᵥ (A *ᵥ w) → projector w = projector v) := by
  have hx : v ⬝ᵥ (A *ᵥ w) = r * (w ⬝ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, he,
      smul_dotProduct, smul_eq_mul, dotProduct_comm v w]
  have hid : form (entries A) (v, r) (w - (w ⬝ᵥ v) • v) = r - w ⬝ᵥ (A *ᵥ w) := by
    have ha : Matrix.of (entries A) = A := rfl
    simp only [form, ha, Matrix.mulVec_sub, Matrix.mulVec_smul, he, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv, hw, hx,
      dotProduct_comm v w]
    ring
  by_cases hz : w - (w ⬝ᵥ v) • v = 0
  · rw [hz] at hid
    have hh : r = w ⬝ᵥ (A *ᵥ w) := sub_eq_zero.mp (by simpa [form] using hid.symm)
    refine ⟨hh.ge, fun _ => ?_⟩
    have heq := sub_eq_zero.mp hz
    have hc : (w ⬝ᵥ v) * (w ⬝ᵥ v) = 1 := by
      calc
        _ = ((w ⬝ᵥ v) • v) ⬝ᵥ ((w ⬝ᵥ v) • v) := by
          rw [smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one]
        _ = 1 := by rw [← heq, hw]
    ext i j
    rw [heq]
    simp only [projector, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination v i * v j * hc
  · have h := hf _ hz
    rw [hid] at h
    exact ⟨(sub_pos.mp h).le, fun he' => (not_le.mpr (sub_pos.mp h) he').elim⟩

private def Maximizes (A : Mat) (v : Coord) : Prop :=
  v ⬝ᵥ v = 1 ∧ ∀ w : Coord, w ⬝ᵥ w = 1 → w ⬝ᵥ (A *ᵥ w) ≤ v ⬝ᵥ (A *ᵥ v)

private def maximizer (A : Mat) : Coord := Classical.epsilon (Maximizes A)

private theorem dot_ortho (O : Mat) (ho : Oᵀ * O = 1) (v w : Coord) :
    (O *ᵥ v) ⬝ᵥ (O *ᵥ w) = v ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    ho, Matrix.one_mulVec]

private theorem dot_pull (O A : Mat) (ho : Oᵀ * O = 1) (w : Coord) :
    (Oᵀ *ᵥ w) ⬝ᵥ ((Oᵀ * A * O) *ᵥ (Oᵀ *ᵥ w)) = w ⬝ᵥ (A *ᵥ w) := by
  have ho' := mul_eq_one_comm.mp ho
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec w, ho', Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, dot_ortho Oᵀ (by rw [Matrix.transpose_transpose, ho'])]

private theorem projector_rotate (O : Mat) (v : Coord) :
    projector (O *ᵥ v) = O * projector v * Oᵀ := by
  change Matrix.vecMulVec (O *ᵥ v) (O *ᵥ v) = O * Matrix.vecMulVec v v * Oᵀ
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- Any Rayleigh maximizer in the laboratory frame gives the projector
of our local eigenvector. This removes both sign and frame choices. -/
private theorem maximizer_rotate (O A : Mat) (ho : Oᵀ * O = 1) (hs : Aᵀ = A)
    (p : Coord × ℝ) (hp : equation (entries (Oᵀ * A * O), p) = 0)
    (hf : ∀ w, w ≠ 0 → 0 < form (entries (Oᵀ * A * O)) p w) :
    projector (maximizer A) = O * projector p.1 * Oᵀ := by
  let B := Oᵀ * A * O
  have hs' : Bᵀ = B := by simp [B, Matrix.transpose_mul, hs, Matrix.mul_assoc]
  rw [equation, Prod.mk_eq_zero] at hp
  have hv : p.1 ⬝ᵥ p.1 = 1 := sub_eq_zero.mp hp.2
  have he : B *ᵥ p.1 = p.2 • p.1 := by
    funext i
    exact sub_eq_zero.mp (congrFun hp.1 i)
  have h := rayleigh B p.1 p.2 hs' hv he hf
  have hu (w : Coord) (hw : w ⬝ᵥ w = 1) : (Oᵀ *ᵥ w) ⬝ᵥ (Oᵀ *ᵥ w) = 1 := by
    rw [dot_ortho Oᵀ (by rw [Matrix.transpose_transpose, mul_eq_one_comm.mp ho]), hw]
  have hr : (O *ᵥ p.1) ⬝ᵥ (A *ᵥ (O *ᵥ p.1)) = p.2 := by
    rw [← dot_pull O A ho, Matrix.mulVec_mulVec p.1, ho, Matrix.one_mulVec, he,
      dotProduct_smul, hv, smul_eq_mul, mul_one]
  have hm : Maximizes A (O *ᵥ p.1) := by
    refine ⟨by rw [dot_ortho O ho, hv], fun w hw => ?_⟩
    rw [hr, ← dot_pull O A ho]
    exact (h _ (hu w hw)).1
  have ht : Maximizes A (maximizer A) := Classical.epsilon_spec ⟨_, hm⟩
  have hw := ht.2 _ hm.1
  rw [hr, ← dot_pull O A ho] at hw
  rw [← (h _ (hu _ ht.1)).2 hw, ← projector_rotate, Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp ho, Matrix.one_mulVec]

private def sym (A : Entries) : Mat := Matrix.of fun i j => (A i j + A j i) / 2

private def pull (O : Mat) (A : Entries) : Entries := entries (Oᵀ * sym A * O)

private def selection (A : Entries) : Entries := entries (projector (maximizer (sym A)))

private theorem sym_transpose (A : Entries) : (sym A)ᵀ = sym A := by
  ext i j
  simp [sym, add_comm]

private theorem pull_rotate (O A : Mat) (ho : Oᵀ * O = 1) (hs : Aᵀ = A) :
    pull O (rotate O A) = entries A := by
  have hs' : (O * A * Oᵀ)ᵀ = O * A * Oᵀ := by
    simp [Matrix.transpose_mul, hs, Matrix.mul_assoc]
  have h : sym (rotate O A) = O * A * Oᵀ := by
    ext i j
    have hh : (O * A * Oᵀ) j i = (O * A * Oᵀ) i j := congrArg (fun M : Mat => M i j) hs'
    simp only [sym, rotate, entries, Matrix.of_apply, hh]
    ring
  unfold pull
  rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ho, one_mul, Matrix.mul_assoc, ho, mul_one]

private theorem pull_smooth (O : Mat) (A : Entries) : ContDiffAt ℝ ω (pull O) A := by
  unfold pull entries
  simp only [Matrix.mul_apply, sym, Matrix.of_apply]
  fun_prop

private theorem project_smooth (O : Mat) (v : Coord) :
    ContDiffAt ℝ ω (fun u => rotate O (projector u)) v := by
  unfold rotate entries
  simp only [Matrix.mul_apply, projector, Matrix.of_apply]
  fun_prop

private theorem along_path (O : Mat) (d : Coord) (ho : Oᵀ * O = 1)
    (g : Entries → Coord × ℝ) (hg : g (diag d) = (axis, d 0))
    (hc : ContDiffAt ℝ ω g (diag d))
    (he : ∀ᶠ A in 𝓝 (diag d), equation (A, g A) = 0)
    (hf : ∀ᶠ A in 𝓝 (rotate O (Matrix.diagonal d)),
      selection A = rotate O (projector (g (pull O A)).1))
    (H : Mat) (hs : ∀ a b, H a b = H b a) :
    ∃ e r, Branch selection O d H e r := by
  let X := fun t => entries (path d H t)
  have h0 : X 0 = diag d := by simp [X, path, diag]
  have hx : ContDiffAt ℝ ω X 0 := by
    unfold X path entries
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hX : Tendsto X (𝓝 0) (𝓝 (diag d)) := h0 ▸ hx.continuousAt
  have hct : ContDiffAt ℝ ω g (X 0) := h0.symm ▸ hc
  have hcomp := hct.fun_comp 0 hx
  have hr : Tendsto (fun t => rotate O (path d H t)) (𝓝 0)
      (𝓝 (rotate O (Matrix.diagonal d))) := by
    simp only [rotate_path]
    have ha : ContinuousAt (fun t : ℝ =>
        rotate O (Matrix.diagonal d) + t • rotate O H) 0 := by fun_prop
    simpa using ha.tendsto
  refine ⟨fun t => (g (X t)).1, fun t => (g (X t)).2, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a => ?_, ?_, ?_, ?_⟩
    · rw [h0, hg]
      rfl
    · rw [h0, hg]
    · exact (contDiffAt_pi.mp hcomp.fst a).differentiableAt (by simp)
    · exact hcomp.snd.differentiableAt (by simp)
    · filter_upwards [hX.eventually he] with t ht
      rw [equation, Prod.mk_eq_zero] at ht
      exact sub_eq_zero.mp ht.2
    · filter_upwards [hX.eventually he] with t ht
      rw [equation, Prod.mk_eq_zero] at ht
      exact fun a => sub_eq_zero.mp (congrFun ht.1 a)
  · filter_upwards [hr.eventually hf] with t ht
    have hH : Hᵀ = H := by ext i j; exact hs j i
    have hpath : (path d H t)ᵀ = path d H t := by simp [path, hH]
    rw [ht, pull_rotate O _ ho hpath]

private theorem local_selection (O : Mat) (d : Coord) (ho : Oᵀ * O = 1)
    (hlt : ∀ i, i ≠ 0 → d i < d 0) :
    ContDiffAt ℝ ω selection (rotate O (Matrix.diagonal d)) ∧
    ∀ H : Mat, (∀ a b, H a b = H b a) → ∃ e r, Branch selection O d H e r := by
  obtain ⟨g, hg, hc, he⟩ := local_pair d hlt
  let A₀ := rotate O (Matrix.diagonal d)
  have h0 : pull O A₀ = diag d := pull_rotate O _ ho (by simp)
  have hp := pull_smooth O A₀
  have ht : Tendsto (pull O) (𝓝 A₀) (𝓝 (diag d)) := h0 ▸ hp.continuousAt
  have hform := form_near d hlt g hg hc.continuousAt
  have hf : ∀ᶠ A in 𝓝 A₀, selection A = rotate O (projector (g (pull O A)).1) := by
    filter_upwards [ht.eventually he, ht.eventually hform] with A hA hA'
    exact congrArg entries (maximizer_rotate O (sym A) ho (sym_transpose A) _ hA hA')
  refine ⟨?_, along_path O d ho g hg hc he hf⟩
  have hc' : ContDiffAt ℝ ω g (pull O A₀) := h0.symm ▸ hc
  exact ((project_smooth O _).fun_comp A₀ (hc'.fun_comp A₀ hp).fst).congr_of_eventuallyEq hf

end KatoProof

open KatoProof in
/-- In dimension three the simple leading spectral projector is smooth
on an open set of entry arrays containing every required base point.
The normalized eigenpair along each symmetric line realizes the same
projector in the fixed laboratory frame. -/
theorem exists_kato : ∃ U F, Kato U F := by
  refine ⟨{A | ContDiffAt ℝ ω selection A}, selection, ?_, ?_, ?_⟩
  · exact isOpen_iff_mem_nhds.mpr fun _ h => ContDiffAt.eventually h (by simp)
  · intro i j A h
    change ContDiffAt ℝ ω selection A at h
    exact ((contDiffAt_pi.mp (contDiffAt_pi.mp h i) j).of_le le_top).contDiffWithinAt
  · intro O d ho h₂ h₁
    apply local_selection O d ho
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact h₁
    · exact h₂.trans_lt h₁

end Nematic.Spectral
