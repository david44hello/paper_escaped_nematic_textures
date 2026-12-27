-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Spectral

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology NNReal ContDiff
namespace Nematic
namespace Infinite
open Spectral

/-! ## Global threshold representatives and local eigenvectors

The scalar composition input is normalized at zero. This is essential
for global W¹,² representatives on open domains of infinite volume.
-/

variable {D : Body} {J : Space → CoreJet} {U : Set Entries} {F : Entries → Entries}
  {fB : Mat → ℝ} {feq S : ℝ}

theorem gap_le_norm (K : CoreJet) : K.gap ≤ 9 * ‖entries K.Q‖ := by
  let Z : CoreJet := ⟨1, by simp, 0, le_rfl, le_rfl, by simp, 0, by intros; rfl, 0, 0⟩
  have hz : entries Z.Q = 0 := by
    simp [Z, CoreJet.Q, CoreJet.lab, show entries (0 : Mat) = 0 from rfl]
  have he := gap_distance K Z
  rw [hz, show Z.gap = 0 by simp [Z, CoreJet.gap], dist_zero_right, dist_zero_right,
    Real.norm_eq_abs] at he
  exact (le_abs_self _).trans he

/-- Center a Lipschitz extension without changing any of its values on
the separated set. The correction vanishes once the norm reaches δ/9. -/
theorem zero_extension (hk : Kato U F) (δ : ℝ) (hδ : 0 < δ) (i j : Fin 3) :
    ∃ (g : Entries → ℝ) (C : ℝ≥0), LipschitzWith C g ∧ g 0 = 0 ∧
      EqOn (fun A => F A i j) g (separated δ) := by
  obtain ⟨g, hg, he⟩ := hk.extension δ hδ i j
  have scale (a : ℝ) : LipschitzWith ‖a‖₊ (fun r : ℝ => a * r) := by
    apply LipschitzWith.of_dist_le_mul
    intro r s
    simp only [Real.dist_eq, ← mul_sub, abs_mul, coe_nnNorm, Real.norm_eq_abs, le_refl]
  have hχ := ((LipschitzWith.const (1 : ℝ)).sub
    ((scale (9 / δ)).comp (lipschitzWith_one_norm (E := Entries)))).max_const 0
  refine ⟨_, _, hg.sub ((scale (g 0)).comp hχ), ?_, ?_⟩
  · simp
  · rintro _ ⟨K, rfl, hK⟩
    have hm : 1 ≤ 9 / δ * ‖entries K.Q‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ, one_mul]
      exact hK.trans (gap_le_norm K)
    simpa [Function.comp_def, max_eq_right (sub_nonpos.mpr hm)] using
      he (show entries K.Q ∈ separated δ from ⟨K, rfl, hK⟩)

/-- The half-threshold extension agrees along the entire tangent line
near the point, even for a tensor exactly at the requested threshold. -/
theorem threshold_projection (ho : IsOpen D.region) (hk : Kato U F)
    (chain : ZeroLipschitzChain D) (b : Potential fB feq S) (h : Spectral.Field D J)
    (hl : ∀ᵐ x ∂D.μ, 0 < (J x).gap → Lift F (J x)) : ThresholdProjection D J := by
  intro δ hδ i j
  obtain ⟨g, C, hg, hz, he⟩ := zero_extension hk (δ / 2) (half_pos hδ) i j
  refine ⟨_, _, chain (fun x => entries (J x).Q) (fun x k => entries ((J x).dQ k))
    h.weak g C hg hz, ?_⟩
  filter_upwards [h.traceless ho, hl] with x ht hx
  intro hgap
  have hpos := hδ.trans_le hgap
  have hv := he (show entries (J x).Q ∈ separated (δ / 2) from
    ⟨J x, rfl, (half_lt_self hδ).le.trans hgap⟩)
  refine ⟨hv.symm.trans (congrFun (congrFun (hx hpos).projection i) j), fun k => ?_⟩
  have hu : entries (J x).Q ∈ U :=
    (hk.simple _ _ (J x).ortho (J x).order₂₃ (sub_pos.mp hpos)).1
  have hf := ((hk.smooth i j).contDiffAt (hk.domain.mem_nhds hu)).differentiableAt
    (by simp)
  rw [(hx hpos).derivative hk hpos, ← hf.lineDeriv_eq_fderiv]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [near_separated hk b.bulkLaw (J x) k (ht k) hδ hgap] with t hs
  exact (he hs).symm

/-- Every unit rank-one projector has a column of length at least
1/√3. The three closed chart patches therefore cover each gap set. -/
theorem charts_cover (K : CoreJet) : ∃ i, 1 / 3 ≤ K.P i i := by
  by_contra! h
  have he := K.projection.2.1
  rw [Matrix.trace, Fin.sum_univ_three] at he
  simp only [Matrix.diag_apply] at he
  linarith only [h 0, h 1, h 2, he]

theorem norm_projection (K : CoreJet) : ‖entries K.P‖ ≤ 1 := by
  have hp : frob K.P = 1 := by
    rw [tr_gram, symmetric_P, K.projection.1, K.projection.2.1]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs, one_pow]
  exact (entry_bound K.P i j).trans_eq hp

theorem labVelocity_norm (K : CoreJet) (k : Fin 3) :
    ∑ a, (labVelocity K k a)^2 = ∑ a, (K.v k a)^2 := by
  simp only [sq]
  change dotProduct (K.O.mulVec (K.v k)) (K.O.mulVec (K.v k)) = dotProduct (K.v k) (K.v k)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    K.ortho, Matrix.one_mulVec]

theorem lab_product (K : CoreJet) (hd : K.Differential) (k a i : Fin 3) :
    K.dP k a i = labVelocity K k a * K.O i 0 + K.O a 0 * labVelocity K k i := by
  simp [CoreJet.dP, CoreJet.lab, Matrix.mul_apply, hd.projection, labVelocity,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem columnSign_sq (K : CoreJet) (i : Fin 3) (hi : 0 < K.P i i) :
    columnSign K i ^ 2 = 1 := by
  rw [columnSign, div_pow, Real.sq_sqrt hi.le, sq]
  exact div_self hi.ne'

/-- Differentiation of the normalized column along the affine tangent
to P. The denominator derivative cancels the term involving dq. -/
theorem normalized_deriv (p q dp dq : ℝ) (hq : 0 < q * q) :
    HasDerivAt (fun t : ℝ =>
      (p*q + t*(dp*q + p*dq)) / √(q*q + t*(dq*q + q*dq))) (dp * (q / √(q*q))) 0 := by
  have aff (x y : ℝ) : HasDerivAt (fun t : ℝ => x + t*y) y 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const y).const_add x
  have hn := Real.sqrt_ne_zero'.mpr hq
  have h := (aff (p*q) (dp*q + p*dq)).div
    ((aff (q*q) (dq*q + q*dq)).sqrt (by simpa using hq.ne')) (by simpa using hn)
  simp only [zero_mul, add_zero, Pi.div_def] at h
  convert h using 1
  have hs := Real.sq_sqrt hq.le
  generalize √(q*q) = d at hn hs ⊢
  field_simp
  rw [hs]
  ring

/-- A compactly supported smooth extension of a normalized column entry
on the projector patch Pᵢᵢ ≥ ε. Cut off the inverse square root first and
multiply by the column entry so that the extension vanishes at zero. -/
theorem column_cutoff (i a : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : Entries → ℝ) (C : ℝ≥0), LipschitzWith C f ∧ f 0 = 0 ∧
      ∀ K : CoreJet, ε ≤ K.P i i →
        f =ᶠ[𝓝 (entries K.P)] (fun A => A a i / √(A i i)) := by
  let V := {A : Entries | 0 < A i i}
  let T := Metric.closedBall (0 : Entries) 1 ∩ {A | ε ≤ A i i}
  have ho : IsOpen V := isOpen_lt continuous_const (by fun_prop)
  have hc : IsCompact T :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))
  have hs : T ⊆ V := fun _ h => hε.trans_le h.2
  have he : ContDiffOn ℝ ∞ (fun A : Entries => A i i) V := by fun_prop
  have hi : ContDiffOn ℝ ∞ (fun A : Entries => (√(A i i))⁻¹) V :=
    (he.sqrt fun _ h => ne_of_gt h).inv fun _ h => Real.sqrt_ne_zero'.mpr h
  obtain ⟨g, hg, hgc, hge⟩ := Spectral.cutoff ho hc hs hi
  let f : Entries → ℝ := fun A => A a i * g A
  have hf : ContDiff ℝ ∞ f := (show ContDiff ℝ ∞ (fun A : Entries => A a i) by fun_prop).mul hg
  have hfc : HasCompactSupport f := hgc.mul_left
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by simp)
  refine ⟨f, C, hC, by simp [f], fun K hK => ?_⟩
  have hm : entries K.P ∈ T := ⟨by simpa [Metric.mem_closedBall] using norm_projection K, hK⟩
  filter_upwards [hge _ hm] with A hA
  simp only [f, hA, div_eq_mul_inv]

theorem column_derivative (K : CoreJet) (hd : K.Differential) (i a : Fin 3)
    (hi : 0 < K.P i i) {f : Entries → ℝ}
    (he : f =ᶠ[𝓝 (entries K.P)] (fun A => A a i / √(A i i))) :
    f (entries K.P) = K.O a 0 * columnSign K i ∧
    ∀ k, lineDeriv ℝ f (entries K.P) (entries (K.dP k)) =
      labVelocity K k a * columnSign K i := by
  refine ⟨?_, fun k => ?_⟩
  · rw [he.self_of_nhds, columnSign, ← mul_div_assoc]
    rfl
  · let c := fun t : ℝ => entries K.P + t • entries (K.dP k)
    have hc : Tendsto c (𝓝 0) (𝓝 (entries K.P)) := by
      have h : Continuous c := by unfold c; fun_prop
      simpa [ContinuousAt, c] using h.continuousAt (x := 0)
    change deriv (fun t => f (c t)) 0 = _
    apply HasDerivAt.deriv
    apply (normalized_deriv (K.O a 0) (K.O i 0)
      (labVelocity K k a) (labVelocity K k i) hi).congr_of_eventuallyEq
    filter_upwards [hc.eventually he] with t ht
    rw [ht]
    simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, entries, lab_product K hd,
      CoreJet.P, Matrix.of_apply]

theorem eigenvector_of_column (K : CoreJet) (i : Fin 3) (hi : 0 < K.P i i)
    {n : Coord} {dn : Fin 3 → Coord}
    (hn : ∀ a, n a = K.O a 0 * columnSign K i)
    (hd : ∀ k a, dn k a = labVelocity K k a * columnSign K i) :
    Eigenvector K i n dn := by
  have hs := columnSign_sq K i hi
  have he : projector n = K.P := by
    ext a b
    simp only [projector, Matrix.of_apply, hn, CoreJet.P]
    rw [mul_mul_mul_comm, ← sq, hs, mul_one]
  refine ⟨fun a => ?_, ?_, ?_, he, hd, ?_⟩
  · rw [hn, columnSign, ← mul_div_assoc]
    rfl
  · change (projector n).trace = 1
    rw [he, K.projection.2.1]
  · funext a
    have h := congrArg (fun M : Mat => M a 0) K.spectral.2.2
    simp only [Matrix.mul_diagonal] at h
    rw [Matrix.mul_apply] at h
    simp only [Matrix.mulVec, dotProduct, hn, ← mul_assoc, ← Finset.sum_mul,
      Pi.smul_apply, smul_eq_mul]
    rw [h]
    ring
  · simp only [hd, mul_pow, hs, mul_one, labVelocity_norm, CoreJet.gradE]

/-- Apply the zero-preserving chain rule to the nine Sobolev entries
of a single threshold representative. No open-set assumption on its
preimage and no global choice of eigenvector sign are required. -/
theorem local_eigenvectors (chain : ZeroLipschitzChain D) (hp : ThresholdProjection D J)
    (hd : ∀ᵐ x ∂D.μ, 0 < (J x).gap → (J x).Differential) : EigenvectorCharts D J := by
  intro δ ε hδ hε i
  choose p dp hw he using hp δ hδ
  let u := fun x : Space => (fun a b => p a b x : Entries)
  let du := fun (x : Space) (k : Fin 3) => (fun a b => dp a b x k : Entries)
  have hu : ∀ᵐ x ∂D.μ, δ ≤ (J x).gap →
      u x = entries (J x).P ∧ ∀ k, du x k = entries ((J x).dP k) := by
    have hall : ∀ᵐ x ∂D.μ, ∀ a b, δ ≤ (J x).gap →
        p a b x = (J x).P a b ∧ ∀ k, dp a b x k = (J x).dP k a b := by
      simp only [ae_all_iff]
      exact he
    filter_upwards [hall] with x hx
    intro hg
    exact ⟨funext fun a => funext fun b => (hx a b hg).1,
      fun k => funext fun a => funext fun b => (hx a b hg).2 k⟩
  choose f C hf hz hlocal using fun a => column_cutoff i a hε
  let n := fun x a => f a (u x)
  let dn := fun x k a => lineDeriv ℝ (f a) (u x) (du x k)
  refine ⟨n, dn, fun a => chain u du hw _ (C a) (hf a) (hz a), ?_⟩
  filter_upwards [hu, hd] with x hx hdx
  intro hg hi
  have hpos := hε.trans_le hi
  have heq (a : Fin 3) := column_derivative (J x) (hdx (hδ.trans_le hg)) i a hpos
    (hlocal a (J x) hi)
  apply eigenvector_of_column _ _ hpos
  · intro a
    unfold n
    rw [(hx hg).1]
    exact (heq a).1
  · intro k a
    unfold dn
    rw [(hx hg).1, (hx hg).2 k]
    exact (heq a).2 k

/-- A countable family suffices simultaneously outside a single null set.
Each nonzero column gives the local identity in Theorem 2(c), with both
squared norms computed from the respective weak derivatives. -/
theorem EigenvectorCharts.cover (hc : EigenvectorCharts D J)
    (hd : ∀ᵐ x ∂D.μ, 0 < (J x).gap → (J x).Differential) :
    ∃ (n : ℕ → Fin 3 → Space → Coord) (dn : ℕ → Fin 3 → Space → Fin 3 → Coord),
      (∀ m i a, W12 D (fun x => n m i x a) (fun x k => dn m i x k a)) ∧
      ∀ᵐ x ∂D.μ, 0 < (J x).gap → ∀ i, (J x).P.col i ≠ 0 → ∃ m,
        Eigenvector (J x) i (n m i x) (dn m i x) ∧
        (J x).gradP = 2 * (∑ k, ∑ a, (dn m i x k a)^2) := by
  let t := fun m : ℕ => 1 / ((m : ℝ) + 1)
  have ht (m : ℕ) : 0 < t m := by unfold t; positivity
  choose n dn hw he using fun m => hc (t m) (t m) (ht m) (ht m)
  refine ⟨n, dn, hw, ?_⟩
  have hall : ∀ᵐ x ∂D.μ, ∀ m i, t m ≤ (J x).gap → t m ≤ (J x).P i i →
      Eigenvector (J x) i (n m i x) (dn m i x) := by
    simp only [ae_all_iff]
    exact he
  filter_upwards [hall, hd] with x hx hdx
  intro hg i hi
  have hn : (J x).O i 0 ≠ 0 := by
    intro hz
    apply hi
    funext a
    change (J x).O a 0 * (J x).O i 0 = 0
    rw [hz, mul_zero]
  have hp : 0 < (J x).P i i := mul_self_pos.mpr hn
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hg hp)
  have hv := hx m i (le_min_iff.mp hm.le).1 (le_min_iff.mp hm.le).2
  exact ⟨m, hv, by rw [hv.gradient, ((J x).pointwise (hdx hg)).1]⟩

end Infinite
end Nematic

