-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.BoxWeak

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff ENNReal

namespace Nematic.Box

/-! Remark 1. The material parameters are K₁ = K₃ = M and K₂ = K₂₄ = 1.
The main comparisons are `remark_one` in the parameter r and `remark_one_M`
in the parameter M. `critical_fields` compares the applied fields.

Strong anchoring is encoded by the weak derivatives of the zero extension
of n − e_z. The auxiliary module BoxWeak proves the needed Sobolev rules.
The equivalence with the boundary formulation is `stable_iff_body`. -/

theorem energy_eq_total (D : Body) (M h : ℝ) (d : Director) :
    energy D.region M h d = d.total D M 1 M 1 0 h := by
  simp [energy, elastic, mass, Director.total, Director.elastic, Director.component,
    Scalar.mass, Body.μ]

theorem vertical_n (x : Space) : vertical.n x = axial 1 := by
  funext i
  fin_cases i <;> simp [Director.n, Frame.axis, vertical, axial]

theorem vertical_G (x : Space) : vertical.G x = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Director.G, Frame.lab, vertical, Jet.matrix]

theorem vertical_anchored {Ω : Set Space} (hΩ : volume Ω ≠ ⊤) : Anchored Ω vertical := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ
  intro i
  simp only [vertical_n, vertical_G]
  exact ⟨memLp_const _, fun _ => memLp_const _, by intros; simp⟩

theorem vertical_energy (Ω : Set Space) (M h : ℝ) : energy Ω M h vertical = 0 := by
  have hj (x : Space) : (vertical.jet x).energy M 1 M 1 = 0 := by
    simp [vertical, Jet.energy, Jet.det]
  simp [energy, elastic, mass, vertical_n, hj, axial]

/-! Links to the common Body API. A Body is plain data, so the only
compatibility needed here is that the constant vertical field satisfies
its Green formula. This condition is absent from the set-based comparison. -/

theorem scalar_dirichlet_iff {D : Body} (f : Scalar) (c : ℝ)
    (hc : (Scalar.mk (fun _ => c) (fun _ _ => 0) (fun _ => c)).H1 D)
    (ht : f.tr =ᵐ[D.σ] fun _ => c) : Dirichlet D.region f.val f.g c ↔ f.H1 D := by
  have he (hf : MemLp f.val 2 D.μ) (hg : ∀ i, MemLp (fun x => f.g x i) 2 D.μ)
      (φ : Space → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (i : Fin 3) :
      (∫ x, (f.val x - c) * diff φ i x + f.g x i * φ x ∂D.μ) =
        (∫ x, f.val x * diff φ i x + f.g x i * φ x ∂D.μ) -
        (∫ x, f.tr x * φ x * D.ν x i ∂D.σ) := by
    have hφ' : MemLp φ 2 D.μ :=
      (hφ.continuous.memLp_of_hasCompactSupport hk).mono_measure Measure.restrict_le_self
    have hi : MemLp (diff φ i) 2 D.μ :=
      ((diff_smooth hφ i).continuous.memLp_of_hasCompactSupport
        (diff_support hk i)).mono_measure Measure.restrict_le_self
    have h1 : Integrable (fun x => f.val x * diff φ i x + f.g x i * φ x) D.μ :=
      (hf.integrable_mul hi).add ((hg i).integrable_mul hφ')
    have h2 : Integrable (fun x => c * diff φ i x) D.μ := hc.1.integrable_mul hi
    have hb : (∫ x, f.tr x * φ x * D.ν x i ∂D.σ) = (∫ x, c * diff φ i x ∂D.μ) := by
      refine Eq.trans ?_ (show (∫ x, c * diff φ i x ∂D.μ) =
        (∫ x, c * φ x * D.ν x i ∂D.σ) by
          simpa [diff, basis] using hc.2.2.2 φ hφ hk i).symm
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      rw [hx]
    rw [hb, ← integral_sub h1 h2]
    apply integral_congr_ae
    filter_upwards with x
    ring
  constructor
  · rintro ⟨hf,hg,hw⟩
    refine ⟨hf, hc.2.1.ae_eq ht.symm, hg, fun φ hφ hk i => ?_⟩
    exact sub_eq_zero.mp ((he hf hg φ hφ hk i).symm.trans (hw φ hφ hk i))
  · rintro ⟨hf,_,hg,hw⟩
    refine ⟨hf,hg,fun φ hφ hk i => ?_⟩
    exact (he hf hg φ hφ hk i).trans (sub_eq_zero.mpr (hw φ hφ hk i))

theorem anchored_iff {D : Body} {d : Director} (hv : vertical.H1 D) (hs : d.strong D) :
    Anchored D.region d ↔ d.H1 D := by
  have h (i : Fin 3) : Dirichlet D.region (fun x => d.n x i) (fun x => d.G x i)
      (axial 1 i) ↔ (d.component i).H1 D := by
    apply scalar_dirichlet_iff (d.component i)
    · simpa [Director.component, vertical_G, vertical_n, show vertical.tr = fun _ => axial 1
        from rfl] using hv.1 i
    · filter_upwards [hs] with x hx
      exact congrFun hx i
  refine ⟨fun ha => ⟨fun i => (h i).mp (ha i), ?_⟩, fun hd i => (h i).mpr (hd.1 i)⟩
  filter_upwards [hs] with x hx
  simp [hx, axial]

theorem stable_iff_body {D : Body} (hv : vertical.H1 D) (M h : ℝ) :
    Stable D.region M h ↔ ∀ d : Director, d.H1 D → d.strong D →
      vertical.total D M 1 M 1 0 h ≤ d.total D M 1 M 1 0 h := by
  constructor
  · intro hs d hd ht
    rw [← energy_eq_total, ← energy_eq_total]
    exact hs d ((anchored_iff hv ht).mpr hd)
  · intro hs d hd
    let d' := { d with tr := fun _ => axial 1 }
    have ht : d'.strong D := Eventually.of_forall fun _ => rfl
    have hle := hs d' ((anchored_iff hv ht).mp hd) ht
    rw [← energy_eq_total, ← energy_eq_total] at hle
    exact hle

theorem mass_nonneg (Ω : Set Space) (d : Director) : 0 ≤ mass Ω d :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem elastic_nonneg {M : ℝ} (hM : 1 ≤ M) (Ω : Set Space) (d : Director) :
    0 ≤ elastic Ω d M := by
  apply integral_nonneg
  intro x
  have hk : 0 < kpw M 1 M 1 := kpw_pos _ _ _ _ (by linarith) one_pos
    (by rw [min_eq_right hM]; norm_num)
  exact (mul_nonneg (half_pos hk).le (Jet.grad_nonneg _)).trans (Jet.coercive _ _ _ _ _)

/-- The threshold defines a closed interval of stable physical field
parameters. This includes the possibility that the interval is unbounded. -/
theorem stable_iff_threshold {Ω : Set Space} {M h : ℝ} (hM : 1 ≤ M) (hh : 0 ≤ h) :
    Stable Ω M h ↔ ENNReal.ofReal h ≤ threshold Ω M := by
  constructor
  · intro hs
    exact le_iSup_of_le h (le_iSup_of_le hh (le_iSup_of_le hs le_rfl))
  intro hle d hd
  rw [vertical_energy, energy]
  have he := elastic_nonneg hM Ω d
  rcases (mass_nonneg Ω d).eq_or_lt with hz | hp
  · rwa [← hz, mul_zero, sub_zero]
  have hsup : threshold Ω M ≤ ENNReal.ofReal (2 * elastic Ω d M / mass Ω d) := by
    refine iSup_le fun u => iSup_le fun _ => iSup_le fun hu => ENNReal.ofReal_le_ofReal ?_
    have hv := hu d hd
    rw [vertical_energy, energy] at hv
    exact (le_div_iff₀ hp).mpr (by linarith only [hv])
  have hbound : h ≤ 2 * elastic Ω d M / mass Ω d :=
    le_of_not_gt fun hlt => (ENNReal.ofReal_lt_ofReal_iff'.mpr
      ⟨hlt,lt_of_le_of_lt (by positivity) hlt⟩).not_ge (hle.trans hsup)
  linarith only [(le_div_iff₀ hp).mp hbound]

def splay (d : Director) (x : Space) := (d.G x).trace
def bend (d : Director) (x : Space) : Coord := -((d.G x).mulVec (d.n x))
def bendSq (d : Director) (x : Space) := ∑ i, bend d x i ^ 2
def cost (d : Director) (x : Space) := splay d x ^ 2 + bendSq d x

theorem unit (d : Director) (x : Space) : ∑ i, d.n x i ^ 2 = 1 := by
  simpa [Director.n, Fin.sum_univ_succ, add_assoc] using (d.frame x).unit

theorem coord_le (d : Director) (x : Space) (i : Fin 3) : |d.n x i| ≤ 1 := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => d.n x j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [unit] at h
  nlinarith [sq_abs (d.n x i)]

theorem splay_eq (d : Director) (x : Space) :
    splay d x = (d.jet x).a + (d.jet x).d := by
  unfold splay Director.G Frame.lab
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (d.frame x).ortho, one_mul]
  simp [Jet.matrix, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]

theorem bendSq_eq (d : Director) (x : Space) :
    bendSq d x = (d.jet x).x ^ 2 + (d.jet x).y ^ 2 := by
  let e := d.frame x
  let j := d.jet x
  have ha : e.axis = e.O.mulVec (Pi.single 2 1) := by
    ext i
    simp [Frame.axis, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hb : (e.lab j).mulVec e.axis = e.O.mulVec (j.matrix.mulVec (Pi.single 2 1)) := by
    rw [ha, Frame.lab, Matrix.mulVec_mulVec, Matrix.mul_assoc, e.ortho, mul_one,
      Matrix.mulVec_mulVec]
  have ho (v : Coord) : (e.O.mulVec v) ⬝ᵥ (e.O.mulVec v) = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, e.ortho,
      Matrix.one_mulVec]
  change ∑ i, (-(e.lab j).mulVec e.axis i) ^ 2 = j.x ^ 2 + j.y ^ 2
  simp only [hb, sq, neg_mul_neg]
  rw [← dotProduct, ho]
  simp [Matrix.mulVec, dotProduct, Jet.matrix, Fin.sum_univ_succ, Pi.single_apply]

variable {d : Director} {Ω : Set Space}

theorem grad_lp (hd : Anchored Ω d) (i j : Fin 3) :
    MemLp (fun x => d.G x i j) 2 (volume.restrict Ω) := (hd i).2.1 j

theorem splay_lp (hd : Anchored Ω d) :
    MemLp (splay d) 2 (volume.restrict Ω) := by
  change MemLp (fun x => splay d x) 2 (volume.restrict Ω)
  simp only [splay, Matrix.trace, Matrix.diag, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  exact (grad_lp hd 0 0).add ((grad_lp hd 1 1).add (grad_lp hd 2 2))

theorem bend_lp (hd : Anchored Ω d) (i : Fin 3) :
    MemLp (fun x => bend d x i) 2 (volume.restrict Ω) := by
  have ht (j : Fin 3) : MemLp (fun x => d.G x i j * d.n x j) 2 (volume.restrict Ω) := by
    refine (grad_lp hd i j).of_le ((grad_lp hd i j).aestronglyMeasurable.mul
      (hd j).1.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs (d.n x j)]
    exact mul_le_of_le_one_right (norm_nonneg _) (coord_le d x j)
  simp only [bend, Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact ((ht 0).add ((ht 1).add (ht 2))).neg

theorem bendSq_int (hd : Anchored Ω d) : IntegrableOn (bendSq d) Ω :=
  integrable_finsetSum _ fun i _ => (bend_lp hd i).integrable_sq

theorem cost_int (hd : Anchored Ω d) : IntegrableOn (cost d) Ω :=
  (splay_lp hd).integrable_sq.add (bendSq_int hd)

theorem cost_nonneg (d : Director) (x : Space) : 0 ≤ cost d x :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The cancellation of the saddle-splay term follows by interchanging
the derivatives in each ordered pair of gradient entries. -/
theorem null_zero (hd : Anchored ball d) :
    IntegrableOn (fun x => nullTerm (d.G x)) ball ∧
    (∫ x in ball, nullTerm (d.G x)) = 0 := by
  let A := fun (i j : Fin 3) (x : Space) => d.G x i j * d.G x j i - d.G x i i * d.G x j j
  have hi (i j : Fin 3) : IntegrableOn (A i j) ball :=
    ((grad_lp hd i j).integrable_mul (grad_lp hd j i)).sub
      ((grad_lp hd i i).integrable_mul (grad_lp hd j j))
  have hz (i j : Fin 3) : (∫ x in ball, A i j x) = 0 := by
    unfold A
    rw [integral_sub]
    · exact sub_eq_zero.mpr (mixed_ibp (hd i) (hd j) j i)
    · exact (grad_lp hd i j).integrable_mul (grad_lp hd j i)
    · exact (grad_lp hd i i).integrable_mul (grad_lp hd j j)
  have he (x : Space) : nullTerm (d.G x) = ∑ i, ∑ j, A i j x := by
    simp only [nullTerm, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq, Finset.sum_mul,
      Finset.mul_sum, A, Finset.sum_sub_distrib]
    exact congrArg (_ - ·) Finset.sum_comm
  have hr (i : Fin 3) : IntegrableOn (fun x => ∑ j, A i j x) ball :=
    integrable_finsetSum _ fun j _ => hi i j
  simp only [he]
  refine ⟨integrable_finsetSum _ fun i _ => hr i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hr i)]
  exact Finset.sum_eq_zero fun i _ => by
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact Finset.sum_eq_zero fun j _ => hz i j

/-- No extra moving-frame regularity is required. The two equal hard
constants let us express the entire density in laboratory coordinates. -/
theorem energy_int (hd : Anchored Ω d) (M : ℝ) :
    IntegrableOn (fun x => (d.jet x).energy M 1 M 1) Ω := by
  have hg : IntegrableOn (fun x => frob (d.G x)) Ω :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (grad_lp hd i j).integrable_sq
  apply ((hg.const_mul (1/2 : ℝ)).add ((cost_int hd).const_mul ((M-1)/2))).congr
  filter_upwards with x
  change 1/2 * frob (d.G x) + (M-1)/2 * cost d x = _
  rw [Director.G, Frame.lab_grad, cost, splay_eq, bendSq_eq]
  unfold Jet.energy Jet.grad Jet.det
  ring

theorem elastic_floor (hd : Anchored ball d) (M : ℝ) :
    M / 2 * (∫ x in ball, cost d x) ≤ elastic ball d M := by
  obtain ⟨hi,hz⟩ := null_zero hd
  have h := integral_mono (((cost_int hd).const_mul (M/2)).add (hi.const_mul (1/2 : ℝ)))
    (energy_int hd M) (by
      intro x
      change M/2 * cost d x + 1/2 * nullTerm (d.G x) ≤ (d.jet x).energy M 1 M 1
      rw [Director.G, Frame.lab_null, cost, splay_eq, bendSq_eq]
      unfold Jet.energy
      linarith only [sq_nonneg ((d.jet x).c - (d.jet x).b)])
  simp only [Pi.add_apply] at h
  rw [integral_add ((cost_int hd).const_mul _) (hi.const_mul _),
    integral_const_mul, integral_const_mul, hz, mul_zero, add_zero] at h
  exact h

def proj (x : Space) (v : Coord) := ∑ j, x j * v j
def flux (i : Fin 3) (p : Space × Coord) := proj p.1 p.2 * p.2 0 ^ 2 * p.2 i

def partialFlux (d : Director) (i : Fin 3) (x : Space) :=
  let n := d.n x
  let G := d.G x
  ((n i + proj x (fun j => G j i)) * n 0 ^ 2 +
    proj x n * (2 * n 0 * G 0 i)) * n i + proj x n * n 0 ^ 2 * G i i

theorem flux_deriv (d : Director) (i : Fin 3) (x : Space) :
    HasDerivAt (fun t : ℝ => flux i (x + t • EuclideanSpace.single i 1,
      d.n x + t • (fun j => d.G x j i))) (partialFlux d i x) 0 := by
  have h (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a)
  have hn (j : Fin 3) := h (d.n x j) (d.G x j i)
  have hx (j : Fin 3) := h (x j) (EuclideanSpace.single i (1 : ℝ) j)
  have hp : HasDerivAt (fun t : ℝ => proj (x + t • EuclideanSpace.single i 1)
      (d.n x + t • (fun j => d.G x j i)))
      (d.n x i + proj x (fun j => d.G x j i)) 0 := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hx j).fun_mul (hn j)
    simpa [proj, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      ite_mul, Finset.sum_add_distrib] using hh
  unfold flux partialFlux
  convert (hp.fun_mul ((hn 0).fun_pow 2)).fun_mul (hn i) using 1
  simp

def divergence (d : Director) (x : Space) :=
  d.n x 0 ^ 2 * (1 - proj x (bend d x) + proj x (d.n x) * splay d x) -
    2 * proj x (d.n x) * d.n x 0 * bend d x 0

/-- The printed divergence formula, with B = -G n in laboratory coordinates. -/
theorem divergence_eq (d : Director) (x : Space) :
    divergence d x = ∑ i, partialFlux d i x := by
  have hu := unit d x
  simp [Fin.sum_univ_succ] at hu
  unfold divergence
  rw [← hu]
  simp [partialFlux, proj, bend, Matrix.mulVec, dotProduct, splay, Matrix.trace,
    Matrix.diag, Fin.sum_univ_succ]
  ring

/-- Expand the scalar product in the flux. Each summand is a coordinate
times a product of four bounded H¹ functions, the first with zero trace. -/
theorem partialFlux_zero (hd : Anchored ball d) (i : Fin 3) :
    IntegrableOn (partialFlux d i) ball ∧ (∫ x in ball, partialFlux d i x) = 0 := by
  have h0 : Dirichlet ball (fun x => d.n x 0) (fun x => d.G x 0) 0 := hd 0
  have h1 (j : Fin 3) : ∀ x, |d.n x j| ≤ 1 := fun x => coord_le d x j
  have h2 (x : Space) : |d.n x 0 * d.n x 0| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h1 0 x)).trans (h1 0 x)
  have h3 (x : Space) : |d.n x 0 * d.n x 0 * d.n x i| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h1 i x)).trans (h2 x)
  have hs := mul_dirichlet h0 h0 (h1 0) (h1 0)
  have ht := mul_dirichlet hs (hd i) h2 (h1 i)
  let A := fun (j : Fin 3) (x : Space) =>
    d.n x 0 * d.n x 0 * d.n x i * d.n x j * (basis i) j +
      (((d.G x 0 i * d.n x 0 + d.G x 0 i * d.n x 0) * d.n x i +
        d.G x i i * (d.n x 0 * d.n x 0)) * d.n x j +
        d.G x j i * (d.n x 0 * d.n x 0 * d.n x i)) * x j
  have ha (j : Fin 3) : IntegrableOn (A j) ball ∧ (∫ x in ball, A j x) = 0 :=
    coordinate_test (mul_dirichlet ht (hd j) h3 (h1 j)) i j
  have he : partialFlux d i = fun x => ∑ j, A j x := by
    funext x
    fin_cases i <;> simp [partialFlux, proj, A, basis, Fin.sum_univ_succ] <;> ring
  rw [he]
  refine ⟨integrable_finsetSum _ fun j _ => (ha j).1, ?_⟩
  rw [integral_finsetSum _ (fun j _ => (ha j).1)]
  exact Finset.sum_eq_zero fun j _ => (ha j).2

theorem divergence_zero (hd : Anchored ball d) :
    IntegrableOn (divergence d) ball ∧ (∫ x in ball, divergence d x) = 0 := by
  have h := partialFlux_zero hd
  have he : divergence d = fun x => ∑ i, partialFlux d i x := funext (divergence_eq d)
  rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1, ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_eq_zero fun i _ => (h i).2

def factor (d : Director) (x : Space) := |splay d x| + 3 * √(bendSq d x)
def product (d : Director) (x : Space) := |d.n x 0| * factor d x

theorem bendSq_nonneg (d : Director) (x : Space) : 0 ≤ bendSq d x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem proj_bound {x : Space} (hx : x ∈ ball) (v : Coord) :
    |proj x v| ≤ √(∑ i, v i ^ 2) := by
  have hx' : ‖x‖ ≤ 1 := (show ‖x‖ < 1 by simpa [ball] using hx).le
  have hsq : ∑ i, x i ^ 2 ≤ 1 := by
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] using
      (pow_le_pow_left₀ (norm_nonneg x) hx' 2)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => x i) v).trans
    (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsq)

theorem div_bound (d : Director) {x : Space} (hx : x ∈ ball) :
    d.n x 0 ^ 2 - divergence d x ≤ product d x := by
  have h0 := coord_le d x 0
  have hn : |proj x (d.n x)| ≤ 1 := by
    simpa only [unit, Real.sqrt_one] using proj_bound hx (d.n x)
  have hb : |proj x (bend d x)| ≤ √(bendSq d x) := proj_bound hx _
  have hb0 : |bend d x 0| ≤ √(bendSq d x) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun i => bend d x i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
  have h1 : d.n x 0 ^ 2 ≤ |d.n x 0| := by
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) h0
  have ht : |proj x (bend d x) - proj x (d.n x) * splay d x| ≤
      √(bendSq d x) + |splay d x| := by
    refine (abs_sub _ _).trans (add_le_add hb ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hn
  have hu : |proj x (d.n x) * d.n x 0 * bend d x 0| ≤ |d.n x 0| * √(bendSq d x) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hn) hb0 (abs_nonneg _) (abs_nonneg _)
  have hm := mul_le_mul h1 ht (abs_nonneg _) (abs_nonneg _)
  have ha := (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans hm
  unfold divergence product factor
  linarith only [ha, (le_abs_self _).trans hu]

theorem product_int (hd : Anchored Ω d) : IntegrableOn (product d) Ω := by
  have hb : MemLp (fun x => √(bendSq d x)) 2 (volume.restrict Ω) := by
    apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      (bendSq_int hd).aestronglyMeasurable)).mpr
    simpa only [Function.comp_apply, Real.sq_sqrt (bendSq_nonneg _ _)] using
      (show Integrable (bendSq d) (volume.restrict Ω) from bendSq_int hd)
  exact (hd 0).1.abs.integrable_mul ((splay_lp hd).abs.add (hb.const_mul 3))

theorem young (hd : Anchored Ω d) (u : ℝ) :
    2*u * (∫ x in Ω, product d x) ≤
      u^2 * mass Ω d + 10 * (∫ x in Ω, cost d x) := by
  unfold mass
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hd 0).1.integrable_sq.const_mul _) ((cost_int hd).const_mul _)]
  apply integral_mono ((product_int hd).const_mul _)
    (((hd 0).1.integrable_sq.const_mul _).add ((cost_int hd).const_mul _))
  intro x
  have h : factor d x ^ 2 ≤ 10 * cost d x := by
    unfold factor cost
    linarith only [sq_nonneg (3 * |splay d x| - √(bendSq d x)),
      Real.sq_sqrt (bendSq_nonneg d x), sq_abs (splay d x)]
  simp only [Pi.add_apply, product]
  have h' := sq_nonneg (u * |d.n x 0| - factor d x)
  rw [sub_sq, mul_pow, sq_abs] at h'
  linarith only [h,h']

/-- Both inequalities in the ball estimate, with Cauchy-Schwarz obtained
from the nonpositive discriminant of the integrated Young inequality. -/
theorem ball_estimate (hd : Anchored ball d) :
    mass ball d ≤ (∫ x in ball, product d x) ∧
    (∫ x in ball, product d x) ≤ √10 * √(mass ball d) * √(∫ x in ball, cost d x) := by
  constructor
  · obtain ⟨hi, hz⟩ := divergence_zero hd
    unfold mass
    rw [← sub_zero (∫ x in ball, d.n x 0 ^ 2), ← hz,
      ← integral_sub (hd 0).1.integrable_sq hi]
    apply integral_mono_ae ((hd 0).1.integrable_sq.sub hi) (product_int hd)
    filter_upwards [ae_restrict_mem (show MeasurableSet ball from measurableSet_ball)]
      with x hx using div_bound d hx
  · have h := discrim_le_zero (a := mass ball d) (b := -2 * ∫ x in ball, product d x)
      (c := 10 * ∫ x in ball, cost d x) (fun u => by linarith only [young hd u])
    unfold discrim at h
    have hm := mass_nonneg ball d
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10), ← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    linarith only [h]

theorem ball_elastic
    (hd : Anchored ball d) {M : ℝ} (hM : 0 ≤ M) :
    M/20 * mass ball d ≤ elastic ball d M := by
  have h : mass ball d ≤ 10 * (∫ x in ball, cost d x) := by
    linarith only [(ball_estimate hd).1, young hd 1]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h hM]) (elastic_floor hd M)

theorem ball_stable
    {M h : ℝ} (hM : 0 ≤ M) (hh : h ≤ M/10) : Stable ball M h := by
  intro d hd
  rw [vertical_energy, energy]
  have hm := mass_nonneg ball d
  linarith only [ball_elastic hd hM, mul_le_mul_of_nonneg_right hh hm]

theorem ball_threshold
    {M : ℝ} (hM : 0 ≤ M) : ENNReal.ofReal (M/10) ≤ threshold ball M :=
  le_iSup_of_le (M/10) (le_iSup_of_le (by positivity : 0 ≤ M/10)
    (le_iSup_of_le (ball_stable hM le_rfl) le_rfl))

/-! Rectangular domains and the separated sine mode. -/

theorem chart_preserving : MeasurePreserving chart volume volume :=
  PiLp.volume_preserving_ofLp (Fin 3)

theorem region_volume {L : Coord} (hL : ∀ i, 0 < L i) :
    volume (region L) = ENNReal.ofReal (L 0 * L 1 * L 2) := by
  rw [region, chart_preserving.measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)).nullMeasurableSet, volume_pi_pi]
  simp [Fin.prod_univ_succ, Real.volume_Ioo, ENNReal.ofReal_mul (hL 0).le,
    ENNReal.ofReal_mul (hL 1).le, mul_assoc]

theorem continuous_int {f : Space → ℝ} (hf : Continuous f) (L : Coord) :
    IntegrableOn f (region L) := by
  have hK := isCompact_Icc.image (s := Icc (0 : Coord) L) chart.symm.continuous
  apply (hf.continuousOn.integrableOn_compact hK).mono_set
  intro x hx
  refine ⟨chart x, ⟨fun i => ?_, fun i => ?_⟩, chart.symm_apply_apply x⟩
  · exact (hx i (mem_univ i)).1.le
  · exact (hx i (mem_univ i)).2.le

theorem continuous_lp {f : Space → ℝ} (hf : Continuous f) (L : Coord) :
    MemLp f 2 (volume.restrict (region L)) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr (continuous_int (hf.pow 2) L)

theorem separate (L : Coord) (f g k : ℝ → ℝ) :
    (∫ x in region L, f (x 0) * g (x 1) * k (x 2)) =
      (∫ t in Ioo 0 (L 0), f t) * (∫ t in Ioo 0 (L 1), g t) * (∫ t in Ioo 0 (L 2), k t) := by
  let F : Fin 3 → ℝ → ℝ := ![f,g,k]
  let μ := fun i => (volume : Measure ℝ).restrict (Ioo 0 (L i))
  have e := chart_preserving.setIntegral_preimage_emb chart.toHomeomorph.measurableEmbedding
    (fun y => ∏ i, F i (y i)) (univ.pi fun i => Ioo 0 (L i))
  rw [volume_pi, Measure.restrict_pi_pi] at e
  have h := e.trans (integral_fintype_prod_eq_prod (μ := μ) F)
  simpa [F, μ, region, Fin.prod_univ_succ, mul_assoc, chart] using h

theorem wave_int {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioo 0 a, wave a t ^ 2) = a / 2 := by
  have hp : π/a ≠ 0 := by positivity
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.le]
  unfold wave
  rw [intervalIntegral.integral_comp_mul_left (fun u => Real.sin u ^ 2) hp,
    mul_zero, div_mul_cancel₀ _ ha.ne', integral_sin_sq]
  simp [smul_eq_mul]
  field_simp

theorem waveD_int {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioo 0 a, waveD a t ^ 2) = (π / a)^2 * (a / 2) := by
  have hp : π/a ≠ 0 := by positivity
  simp only [waveD, mul_pow]
  rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_comp_mul_left (fun u => Real.cos u ^ 2) hp,
    mul_zero, div_mul_cancel₀ _ ha.ne', integral_cos_sq]
  simp [smul_eq_mul, ha.ne']
  field_simp

def modeMass (L : Coord) := L 0 * L 1 * L 2 / 8

theorem mode_int {L : Coord} (hL : ∀ i, 0 < L i) :
    (∫ x in region L, mode L x ^ 2) = modeMass L := by
  simp only [mode, mul_pow]
  rw [separate L (fun t => wave (L 0) t ^ 2) (fun t => wave (L 1) t ^ 2)
    (fun t => wave (L 2) t ^ 2), wave_int (hL 0), wave_int (hL 1), wave_int (hL 2)]
  unfold modeMass
  ring

theorem modeGrad_int {L : Coord} (hL : ∀ i, 0 < L i) (i : Fin 3) :
    (∫ x in region L, modeGrad L x i ^ 2) = (π / L i)^2 * modeMass L := by
  fin_cases i <;> simp [modeGrad, mul_pow]
  · rw [separate L (fun t => waveD (L 0) t ^ 2) (fun t => wave (L 1) t ^ 2)
      (fun t => wave (L 2) t ^ 2), waveD_int (hL 0), wave_int (hL 1), wave_int (hL 2)]
    unfold modeMass
    ring
  · rw [separate L (fun t => wave (L 0) t ^ 2) (fun t => waveD (L 1) t ^ 2)
      (fun t => wave (L 2) t ^ 2), wave_int (hL 0), waveD_int (hL 1), wave_int (hL 2)]
    unfold modeMass
    ring
  · rw [separate L (fun t => wave (L 0) t ^ 2) (fun t => wave (L 1) t ^ 2)
      (fun t => waveD (L 2) t ^ 2), wave_int (hL 0), wave_int (hL 1), waveD_int (hL 2)]
    unfold modeMass
    ring

def quadratic (M : ℝ) (g : Coord) := M * g 0 ^ 2 + g 1 ^ 2 + M * g 2 ^ 2

theorem mode_contDiff (L : Coord) : ContDiff ℝ ∞ (mode L) := by
  unfold mode wave
  fun_prop

theorem modeGrad_continuous (L : Coord) (i : Fin 3) :
    Continuous (fun x => modeGrad L x i) := by
  fin_cases i <;> simp [modeGrad, wave, waveD] <;> fun_prop

theorem quadratic_int {L : Coord} (hL : ∀ i, 0 < L i) (M : ℝ) :
    (∫ x in region L, quadratic M (modeGrad L x)) = quotient L M * modeMass L := by
  have hi (i : Fin 3) : IntegrableOn (fun x => modeGrad L x i ^ 2) (region L) :=
    continuous_int ((modeGrad_continuous L i).pow 2) L
  have h01 : IntegrableOn (fun x => M * modeGrad L x 0 ^ 2 + modeGrad L x 1 ^ 2) (region L) :=
    ((hi 0).const_mul M).add (hi 1)
  unfold quadratic
  rw [integral_add h01 ((hi 2).const_mul M),
    integral_add ((hi 0).const_mul M) (hi 1), integral_const_mul, integral_const_mul,
    modeGrad_int hL 0, modeGrad_int hL 1, modeGrad_int hL 2]
  unfold quotient
  ring

theorem rayleigh {L : Coord} (hL : ∀ i, 0 < L i) (M : ℝ) :
    (∫ x in region L, quadratic M (modeGrad L x)) / (∫ x in region L, mode L x ^ 2) =
      quotient L M := by
  have hm : 0 < modeMass L :=
    div_pos (mul_pos (mul_pos (hL 0) (hL 1)) (hL 2)) (by norm_num)
  rw [quadratic_int hL, mode_int hL, mul_div_cancel_right₀ _ hm.ne']

/-! Green's identity for smooth functions that vanish on all six faces.
This is proved for the actual box, using Mathlib's divergence theorem. -/

def OnFaces (L : Coord) (f : Space → ℝ) (a : ℝ) : Prop :=
  ∀ x : Space, ∀ i, x i = 0 ∨ x i = L i → f x = a

theorem integral_region (L : Coord) (f : Space → ℝ) :
    (∫ x in region L, f x) = ∫ y in Icc (0 : Coord) L, f (chart.symm y) := by
  have h := chart_preserving.setIntegral_preimage_emb chart.toHomeomorph.measurableEmbedding
    (fun y => f (chart.symm y)) (univ.pi fun i => Ioo 0 (L i))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  refine h.trans (setIntegral_congr_set ?_)
  exact Measure.univ_pi_Ioo_ae_eq_Icc (f := (0 : Coord)) (g := L)

theorem face_ibp {L : Coord} (hL : ∀ i, 0 < L i)
    {u : Space → ℝ} (hu : ContDiff ℝ ∞ u) (hz : OnFaces L u 0) (j : Fin 3) :
    (∫ x in region L, fderiv ℝ u x (EuclideanSpace.single j 1)) = 0 := by
  let F := fun (i : Fin 3) (y : Coord) => if i = j then u (chart.symm y) else 0
  let D := fun (i : Fin 3) (y : Coord) =>
    if i = j then (fderiv ℝ u (chart.symm y)).comp chart.symm.toContinuousLinearMap
    else (0 : Coord →L[ℝ] ℝ)
  have hc (i) : Continuous (F i) := by
    by_cases h : i = j
    · simp only [F, ite_eq_left h]
      exact hu.continuous.comp chart.symm.continuous
    · simp [F, h, continuous_const]
  have hd (y : Coord) (i) : HasFDerivAt (F i) (D i y) y := by
    by_cases h : i = j
    · simp only [F, D, ite_eq_left h]
      exact ((hu.differentiable (by simp) _).hasFDerivAt).comp y chart.symm.hasFDerivAt
    · simp only [F, D, ite_eq_right h]
      exact hasFDerivAt_const _ _
  have he (y : Coord) : ∑ i, D i y (Pi.single i 1) =
      fderiv ℝ u (chart.symm y) (EuclideanSpace.single j 1) := by
    rw [Finset.sum_eq_single j]
    · simp only [D, ite_eq_left rfl, ContinuousLinearMap.comp_apply]
      rfl
    · intro i _ h
      simp [D, h]
    · simp
  have hi : IntegrableOn (fun y => ∑ i, D i y (Pi.single i 1)) (Icc 0 L) := by
    simp only [he]
    exact (((hu.continuous_fderiv (by simp)).comp chart.symm.continuous).clm_apply
      continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have h := integral_divergence_of_hasFDerivAt_off_countable' (n := 2) (0 : Coord) L
    (fun i => (hL i).le) F D ∅ countable_empty (fun i => (hc i).continuousOn)
    (fun y _ i => hd y i) hi
  simp only [he] at h
  rw [integral_region, h]
  apply Finset.sum_eq_zero
  intro i _
  have hf (y : Fin 2 → ℝ) (b : ℝ) (hb : b = 0 ∨ b = L i) :
      F i (i.insertNth b y) = 0 := by
    have h0 := hz (chart.symm (i.insertNth b y)) i (by
      change (i.insertNth b y : Coord) i = 0 ∨ (i.insertNth b y : Coord) i = L i
      simpa using hb)
    simp [F, h0]
  simp only [hf _ _ (Or.inr rfl), Pi.zero_apply, hf _ _ (Or.inl rfl), integral_zero, sub_zero]

theorem dirichlet_of_smooth {L : Coord} (hL : ∀ i, 0 < L i) {f : Space → ℝ} {g : Space → Coord}
    {c : ℝ} (hf : ContDiff ℝ ∞ f) (hz : OnFaces L f c)
    (hg : ∀ x i, HasLineDerivAt ℝ f (g x i) x (EuclideanSpace.single i 1)) :
    Dirichlet (region L) f g c := by
  have he (x i) : g x i = fderiv ℝ f x (EuclideanSpace.single i 1) :=
    (hg x i).unique (((hf.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt _)
  refine ⟨continuous_lp hf.continuous _, fun i => continuous_lp ?_ _, ?_⟩
  · simp only [he]
    exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  intro φ hφ _ i
  let u := fun x => (f x - c) * φ x
  have hu : ContDiff ℝ ∞ u := (hf.sub contDiff_const).mul hφ
  have huv (x) : (f x - c) * fderiv ℝ φ x (EuclideanSpace.single i 1) + g x i * φ x =
      fderiv ℝ u x (EuclideanSpace.single i 1) := by
    rw [he]
    have hh := (((hf.differentiable (by simp) x).hasFDerivAt).sub_const c).mul
      (hφ.differentiable (by simp) x).hasFDerivAt
    change _ = fderiv ℝ ((fun y => f y - c) * φ) x (EuclideanSpace.single i 1)
    rw [hh.fderiv]
    simp [smul_eq_mul, mul_comm]
  simp only [huv]
  exact face_ibp hL hu (by intro x j hj; simp [u, hz x j hj]) i

theorem mode_faces {L : Coord} (hL : ∀ i, 0 < L i) : OnFaces L (mode L) 0 := by
  intro x i hi
  have hw : wave (L i) (x i) = 0 := by
    rcases hi with h | h
    · simp [wave, h]
    · simp [wave, h, div_mul_cancel₀ _ (hL i).ne']
  unfold mode
  fin_cases i
  · rw [show wave (L 0) (x 0) = 0 from hw, zero_mul, zero_mul]
  · rw [show wave (L 1) (x 1) = 0 from hw, mul_zero, zero_mul]
  · rw [show wave (L 2) (x 2) = 0 from hw, mul_zero]

theorem mode_deriv (L : Coord) (x : Space) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => mode L (x + t • EuclideanSpace.single i 1))
      (modeGrad L x i) 0 := by
  let e : Space := EuclideanSpace.single i 1
  have hw (j : Fin 3) : HasDerivAt (fun t : ℝ => wave (L j) ((x + t • e) j))
      (waveD (L j) (x j) * e j) 0 := by
    have ht := (((hasDerivAt_id' (0 : ℝ)).mul_const (e j)).const_add (x j)).const_mul (π/L j)
    convert ht.sin using 1
    · rfl
    · simp [waveD]
      ring
  have h := ((hw 0).fun_mul (hw 1)).fun_mul (hw 2)
  unfold mode
  convert h using 1
  fin_cases i <;> simp [e, modeGrad]

/-! Exact finite rotations in the xz plane. The second frame axis is fixed.
In this family the saddle-splay vanishes pointwise, and the equality of
the splay and bend moduli removes all angle dependence from the elasticity. -/

theorem tilt_lab (a t : ℝ) (g : Coord) (i j : Fin 3) :
    (rotation a).lab (tiltJet a t g) i j =
      ![Real.cos a, 0, -Real.sin a] i * (t * g j) := by
  have h := Real.sin_sq_add_cos_sq a
  have hc (k : Fin 3) := congrArg (fun z => z * Real.cos a * (t * g k)) h
  have hs (k : Fin 3) := congrArg (fun z => z * Real.sin a * (t * g k)) h
  fin_cases i <;> fin_cases j <;>
    simp [Frame.lab, rotation, tiltJet, Jet.matrix, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    linarith only [hc 0, hc 2, hs 0, hs 2]

theorem tilt_energy (a t M : ℝ) (g : Coord) :
    (tiltJet a t g).energy M 1 M 1 = t^2/2 * quadratic M g := by
  have h := congrArg (fun z => z * M * t^2 * (g 0 ^ 2 + g 2 ^ 2)) (Real.sin_sq_add_cos_sq a)
  simp only [tiltJet, Jet.energy, Jet.det, quadratic]
  linarith only [h]

theorem trial_n (L : Coord) (t : ℝ) (x : Space) :
    (trial L t).n x = ![Real.sin (t * mode L x), 0, Real.cos (t * mode L x)] := by
  funext i
  fin_cases i <;> rfl

theorem trial_grad (L : Coord) (t : ℝ) (x : Space) (i j : Fin 3) :
    (trial L t).G x i j =
      ![Real.cos (t * mode L x), 0, -Real.sin (t * mode L x)] i * (t * modeGrad L x j) :=
  tilt_lab _ _ _ i j

theorem trial_anchored {L : Coord} (hL : ∀ i, 0 < L i) (t : ℝ) :
    Anchored (region L) (trial L t) := by
  intro i
  apply dirichlet_of_smooth hL
  · have hm := mode_contDiff L
    fin_cases i <;> simp [trial_n] <;> fun_prop
  · intro x j hj
    change (trial L t).n x i = axial 1 i
    rw [trial_n, mode_faces hL x j hj]
    fin_cases i <;> simp [axial]
  intro x j
  have h := (mode_deriv L x j).const_mul t
  rw [trial_grad]
  unfold HasLineDerivAt
  simp only [trial_n]
  fin_cases i
  · simpa using h.sin
  · simp
    exact hasDerivAt_const _ _
  · simpa using h.cos

theorem trial_zero (L : Coord) : trial L 0 = vertical := by
  have he : rotation 0 = vertical.frame 0 := by
    unfold rotation vertical
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  simp only [trial, zero_mul, he, tiltJet, neg_zero]
  rfl

/-- The tangent at the uniform state is precisely the pure x-tilt mode. -/
theorem trial_tangent (L : Coord) (x : Space) (i : Fin 3) :
    HasDerivAt (fun t => (trial L t).n x i) (![mode L x, 0, 0] i) 0 := by
  have hd := (hasDerivAt_id' (0 : ℝ)).mul_const (mode L x)
  simp only [trial_n]
  fin_cases i
  · simpa using hd.sin
  · exact hasDerivAt_const _ _
  · simpa using hd.cos

theorem trial_H1 {D : Body} (hv : vertical.H1 D) {L : Coord}
    (hr : D.region = region L) (hL : ∀ i, 0 < L i) (t : ℝ) :
    (trial L t).H1 D ∧ (trial L t).strong D := by
  have hs : (trial L t).strong D := Eventually.of_forall fun _ => rfl
  exact ⟨(anchored_iff hv hs).mp (hr.symm ▸ trial_anchored hL t), hs⟩

theorem trial_elastic {L : Coord} (hL : ∀ i, 0 < L i) (M t : ℝ) :
    elastic (region L) (trial L t) M = t^2 / 2 * (quotient L M * modeMass L) := by
  unfold elastic
  simp only [trial, tilt_energy, integral_const_mul, quadratic_int hL]

theorem path_eq {L : Coord} (hL : ∀ i, 0 < L i) (M h t : ℝ) :
    path L M h t = t^2 / 2 * (quotient L M * modeMass L) -
      h/2 * (∫ x in region L, Real.sin (t * mode L x) ^ 2) := by
  simp only [path, energy, trial_elastic hL, mass, trial_n, Matrix.cons_val_zero]

theorem differentiate (L : Coord) (F D : ℝ → Space → ℝ) (b : Space → ℝ)
    (hF : ∀ t, Continuous (F t)) (hD : ∀ t, Continuous (D t)) (hb : Continuous b)
    (hd : ∀ x t, HasDerivAt (fun u => F u x) (D t x) t)
    (hle : ∀ x t, |D t x| ≤ b x) (t : ℝ) :
    HasDerivAt (fun u => ∫ x in region L, F u x) (∫ x in region L, D t x) t := by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (univ_mem : univ ∈ 𝓝 t) (Eventually.of_forall fun u => (hF u).aestronglyMeasurable)
    (continuous_int (hF t) L) (hD t).aestronglyMeasurable
    (Eventually.of_forall fun x u _ => by rw [Real.norm_eq_abs]; exact hle x u)
    (continuous_int hb L) (Eventually.of_forall fun x u _ => hd x u)).2

def moment (L : Coord) (t : ℝ) :=
  ∫ x in region L, Real.sin (2 * (t * mode L x)) * mode L x

theorem mass_deriv (L : Coord) (t : ℝ) :
    HasDerivAt (fun u => ∫ x in region L, Real.sin (u * mode L x) ^ 2) (moment L t) t := by
  have hc := (mode_contDiff L).continuous
  refine differentiate L (fun u x => Real.sin (u * mode L x) ^ 2)
    (fun u x => Real.sin (2 * (u * mode L x)) * mode L x) (fun x => |mode L x|)
    (by intro; fun_prop) (by intro; fun_prop) hc.abs ?_ ?_ t
  · intro x u
    convert (((hasDerivAt_id' u).mul_const (mode L x)).sin.fun_pow 2) using 1
    simp [Real.sin_two_mul]
    ring
  · intro x u
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)

theorem moment_deriv {L : Coord} (hL : ∀ i, 0 < L i) :
    HasDerivAt (moment L) (2 * modeMass L) 0 := by
  have hc := (mode_contDiff L).continuous
  have hd := differentiate L (fun u x => Real.sin (2 * (u * mode L x)) * mode L x)
    (fun u x => Real.cos (2 * (u * mode L x)) * (2 * mode L x ^ 2))
    (fun x => 2 * mode L x ^ 2)
    (by intro; fun_prop) (by intro; fun_prop) (by fun_prop)
    (by
      intro x u
      convert ((((hasDerivAt_id' u).mul_const (mode L x)).const_mul 2).sin.mul_const
        (mode L x)) using 1
      ring)
    (by
      intro x u
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * mode L x ^ 2)]
      exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)) 0
  unfold moment
  simpa only [zero_mul, mul_zero, Real.cos_zero, one_mul,
    integral_const_mul, mode_int hL] using hd

theorem path_deriv {L : Coord} (hL : ∀ i, 0 < L i) (M h t : ℝ) :
    HasDerivAt (path L M h)
      (t * (quotient L M * modeMass L) - h/2 * moment L t) t := by
  rw [funext (path_eq hL M h)]
  convert ((((hasDerivAt_pow 2 t).div_const 2).mul_const
    (quotient L M * modeMass L)).sub ((mass_deriv L t).const_mul (h/2))) using 1
  norm_num

/-- First and second derivatives of the nonlinear energy along the trial family. -/
theorem second_variation {L : Coord} (hL : ∀ i, 0 < L i) (M h : ℝ) :
    deriv (path L M h) 0 = 0 ∧
    deriv (deriv (path L M h)) 0 = (quotient L M - h) * modeMass L := by
  constructor
  · rw [(path_deriv hL M h 0).deriv]
    simp [moment]
  · rw [show deriv (path L M h) = _ from funext (fun t => (path_deriv hL M h t).deriv)]
    have hd := ((hasDerivAt_id' (0 : ℝ)).mul_const (quotient L M * modeMass L)).sub
      ((moment_deriv hL).const_mul (h/2))
    exact hd.deriv.trans (by ring)

theorem negative_second_variation {L : Coord} (hL : ∀ i, 0 < L i) {M h : ℝ}
    (hh : quotient L M < h) : deriv (deriv (path L M h)) 0 < 0 := by
  rw [(second_variation hL M h).2]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hh)
    (div_pos (mul_pos (mul_pos (hL 0) (hL 1)) (hL 2)) (by norm_num))

theorem lowers_energy {L : Coord} (hL : ∀ i, 0 < L i) {M h : ℝ}
    (hh : quotient L M < h) : ∀ᶠ t in 𝓝[>] (0 : ℝ), path L M h t < 0 := by
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg
    (negative_second_variation hL hh) (second_variation hL M h).1
  have hn := deriv_neg_right_of_sign_deriv (nhdsWithin_le_nhds hsign)
  obtain ⟨δ, hδ, hneg⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hn
  have hd : Differentiable ℝ (path L M h) := fun t => (path_deriv hL M h t).differentiableAt
  apply (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr
  refine ⟨δ,hδ,?_⟩
  intro t ht
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope (path L M h) ht.1 hd.continuous.continuousOn
    hd.differentiableOn
  have hu' := hneg (show u ∈ Ioo 0 δ from ⟨hu.1, hu.2.trans ht.2⟩)
  have h0 : path L M h 0 = 0 := by simp [path_eq hL]
  rw [he, h0, sub_zero, sub_zero] at hu'
  simpa using (div_lt_iff₀ ht.1).mp hu'

theorem unstable {L : Coord} (hL : ∀ i, 0 < L i) {M h : ℝ}
    (hh : quotient L M < h) : ¬ Stable (region L) M h := by
  intro hs
  obtain ⟨t,ht⟩ := (lowers_energy hL hh).exists
  have hle := hs _ (trial_anchored hL t)
  rw [vertical_energy] at hle
  exact ht.not_ge hle

theorem box_threshold {L : Coord} (hL : ∀ i, 0 < L i) (M : ℝ) :
    threshold (region L) M ≤ ENNReal.ofReal (quotient L M) := by
  apply iSup_le
  intro h
  apply iSup_le
  intro _
  apply iSup_le
  intro hs
  exact ENNReal.ofReal_le_ofReal (le_of_not_gt fun hh => unstable hL hh hs)

/-! Finiteness. A test on a small cube inside the ball can be continued
by the uniform state at no additional cost. -/

theorem extend_to_ball {U : Set Space} (hm : MeasurableSet U) (hu : U ⊆ ball)
    (hd : Anchored U d) : ∃ e, Anchored ball e ∧ ∀ M h, energy ball M h e = energy U M h d := by
  classical
  let e : Director :=
    ⟨fun x => if x ∈ U then d.frame x else vertical.frame x,
     fun x => if x ∈ U then d.jet x else vertical.jet x, fun _ => axial 1⟩
  have hn (x : Space) : e.n x = if x ∈ U then d.n x else axial 1 := by
    conv_rhs => rw [← vertical_n x]
    by_cases hx : x ∈ U <;> simp [e, Director.n, hx]
  have hg (x : Space) : e.G x = if x ∈ U then d.G x else 0 := by
    conv_rhs => rw [← vertical_G x]
    by_cases hx : x ∈ U <;> simp [e, Director.G, hx]
  have hpt {f : Space → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
      MemLp (U.indicator f) 2 (volume.restrict ball) :=
    ((memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr hf).mono_measure
      Measure.restrict_le_self
  have heq {f g : Space → ℝ} (he : ∀ x, f x = U.indicator g x) :
      (∫ x in ball, f x) = ∫ x in U, g x := by
    rw [funext he, setIntegral_indicator hm, inter_eq_right.mpr hu]
  refine ⟨e, fun i => ?_, fun M h => ?_⟩
  · refine ⟨?_, fun j => ?_, ?_⟩
    · let : IsFiniteMeasure (volume.restrict ball) :=
        isFiniteMeasure_restrict.mpr measure_ball_ne_top
      have h0 : MemLp (fun _ : Space => axial 1 i) 2 (volume.restrict ball) := memLp_const _
      apply ((hpt (hd i).1).add (h0.indicator hm.compl.nullMeasurableSet)).ae_eq
      filter_upwards with x
      by_cases hx : x ∈ U <;> simp [hn, hx]
    · apply (hpt ((hd i).2.1 j)).ae_eq
      filter_upwards with x
      by_cases hx : x ∈ U <;> simp [hg, hx]
    · intro ψ hψ hk j
      refine Eq.trans (heq ?_) ((hd i).2.2 ψ hψ hk j)
      intro x
      by_cases hx : x ∈ U <;> simp [hn, hg, hx]
  · unfold energy elastic mass
    congr 1
    · apply heq
      intro x
      by_cases hx : x ∈ U <;> simp [e, hx, vertical, Jet.energy, Jet.det]
    · congr 1
      apply heq
      intro x
      by_cases hx : x ∈ U <;> simp [hn, hx, axial]

theorem ball_threshold_finite (M : ℝ) : threshold ball M < ⊤ := by
  let L : Coord := fun _ => 1/2
  have hp : ∀ i, 0 < L i := fun _ => by norm_num [L]
  have hm : MeasurableSet (region L) :=
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)).preimage chart.continuous.measurable
  have hu : region L ⊆ ball := by
    intro x hx
    have hb (i : Fin 3) : x i ^ 2 ≤ (1/2 : ℝ) ^ 2 := by
      have hi : x i ∈ Ioo (0 : ℝ) (1/2) := hx i (mem_univ i)
      exact pow_le_pow_left₀ hi.1.le hi.2.le _
    have hsq : ‖x‖^2 < 1 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, Fin.sum_univ_succ]
      linarith only [hb 0, hb 1, hb 2]
    rw [ball, Metric.mem_ball, dist_zero_right]
    nlinarith
  have hmono : threshold ball M ≤ threshold (region L) M := by
    refine iSup_le fun h => iSup_le fun hh => iSup_le fun hs =>
      le_iSup_of_le h (le_iSup_of_le hh (le_iSup_of_le ?_ le_rfl))
    intro d hd
    obtain ⟨e,he,heq⟩ := extend_to_ball hm hu hd
    have hc := hs e he
    rwa [vertical_energy, heq, ← vertical_energy (region L) M h] at hc
  exact lt_of_le_of_lt (hmono.trans (box_threshold hp M)) ENNReal.ofReal_lt_top

/-! Equal volumes and comparison of the physical thresholds. -/

def sides (v r : ℝ) : Coord := ![r*v, v / r^2, r*v]

theorem sides_pos {v r : ℝ} (hv : 0 < v) (hr : 0 < r) (i : Fin 3) : 0 < sides v r i := by
  fin_cases i <;> simp [sides] <;> positivity

theorem sides_volume {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    volume (region (sides v r)) = ENNReal.ofReal (v^3) := by
  rw [region_volume (sides_pos hv hr)]
  congr 1
  simp [sides]
  field_simp

theorem sides_quotient {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    quotient (sides v r) (r^6) = 3 * π^2 * r^4 / v^2 := by
  simp [quotient, sides]
  field_simp
  ring

theorem sides_scaling {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    sides v r = ![(r^6)^(1/6 : ℝ)*v, (r^6)^(-1/3 : ℝ)*v, (r^6)^(1/6 : ℝ)*v] ∧
    quotient (sides v r) (r^6) = 3 * π^2 * (v^3)^(-2/3 : ℝ) * (r^6)^(2/3 : ℝ) := by
  have h₁ : (r^6)^(1/6 : ℝ) = r := by
    rw [← Real.rpow_natCast_mul hr.le]
    norm_num
  have h₂ : (r^6)^(-1/3 : ℝ) = (r^2)⁻¹ := by
    rw [← Real.rpow_natCast_mul hr.le]
    norm_num
  have h₃ : (v^3)^(-2/3 : ℝ) = (v^2)⁻¹ := by
    rw [← Real.rpow_natCast_mul hv.le]
    norm_num
  have h₄ : (r^6)^(2/3 : ℝ) = r^4 := by
    rw [← Real.rpow_natCast_mul hr.le]
    norm_num
  rw [h₁, h₂, h₃, h₄, sides_quotient hv hr]
  exact ⟨by simp [sides, div_eq_mul_inv, mul_comm], by ring⟩

theorem quotient_lt {v r : ℝ} (hv : 0 < v) (hr : 0 < r)
    (hgap : 30 * π^2 / v^2 < r^2) : quotient (sides v r) (r^6) < r^6/10 := by
  rw [sides_quotient hv hr]
  have h := mul_lt_mul_of_pos_right hgap (show 0 < r^4/10 by positivity)
  convert h using 1 <;> ring

theorem eventually_lt {v : ℝ} (hv : 0 < v) :
    ∀ᶠ r : ℝ in atTop, 1 < r ∧ quotient (sides v r) (r^6) < r^6/10 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop (30*π^2/v^2)] with r h1 h2
  exact ⟨h1, quotient_lt hv (by linarith) (by nlinarith)⟩

theorem quotient_ratio_limit {v : ℝ} (hv : 0 < v) :
    Tendsto (fun r : ℝ => quotient (sides v r) (r^6) / r^6) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => (3 * π^2 / v^2) / r^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [sides_quotient hv hr]
  field_simp

theorem ballScale_pos : 0 < ballScale :=
  Real.rpow_pos_of_pos (ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Space) one_pos).ne' measure_ball_ne_top) _

theorem ballScale_cube : ballScale^3 = volume.real ball := by
  unfold ballScale
  rw [← Real.rpow_mul_natCast measureReal_nonneg]
  norm_num

theorem ballScale_volume : ENNReal.ofReal (ballScale^3) = volume ball := by
  rw [ballScale_cube, Measure.real, ENNReal.ofReal_toReal
    (show volume ball ≠ ⊤ from measure_ball_ne_top)]

/-- A comparison of global nonlinear thresholds. The upper bound on the
box threshold uses an actual negative-energy competitor for every h above
the mode quotient. No equality of the box threshold with that quotient
is required. -/
theorem threshold_comparison
    {v r : ℝ} (hv : 0 < v) (hr : 0 < r)
    (hq : quotient (sides v r) (r^6) < r^6/10) :
    threshold (region (sides v r)) (r^6) < threshold ball (r^6) := by
  exact lt_of_le_of_lt (box_threshold (sides_pos hv hr) _)
    (lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hq, by positivity⟩)
      (ball_threshold (by positivity)))

/-- An applied field strictly inside the gap. -/
theorem separating_field
    {v r χ : ℝ} (hv : 0 < v) (hr : 0 < r) (hχ : 0 < χ)
    (hq : quotient (sides v r) (r^6) < r^6/10) :
    ∃ H : ℝ, 0 < H ∧ quotient (sides v r) (r^6) < χ * H^2 ∧ χ * H^2 < r^6/10 ∧
      Stable ball (r^6) (χ * H^2) ∧
      ¬ Stable (region (sides v r)) (r^6) (χ * H^2) ∧
      deriv (deriv (path (sides v r) (r^6) (χ * H^2))) 0 < 0 := by
  let h := (quotient (sides v r) (r^6) + r^6/10)/2
  have hpos : 0 < h := by unfold h; rw [sides_quotient hv hr]; positivity
  have hlo : quotient (sides v r) (r^6) < h := by unfold h; linarith
  have hhi : h < r^6/10 := by unfold h; linarith
  refine ⟨√(h / χ), by positivity, ?_⟩
  rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hχ.ne']
  exact ⟨hlo,hhi,ball_stable (by positivity) hhi.le,
    unstable (sides_pos hv hr) hlo, negative_second_variation (sides_pos hv hr) hlo⟩

/-- For M = r⁶ the equal-volume box has a strictly lower nonlinear
threshold than the unit ball for all sufficiently large r. -/
theorem remark_one :
    ∀ᶠ r : ℝ in atTop, let L := sides ballScale r
      1 < r ∧ volume (region L) = volume ball ∧
      quotient L (r^6) = 3 * π^2 * r^4 / ballScale^2 ∧
      quotient L (r^6) < r^6/10 ∧
      threshold (region L) (r^6) < threshold ball (r^6) ∧
      (∀ h, h ≤ r^6/10 → Stable ball (r^6) h) ∧
      (∀ h, quotient L (r^6) < h →
        deriv (deriv (path L (r^6) h)) 0 < 0 ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), path L (r^6) h t < 0) ∧
        ¬ Stable (region L) (r^6) h) := by
  filter_upwards [eventually_lt ballScale_pos] with r hr
  have hp : 0 < r := zero_lt_one.trans hr.1
  have hL := sides_pos ballScale_pos hp
  exact ⟨hr.1, (sides_volume ballScale_pos hp).trans ballScale_volume,
    sides_quotient ballScale_pos hp, hr.2,
    threshold_comparison ballScale_pos hp hr.2,
    fun _ hh => ball_stable (by positivity) hh,
    fun _ hh => ⟨negative_second_variation hL hh, lowers_energy hL hh, unstable hL hh⟩⟩

/-- Convert the global threshold for χₐ H² into the critical magnitude of
the applied field. Both thresholds in the comparison are finite. -/
theorem critical_field_iff {M χ : ℝ} (hM : 1 ≤ M) (hχ : 0 < χ)
    (hf : threshold Ω M < ⊤) (H : ℝ) :
    Stable Ω M (χ * H^2) ↔ |H| ≤ √((threshold Ω M).toReal / χ) := by
  rw [stable_iff_threshold hM (by positivity), ENNReal.ofReal_le_iff_le_toReal hf.ne,
    ← sq_le_sq₀ (abs_nonneg H) (Real.sqrt_nonneg _), sq_abs,
    Real.sq_sqrt (by positivity), le_div_iff₀ hχ, mul_comm χ]

/-- Even in terms of H itself the two global stability intervals are
strictly ordered, for every positive susceptibility anisotropy. -/
theorem critical_fields {χ : ℝ} (hχ : 0 < χ) :
    ∀ᶠ r : ℝ in atTop, let L := sides ballScale r
      ∃ Hb Hs : ℝ, 0 ≤ Hs ∧ Hs < Hb ∧
        (∀ H, Stable ball (r^6) (χ * H^2) ↔ |H| ≤ Hb) ∧
        (∀ H, Stable (region L) (r^6) (χ * H^2) ↔ |H| ≤ Hs) := by
  filter_upwards [eventually_lt ballScale_pos] with r hr
  have hp := zero_lt_one.trans hr.1
  have hM : 1 ≤ r^6 := one_le_pow₀ hr.1.le
  have he := threshold_comparison ballScale_pos hp hr.2
  have hb := ball_threshold_finite (r^6)
  have hs := he.trans hb
  refine ⟨_, _, Real.sqrt_nonneg _, ?_, critical_field_iff hM hχ hb, critical_field_iff hM hχ hs⟩
  exact Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_right ((ENNReal.toReal_lt_toReal hs.ne hb.ne).mpr he) hχ)

/-- The two finite nonlinear thresholds bracket a nonempty gap for
every sufficiently large M. The Rayleigh level is only an upper bound
for the box, and every field above it has a negative second variation. -/
theorem remark_one_M :
    ∀ᶠ M : ℝ in atTop, let L := lengths M
      1 < M ∧ volume (region L) = volume ball ∧
      quotient L M = level M ∧
      (threshold (region L) M).toReal ≤ level M ∧ level M < M/10 ∧
      M/10 ≤ (threshold ball M).toReal ∧
      (∀ h, level M < h → deriv (deriv (path L M h)) 0 < 0 ∧ ¬ Stable (region L) M h) := by
  have ht := tendsto_rpow_atTop (show (0 : ℝ) < 1/6 by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ), ht.eventually (eventually_lt ballScale_pos)]
    with M hM hr
  let r := M^(1/6 : ℝ)
  have hp : 0 < r := zero_lt_one.trans hr.1
  have h0 : 0 < M := zero_lt_one.trans hM
  have hpow : r^6 = M := by
    unfold r
    rw [← Real.rpow_mul_natCast h0.le]
    norm_num
  obtain ⟨he,hq⟩ := sides_scaling ballScale_pos hp
  rw [hpow] at he
  change sides ballScale r = lengths M at he
  rw [he, hpow, ballScale_cube] at hq
  change quotient (lengths M) M = level M at hq
  have hgap : quotient (sides ballScale r) (r^6) < r^6/10 := hr.2
  rw [he, hpow, hq] at hgap
  have hL : ∀ i, 0 < lengths M i := he ▸ sides_pos ballScale_pos hp
  have hl : 0 ≤ level M := by unfold level; positivity
  refine ⟨hM, ?_, hq, ?_, hgap, ?_, fun h hh => ?_⟩
  · rw [← he, sides_volume ballScale_pos hp, ballScale_volume]
  · exact ENNReal.toReal_le_of_le_ofReal hl (hq ▸ box_threshold hL M)
  · exact (ENNReal.ofReal_le_iff_le_toReal (ball_threshold_finite M).ne).mp (ball_threshold h0.le)
  · have hlt := hq.trans_lt hh
    exact ⟨negative_second_variation hL hlt, unstable hL hlt⟩

end Nematic.Box
