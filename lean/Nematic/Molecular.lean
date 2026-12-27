-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Decay

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology
namespace Nematic
namespace Molecular
open Decay

variable {B : Body} {d : Director} {s : Slice} {p : Parameters}

theorem ae_closure (B : Body) : ∀ᵐ x ∂B.μ, x ∈ closure B.region :=
  ae_restrict_of_ae_restrict_of_subset subset_closure (ae_restrict_mem isClosed_closure.measurableSet)

/-- Derivative of the Euclidean pairing in a fixed laboratory direction. -/
theorem diff_dot {v w : Space → Coord} {x : Space}
    (hv : ∀ i, DifferentiableAt ℝ (fun y => v y i) x)
    (hw : ∀ i, DifferentiableAt ℝ (fun y => w y i) x) (j : Fin 3) :
    diff (fun y => ∑ i, v y i * w y i) j x =
      (∑ i, v x i * gradient w x i j) + ∑ i, w x i * gradient v x i j := by
  unfold diff
  rw [fderiv_fun_sum (A := fun i y => v y i * w y i) (fun i _ => (hv i).mul (hw i)),
    _root_.sum_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_mul (hv i) (hw i)]
  rfl

theorem tangent {x : Space} (hd : ∀ i, DifferentiableAt ℝ (fun y => d.n y i) x)
    (j : Fin 3) : ∑ i, d.n x i * gradient d.n x i j = 0 := by
  have hu : (fun y => ∑ i, d.n y i * d.n y i) = fun _ => (1 : ℝ) := by
    funext y
    simpa [Director.n, Fin.sum_univ_succ, pow_two, add_assoc] using (d.frame y).unit
  have ht := diff_dot (v := d.n) (w := d.n) hd hd j
  rw [hu, show diff (fun _ => 1) j x = 0 by simp [diff]] at ht
  linarith only [ht]

/-- Differentiate n · ∂ⱼn = 0 at a point of the closure. The director
extension is sphere-valued and C² in a neighborhood of this point. -/
theorem normal_second (hd : C2 B d.n) {x : Space} (hx : x ∈ closure B.region) (j : Fin 3) :
    ∑ i, d.n x i * diff (fun y => gradient d.n y i j) j x =
      -(∑ i, (gradient d.n x i j)^2) := by
  have hn : ∀ᶠ y in 𝓝 x, ∀ i, DifferentiableAt ℝ (fun z => d.n z i) y := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [(hd.component i x hx).eventually (by simp)] with y hy
    exact hy.differentiableAt_one
  have hz : (fun y => ∑ i, d.n y i * gradient d.n y i j) =ᶠ[𝓝 x] fun _ => 0 :=
    hn.mono fun _ hy => tangent (d := d) hy j
  have hh := diff_dot (v := d.n) (w := fun y i => gradient d.n y i j) hn.self_of_nhds
    (fun i => (hd.derivative i j x hx).differentiableAt_one) j
  have he : diff (fun y => ∑ i, d.n y i * gradient d.n y i j) j x = 0 := by
    unfold diff
    rw [hz.fderiv_eq]
    simp
  rw [he] at hh
  apply eq_neg_of_add_eq_zero_left
  simp only [pow_two]
  exact hh.symm

/-- The normal component of the Laplacian is fixed by the unit constraint. -/
theorem normal_laplacian (hd : C2 B d.n) {x : Space} (hx : x ∈ closure B.region) :
    ∑ i, d.n x i * laplacian d.n x i = -frob (gradient d.n x) := by
  simp only [laplacian, Finset.mul_sum, frob]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => (gradient d.n x i j)^2),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => normal_second hd hx j

theorem elastic_eq (hj : ∀ᵐ x ∂B.μ, gradient d.n x = d.G x) (K : ℝ) :
    d.elastic B K K K K = dirichlet B K d.n := by
  unfold Director.elastic dirichlet
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hj] with x hx
  rw [Jet.equal_energy, hx, Director.G, Frame.lab_grad]

def pairing (v n : Space → Coord) (x : Space) :=
  ∑ i, ∑ j, gradient v x i j * gradient n x i j

variable {n v : Space → Coord}

theorem grad_perturb (hn : SmoothTest B n) (hv : SmoothTest B v) (t : ℝ)
    {x : Space} (hx : x ∈ closure B.region) (i j : Fin 3) :
    gradient (perturb n v t) x i j = gradient n x i j + t * gradient v x i j := by
  have h₁ := (hn i x hx).differentiableAt_one
  have h₂ := (hv i x hx).differentiableAt_one
  change fderiv ℝ (fun y => n y i + t * v y i) x (basis j) = _
  rw [fderiv_fun_add h₁ (h₂.const_mul t), fderiv_const_mul h₂]
  rfl

theorem frob_perturb (hn : SmoothTest B n) (hv : SmoothTest B v) (t : ℝ)
    {x : Space} (hx : x ∈ closure B.region) :
    frob (gradient (perturb n v t) x) =
      frob (gradient n x) + 2*t * pairing v n x + t^2 * frob (gradient v x) := by
  simp only [frob, pairing, grad_perturb hn hv t hx, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem SmoothTest.grad_cont (hv : SmoothTest B v) (i j : Fin 3) :
    ContinuousOn (fun x => gradient v x i j) (closure B.region) :=
  (hv i).derivative j

theorem SmoothTest.frob_integrable (hv : SmoothTest B v) (hb : Bornology.IsBounded B.region) :
    Integrable (fun x => frob (gradient v x)) B.μ :=
  volume_integrable hb (Slice.Regular.frob_cont hv.grad_cont)

theorem dirichlet_perturb (hb : Bornology.IsBounded B.region) (hn : SmoothTest B n)
    (hv : SmoothTest B v) (K t : ℝ) :
    dirichlet B K (perturb n v t) = dirichlet B K n +
      t * (K * ∫ x, pairing v n x ∂B.μ) + t^2 * dirichlet B K v := by
  have hi : Integrable (pairing v n) B.μ :=
    volume_integrable hb (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hv.grad_cont i j).mul (hn.grad_cont i j))
  have he : (∫ x, frob (gradient (perturb n v t) x) ∂B.μ) =
      ∫ x, frob (gradient n x) + 2*t * pairing v n x + t^2 * frob (gradient v x) ∂B.μ :=
    integral_congr_ae ((ae_closure B).mono fun _ hx => frob_perturb hn hv t hx)
  unfold dirichlet
  have hi' : Integrable (fun x => frob (gradient n x) + 2*t * pairing v n x) B.μ :=
    (hn.frob_integrable hb).add (hi.const_mul _)
  rw [he, integral_add hi'
    ((hv.frob_integrable hb).const_mul _),
    integral_add (hn.frob_integrable hb) (hi.const_mul _), integral_const_mul, integral_const_mul]
  ring

/-- The first variation, obtained by an exact quadratic expansion of the
integral. No interchange of differentiation and integration is required. -/
theorem first_variation (hb : Bornology.IsBounded B.region) (hn : SmoothTest B n)
    (hv : SmoothTest B v) (K : ℝ) :
    HasDerivAt (fun t => dirichlet B K (perturb n v t))
      (K * ∫ x, pairing v n x ∂B.μ) 0 := by
  simp_rw [dirichlet_perturb hb hn hv]
  have ht := hasDerivAt_id' (0 : ℝ)
  simpa using! ((ht.mul_const (K * ∫ x, pairing v n x ∂B.μ)).const_add
    (dirichlet B K n)).add ((ht.pow 2).mul_const (dirichlet B K v))

/-- Green's identity for the derivative of the Dirichlet integral. -/
theorem pairing_integral (hb : Bornology.IsBounded B.region) (green : Green B)
    (hn : C2 B n) (hv : SmoothTest B v) (hz : ∀ᵐ x ∂B.σ, v x = 0) :
    (∫ x, pairing v n x ∂B.μ) = -(∫ x, ∑ i, v x i * laplacian n x i ∂B.μ) := by
  have ha (i j : Fin 3) := (hv.grad_cont i j).mul (hn.derivative i j).cont
  have hb' (i j : Fin 3) := (hv i).cont.mul ((hn.derivative i j).derivative j)
  simp only [pairing, laplacian, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
    · have hw : ∀ᵐ x ∂B.σ, v x i = 0 := hz.mono fun x hx => by simp [hx]
      exact Finset.sum_congr rfl fun j _ =>
        green.zero_wall (hv i) hw (hn.derivative i j) j
    · exact fun j _ => volume_integrable hb (hb' i j)
    · exact fun j _ => volume_integrable hb (ha i j)
  · exact fun i _ => volume_integrable hb (continuousOn_finsetSum _ fun j _ => hb' i j)
  · exact fun i _ => volume_integrable hb (continuousOn_finsetSum _ fun j _ => ha i j)

/-- A representative of the ambient functional derivative. This definition
only uses the energy, its derivatives in fixed-wall directions and the
volume pairing. In particular it does not mention second derivatives. -/
structure IsGradient (B : Body) (K : ℝ) (n g : Space → Coord) : Prop where
  integrable : ∀ i, Integrable (fun x => g x i) B.μ
  variation : ∀ v, SmoothTest B v → (∀ᵐ x ∂B.σ, v x = 0) →
    HasDerivAt (fun t => dirichlet B K (perturb n v t))
      (∫ x, ∑ i, v x i * g x i ∂B.μ) 0

/-- The ambient gradient exists, with the sign fixed by integration by parts. -/
theorem laplacian_isGradient (hb : Bornology.IsBounded B.region) (green : Green B)
    (hn : C2 B n) (K : ℝ) :
    IsGradient B K n (fun x i => -K * laplacian n x i) := by
  constructor
  · intro i
    exact volume_integrable hb (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ =>
      (hn.derivative i j).derivative j))
  · intro v hv hz
    have he := first_variation hb hn.component hv K
    rw [pairing_integral hb green hn hv hz, mul_neg, ← neg_mul, ← integral_const_mul] at he
    have hmul (x : Space) :
        -K * (∑ i, v x i * laplacian n x i) = ∑ i, v x i * (-K * laplacian n x i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    simp_rw [hmul] at he
    exact he

variable {K : ℝ} {g g' : Space → Coord}

/-- Scalar interior tests suffice for uniqueness. The only facts used here
about the wall are openness of the region and that the surface measure
is carried outside the interior. -/
theorem IsGradient.unique (hg : IsGradient B K n g) (hg' : IsGradient B K n g')
    (ho : IsOpen B.region) (hσ : ∀ᵐ x ∂B.σ, x ∉ B.region) :
    g =ᵐ[B.μ] g' := by
  let : IsLocallyFiniteMeasure B.μ := by unfold Body.μ; infer_instance
  have he (i : Fin 3) : ∀ᵐ x ∂B.μ, x ∈ B.region → g x i - g' x i = 0 := by
    refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((hg.integrable i).sub (hg'.integrable i)).locallyIntegrable.locallyIntegrableOn _) ?_
    intro φ hs hc hu
    let w : Space → Coord := fun x k => if k = i then φ x else 0
    have hw : SmoothTest B w := by
      intro k x _
      by_cases hk : k = i
      · simp only [w, hk, ite_true]
        exact hs.contDiffAt.of_le (by simp)
      · simp only [w, hk, ite_false]
        exact contDiffAt_const
    have hz : ∀ᵐ x ∂B.σ, w x = 0 := by
      filter_upwards [hσ] with x hx
      have hφ : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hh => hx (hu hh))
      funext k
      simp [w, hφ]
    have hm := (hg.variation w hw hz).unique (hg'.variation w hw hz)
    have h1 : Integrable (fun x => φ x * g x i) B.μ :=
      (hg.integrable i).locallyIntegrable.integrable_smul_left_of_hasCompactSupport hs.continuous hc
    have h2 : Integrable (fun x => φ x * g' x i) B.μ :=
      (hg'.integrable i).locallyIntegrable.integrable_smul_left_of_hasCompactSupport hs.continuous hc
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub h1 h2]
    exact sub_eq_zero.mpr (by simpa [w, ite_mul] using hm)
  filter_upwards [ae_all_iff.mpr he, ae_restrict_mem ho.measurableSet] with x hx hx'
  exact funext fun i => sub_eq_zero.mp (hx i hx')

/-- The negative projected derivative, in laboratory coordinates. -/
theorem negative_projection (hd : C2 B d.n) {x : Space} (hx : x ∈ closure B.region)
    (K : ℝ) (i : Fin 3) :
    -project (d.n x) (fun j => -K * laplacian d.n x j) i =
      K * (laplacian d.n x i + frob (gradient d.n x) * d.n x i) := by
  unfold project
  simp_rw [mul_left_comm (d.n x _) (-K), ← Finset.mul_sum, normal_laplacian hd hx]
  ring

/-- Identify the molecular field for any integrable representative of
the functional derivative, using the actual jet of the director. -/
theorem IsGradient.molecular (hg : IsGradient B K d.n g)
    (hb : Bornology.IsBounded B.region) (ho : IsOpen B.region)
    (hσ : ∀ᵐ x ∂B.σ, x ∉ B.region) (green : Green B) (hd : C2 B d.n)
    (hj : ∀ᵐ x ∂B.μ, gradient d.n x = d.G x) :
    ∀ᵐ x ∂B.μ, ∀ i, -project (d.n x) (g x) i =
      K * (laplacian d.n x i + (d.jet x).grad * d.n x i) := by
  have he := hg.unique (laplacian_isGradient hb green hd K) ho hσ
  filter_upwards [he, hj, ae_closure B] with x hx hjet hcl i
  rw [hx, negative_projection hd hcl, hjet, Director.G, Frame.lab_grad]

/-- Projecting Dn removes exactly the longitudinal entry of the rate
matrix in the director frame. -/
theorem project_Dn (r : Rate) (e : Frame) (i : Fin 3) :
    project e.axis ((r.lab e).mulVec e.axis) i = r.x * e.O i 0 + r.y * e.O i 1 := by
  have ha : e.axis = e.O.mulVec (axial 1) := by
    funext k
    simp [Frame.axis, axial, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hv : (r.lab e).mulVec e.axis = e.O.mulVec (r.matrix.mulVec (axial 1)) := by
    rw [ha, Rate.lab, Matrix.mulVec_mulVec, Matrix.mul_assoc, e.ortho, mul_one,
      Matrix.mulVec_mulVec]
  have hl : ∑ j, e.axis j * (r.lab e).mulVec e.axis j = r.d := by
    rw [← r.longitudinal e]
    simp only [Rate.contract, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [project, hl, hv]
  simp [Matrix.mulVec, dotProduct, Rate.matrix, axial, Frame.axis, Fin.sum_univ_succ]
  ring

variable {F : Flow} {t : ℝ}

/-- Reconstruct the two adapted components from the PDE kinematics.
In particular the transport and vorticity terms use the same velocity. -/
theorem corotational_eq (hc : Corotation F B t)
    (hj : ∀ᵐ x ∂B.μ, gradient (F t).d.n x = (F t).d.G x) :
    ∀ᵐ x ∂B.μ, ∀ i, corotational F t x i =
      ((F t).r x).N₁ * ((F t).d.frame x).O i 0 +
      ((F t).r x).N₂ * ((F t).d.frame x).O i 1 := by
  filter_upwards [hc, hj] with x hx hjet i
  unfold corotational
  dsimp only
  rw [(hx i).deriv, hjet]
  ring

theorem leslie_eq_field (hc : Corotation F B t)
    (hj : ∀ᵐ x ∂B.μ, gradient (F t).d.n x = (F t).d.G x)
    (hs : ∀ᵐ x ∂B.μ, ((F t).r x).lab ((F t).d.frame x) = symmPart (gradient (F t).u x))
    (p : Parameters) :
    ∀ᵐ x ∂B.μ, ∀ i, leslie (F t) p (corotational F t) x i =
      ((F t).r x).field ((F t).d.frame x) p i := by
  filter_upwards [corotational_eq hc hj, hs] with x hn hstrain i
  rw [leslie, hn, Slice.strain, ← hstrain, Director.n, project_Dn]
  unfold Rate.field Rate.h₁ Rate.h₂
  ring

theorem isElasticGradient_iff (hj : ∀ᵐ x ∂B.μ, gradient d.n x = d.G x) :
    IsElasticGradient B K d g ↔ IsGradient B K d.n g := by
  have hzero (v : Space → Coord) : perturb d.n v 0 = d.n := by
    funext x i
    simp [perturb]
  constructor
  · rintro ⟨hi, hv⟩
    refine ⟨hi, fun v hs hz => ?_⟩
    simpa only [hasDerivAt_iff_tendsto_slope_zero, zero_add, hzero, elastic_eq hj,
      smul_eq_mul, div_eq_inv_mul] using hv v hs hz
  · intro hg
    refine ⟨hg.integrable, fun v hs hz => ?_⟩
    simpa only [hasDerivAt_iff_tendsto_slope_zero, zero_add, hzero, elastic_eq hj,
      smul_eq_mul, div_eq_inv_mul] using hg.variation v hs hz

/-- Existence of the functional derivative of the actual equal-constant
energy, independently of any constitutive or evolution equation. -/
theorem elasticGradient (hb : Bornology.IsBounded B.region) (green : Green B)
    (hd : C2 B d.n) (hj : ∀ᵐ x ∂B.μ, gradient d.n x = d.G x) (K : ℝ) :
    IsElasticGradient B K d (fun x i => -K * laplacian d.n x i) :=
  (isElasticGradient_iff hj).mpr (laplacian_isGradient hb green hd K)

/-- Step 4.3. With the kinematics fixed, the printed equation is
equivalent to exactly the molecular clause of Decay.Slice.Equations. -/
theorem printed_iff_molecular (hb : Bornology.IsBounded B.region) (ho : IsOpen B.region)
    (hσ : ∀ᵐ x ∂B.σ, x ∉ B.region) (green : Green B)
    (hd : C2 B (F t).d.n) (hc : Corotation F B t)
    (hj : ∀ᵐ x ∂B.μ, gradient (F t).d.n x = (F t).d.G x)
    (hs : ∀ᵐ x ∂B.μ, ((F t).r x).lab ((F t).d.frame x) = symmPart (gradient (F t).u x)) :
    Printed F B p t ↔
      ∀ᵐ x ∂B.μ, ∀ i, ((F t).r x).field ((F t).d.frame x) p i =
        p.K * (laplacian (F t).d.n x i + ((F t).d.jet x).grad * (F t).d.n x i) := by
  have he := leslie_eq_field hc hj hs p
  constructor
  · rintro ⟨g, hg, hl⟩
    have hm := ((isElasticGradient_iff hj).mp hg).molecular hb ho hσ green hd hj
    filter_upwards [he, hl, hm] with x hx hy hz i
    exact (hx i).symm.trans ((hy i).trans (hz i))
  · intro hm
    refine ⟨_, elasticGradient hb green hd hj p.K, ?_⟩
    filter_upwards [he, hm, hj, ae_closure B] with x hx hy hjet hcl i
    rw [negative_projection hd hcl, hjet, Director.G, Frame.lab_grad]
    exact (hx i).trans (hy i)

theorem Equations.toSlice (h : Equations F B p t)
    (hb : Bornology.IsBounded B.region) (ho : IsOpen B.region)
    (hσ : ∀ᵐ x ∂B.σ, x ∉ B.region) (green : Green B) (hd : C2 B (F t).d.n) :
    (F t).Equations B p :=
  ⟨h.noSlip, h.anchored, h.trace, h.jet, h.strain, h.incompressible, h.cone,
    (printed_iff_molecular hb ho hσ green hd h.corotation h.jet h.strain).mp h.printed⟩

/-- Entry point for a time in any smooth lifespan, including the interior
times needed by Decay.exponential_on. -/
theorem Equations.atTime (h : Equations F B p t)
    (hb : Bornology.IsBounded B.region) (ho : IsOpen B.region)
    (hσ : ∀ᵐ x ∂B.σ, x ∉ B.region) (green : Green B) (pc : DirichletPoincare B p.lam)
    (hd : C2 B (F t).d.n) (hu : C2 B (F t).u) (balance : EnergyBalance F B p t) :
    AtTime F B p t := by
  have eqs := h.toSlice hb ho hσ green hd
  exact ⟨eqs, h.corotation, ⟨hb, hd, fun x hx i => hu.component i x hx⟩,
    green.integration_by_parts hb hd hu eqs, ⟨pc.vector hb hd _, pc.vector hb hu _⟩, balance⟩

/-- A smooth solution on the forward half-line with the variational
director equation. The published energy balance is kept separate. -/
structure Solution (F : Flow) (B : Body) (p : Parameters) : Prop where
  director : ∀ t : ℝ, 0 ≤ t → C2 B (F t).d.n
  velocity : ∀ t : ℝ, 0 ≤ t → C2 B (F t).u
  equations : ∀ t : ℝ, 0 ≤ t → Equations F B p t
  balance : ∀ t : ℝ, 0 ≤ t → EnergyBalance F B p t

theorem Solution.toSmoothSolution (h : Solution F B p)
    (hb : Bornology.IsBounded B.region) (ho : IsOpen B.region)
    (hσ : ∀ᵐ x ∂B.σ, x ∉ B.region) (green : Green B) : SmoothSolution F B p :=
  ⟨h.director, h.velocity,
    fun t ht => (h.equations t ht).toSlice hb ho hσ green (h.director t ht),
    fun t ht => (h.equations t ht).corotation, h.balance⟩

/-- Theorem 4(c) from the printed director equation, with the same
critical activity, decay rate and total energy as in Decay.theorem4c. -/
theorem theorem4c (hp : p.Positive) (hb : Bornology.IsBounded B.region) (ho : IsOpen B.region)
    (hσ : ∀ᵐ x ∂B.σ, x ∉ B.region) (green : Green B) (pc : DirichletPoincare B p.lam)
    (h : Solution F B p) :
    (|p.ζ| ≤ p.critical →
      (∀ t : ℝ, 0 ≤ t → deriv (energy F B p) t ≤ 0) ∧ AntitoneOn (energy F B p) (Ici 0)) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → |p.ζ| ≤ (1-ε) * p.critical →
      0 < p.rate ε ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        energy F B p b ≤ energy F B p a * Real.exp (-p.rate ε * (b-a))) :=
  Decay.theorem4c hp hb green pc (h.toSmoothSolution hb ho hσ green)

end Molecular
end Nematic
