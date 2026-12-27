-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.GlobalFrame
public import Nematic.DipoleClass

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix ContDiff

namespace Nematic.RawMap

open Tubes (UnitVec)

/-! Realize ordinary laboratory data in the moving frame. The frame is
chosen pointwise and never differentiated. `representable_iff` gives the
exact algebraic conditions. `H1.realize` and `H1.realize_ae` discharge
tangency for Sobolev data. For the classical two-defect problem,
`Pair.mem_spectrum_iff_raw` identifies the full set of energies. -/

variable {n : Space → Coord} {G : Space → Mat} {tr : Space → Coord}
  {μ : Measure Space} {D : Body}

/-- The prescribed laboratory vector is the third column. -/
def frame (hn : ∀ x, UnitVec (n x)) (x : Space) : Frame where
  O := Global.rotation (n x)
  ortho := Global.rotation_ortho _ (hn x)
  orient := Global.rotation_det _ (hn x)

private theorem axis (hn : ∀ x, UnitVec (n x)) (x : Space) :
    (frame hn x).axis = n x := by
  funext i
  fin_cases i <;> rfl

/-- Read the two tangent rows, with the project's sign convention for bend. -/
def readJet (B : Mat) : Jet :=
  ⟨B 0 0, B 0 1, B 1 0, B 1 1, -B 0 2, -B 1 2⟩

private theorem readJet_matrix {B : Mat} (hz : ∀ j, B 2 j = 0) :
    (readJet B).matrix = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [readJet, Jet.matrix, hz]

/-- Use the Borel rotation with third column `n`. In the rotated
matrix we keep the first two rows, including the negative bend column.
The trace is copied verbatim, independently of the bulk representative. -/
def director (hn : ∀ x, UnitVec (n x)) (G : Space → Mat) (tr : Space → Coord) :
    Director where
  frame := frame hn
  jet x := let O := (frame hn x).O
           readJet (Oᵀ * G x * O)
  tr := tr

@[simp] theorem director_n (hn : ∀ x, UnitVec (n x)) (G : Space → Mat) (tr : Space → Coord) :
    (director hn G tr).n = n := funext (axis hn)

@[simp] theorem director_tr (hn : ∀ x, UnitVec (n x)) (G : Space → Mat) (tr : Space → Coord) :
    (director hn G tr).tr = tr := rfl

/-- The omitted row is zero wherever the columns of `G` are tangent. -/
theorem director_G_at (hn : ∀ x, UnitVec (n x)) (tr : Space → Coord) {x : Space}
    (ht : n x ᵥ* G x = 0) : (director hn G tr).G x = G x := by
  let O := (frame hn x).O
  have hz (j : Fin 3) : (Oᵀ * G x) 2 j = 0 := by
    change ((frame hn x).axis ᵥ* G x) j = 0
    rw [axis, ht]
    rfl
  have hrow (j : Fin 3) : (Oᵀ * G x * O) 2 j = 0 := by
    rw [Matrix.mul_apply]
    simp [hz]
  have ho : O * Oᵀ = 1 := mul_eq_one_comm.mp (frame hn x).ortho
  change O * (readJet (Oᵀ * G x * O)).matrix * Oᵀ = G x
  rw [readJet_matrix hrow, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ho, one_mul,
    Matrix.mul_assoc, ho, mul_one]

theorem director_G (hn : ∀ x, UnitVec (n x)) (tr : Space → Coord)
    (ht : ∀ᵐ x ∂μ, n x ᵥ* G x = 0) : (director hn G tr).G =ᵐ[μ] G :=
  ht.mono fun _ hx => director_G_at hn tr hx

/-- This director is already in the frame used by `Global.reframe_finite`.
Hence laboratory H¹ suffices, even without assumptions on the input matrix
at points where it was projected. -/
theorem director_finite {hn : ∀ x, UnitVec (n x)} (hd : (director hn G tr).H1 D) :
    FiniteJet D.μ (director hn G tr).jet := by
  let d := director hn G tr
  have he : (Global.reframe d).jet = d.jet := by
    funext x
    have ho : (Global.basis d x).O = (d.frame x).O := by
      change Global.rotation (d.n x) = Global.rotation (n x)
      rw [show d.n = n from director_n hn G tr]
    have ha : Global.adapted d x = (d.jet x).matrix := by
      rw [Global.adapted, ho, Director.G, Frame.lab, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Frame.ortho, one_mul, Matrix.mul_assoc, Frame.ortho, mul_one]
    change readJet (Global.adapted d x) = d.jet x
    rw [ha]
    simp [readJet, Jet.matrix]
  exact he ▸ Global.reframe_finite hd

/-- Ordinary laboratory components, with partial derivatives in columns. -/
def component (n : Space → Coord) (G : Space → Mat) (tr : Space → Coord)
    (i : Fin 3) : Scalar :=
  ⟨fun x => n x i, fun x => G x i, fun x => tr x i⟩

/-- The Sobolev and trace hypotheses in laboratory coordinates. The sphere
constraint on the bulk map is stated separately to allow a.e. representatives. -/
structure H1 (D : Body) (n : Space → Coord) (G : Space → Mat) (tr : Space → Coord) : Prop where
  components : ∀ i, (component n G tr i).H1 D
  trace : ∀ᵐ x ∂D.σ, UnitVec (tr x)

theorem H1.congr (h : H1 D n G tr) {m : Space → Coord} {B : Space → Mat}
    (hm : n =ᵐ[D.μ] m) (hB : G =ᵐ[D.μ] B) : H1 D m B tr := by
  refine ⟨fun i => ?_, h.trace⟩
  obtain ⟨hv, hb, hg, hw⟩ := h.components i
  refine ⟨hv.ae_eq (hm.mono fun _ hx => congrFun hx i), hb,
    fun j => (hg j).ae_eq (hB.mono fun _ hx => congrArg (fun M : Mat => M i j) hx),
    fun φ hφ hs j => ?_⟩
  refine Eq.trans (integral_congr_ae ?_) (hw φ hφ hs j)
  filter_upwards [hm, hB] with x hx hy
  simp only [component, hx, hy]

/-- Given tangency, no analytic input beyond the raw data is needed. -/
theorem H1.director_H1 (h : H1 D n G tr) (hn : ∀ x, UnitVec (n x))
    (ht : ∀ᵐ x ∂D.μ, n x ᵥ* G x = 0) : (director hn G tr).H1 D := by
  refine ⟨fun i => ?_, h.trace⟩
  rw [Director.component, director_n, director_tr]
  exact (h.congr EventuallyEq.rfl (director_G hn tr ht).symm).components i

/-- Realization for an arbitrary measure, with no derivative or trace
condition on the data. The H¹ implication holds on every body. -/
theorem realize (hn : ∀ x, UnitVec (n x)) (tr : Space → Coord)
    (ht : ∀ᵐ x ∂μ, n x ᵥ* G x = 0) :
    ∃ d : Director, d.n = n ∧ d.tr = tr ∧ d.G =ᵐ[μ] G ∧
      ∀ D : Body, d.H1 D → FiniteJet D.μ d.jet :=
  ⟨director hn G tr, director_n hn G tr, rfl, director_G hn tr ht, fun _ => director_finite⟩

/-- There is no restriction on the trace. For the bulk data, the sphere
constraint and columnwise tangency are necessary and sufficient. -/
theorem representable_iff (μ : Measure Space) (n : Space → Coord) (G : Space → Mat)
    (tr : Space → Coord) :
    (∃ d : Director, d.n = n ∧ d.tr = tr ∧ d.G =ᵐ[μ] G) ↔
      (∀ x, UnitVec (n x)) ∧ ∀ᵐ x ∂μ, n x ᵥ* G x = 0 := by
  constructor
  · rintro ⟨d, rfl, _, hg⟩
    refine ⟨fun x => (d.frame x).unit, ?_⟩
    filter_upwards [hg] with x hx
    rw [← hx]
    funext j
    change ((d.frame x).Oᵀ * d.G x) 2 j = 0
    rw [Director.G, Frame.lab, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Frame.ortho, one_mul]
    simp [Matrix.mul_apply, Jet.matrix, Fin.sum_univ_three]
  · rintro ⟨hn, ht⟩
    exact ⟨_, director_n hn G tr, rfl, director_G hn tr ht⟩

/-! Both chain rules use the same potential. For s = |y|² take
F(y) = s(s - 1)/2. Then F(0) = 0 as required by `Pullback.ChainRule`,
and on the unit sphere F vanishes while its gradient is y. -/

private def radiusSq (y : Coord) := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2
private def potential (y : Coord) := radiusSq y * (radiusSq y - 1) * (1/2)
private def normal (y : Coord) := (2 * radiusSq y - 1) • y

private theorem on_sphere {y : Coord} (hy : UnitVec y) :
    potential y = 0 ∧ normal y = y := by
  have h : radiusSq y = 1 := hy
  norm_num [potential, normal, h]

private theorem potential_deriv (y : Coord) :
    HasFDerivAt potential (Pullback.cov (normal y)) y := by
  let p (i : Fin 3) : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hd (i : Fin 3) := (p i).hasFDerivAt (x := y)
  have hs := (((hd 0).mul (hd 0)).add ((hd 1).mul (hd 1))).add ((hd 2).mul (hd 2))
  convert (hs.mul (hs.sub_const 1)).mul_const (1/2) using 1
  · funext z
    simp [potential, radiusSq, p, sq]
  · ext z
    simp [p, normal, radiusSq, Pullback.cov_apply, dotProduct, Fin.sum_univ_three]
    ring

private theorem gradient_zero {f : Scalar} (hf : f.H1 D)
    (hv : ∀ᵐ x ∂D.μ, f.val x = 0) (ht : ∀ᵐ x ∂D.σ, f.tr x = 0) :
    ∀ᵐ x ∂D.μ, f.g x = 0 := by
  let : IsLocallyFiniteMeasure D.μ := by unfold Body.μ; infer_instance
  have hz (j : Fin 3) : ∀ᵐ x ∂D.μ, f.g x j = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hf.2.2.1 j).locallyIntegrable (by norm_num))
    intro φ hφ hs
    refine (integral_congr_ae ?_).trans ((hf.2.2.2 φ hφ hs j).trans ?_)
    · filter_upwards [hv] with x hx
      simp [hx, mul_comm]
    · apply integral_eq_zero_of_ae
      filter_upwards [ht] with x hx
      simp [hx]
  exact (ae_all_iff.mpr hz).mono fun _ hx => funext hx

/-- Differentiating the sphere constraint weakly costs only the ordinary
chain rule for bounded triples. The zero trace of the composition makes
the argument independent of the geometry of the boundary. -/
theorem H1.tangent (h : H1 D n G tr) (hc : Pullback.ChainRule D)
    (hn : ∀ᵐ x ∂D.μ, UnitVec (n x)) : ∀ᵐ x ∂D.μ, n x ᵥ* G x = 0 := by
  have hf := hc _ h.components 1 (hn.mono fun _ hx => Pullback.component_le hx)
    (h.trace.mono fun _ hx => Pullback.component_le hx) potential normal
    (by simp [potential, radiusSq]) (by unfold normal radiusSq; fun_prop) potential_deriv
  have hz := gradient_zero hf (hn.mono fun _ hx => (on_sphere hx).1)
    (h.trace.mono fun _ hx => (on_sphere hx).1)
  filter_upwards [hn, hz] with x hx he
  change (G x)ᵀ *ᵥ normal (n x) = 0 at he
  rwa [(on_sphere hx).2, Matrix.mulVec_transpose] at he

/-- With tangency supplied, the H¹ construction is independent of the
chain rule used to establish it. -/
theorem H1.realize_of_tangent (h : H1 D n G tr) (hn : ∀ x, UnitVec (n x))
    (ht : ∀ᵐ x ∂D.μ, n x ᵥ* G x = 0) :
    ∃ d : Director, d.n = n ∧ d.tr = tr ∧ d.G =ᵐ[D.μ] G ∧ d.H1 D ∧ FiniteJet D.μ d.jet := by
  have hd := h.director_H1 hn ht
  exact ⟨_, director_n hn G tr, rfl, director_G hn tr ht, hd, director_finite hd⟩

/-- Ordinary a.e. sphere-valued data. Replace only nonunit bulk values
by the north pole, leaving the prescribed trace untouched. -/
theorem H1.realize_ae_of_tangent (h : H1 D n G tr) (hn : ∀ᵐ x ∂D.μ, UnitVec (n x))
    (ht : ∀ᵐ x ∂D.μ, n x ᵥ* G x = 0) :
    ∃ d : Director, d.n =ᵐ[D.μ] n ∧ d.tr = tr ∧ d.G =ᵐ[D.μ] G ∧ d.H1 D ∧
      FiniteJet D.μ d.jet := by
  classical
  let m := fun x => if UnitVec (n x) then n x else axial 1
  have hm (x : Space) : UnitVec (m x) := by
    unfold m
    split
    · assumption
    · simp [UnitVec, axial]
  have he : m =ᵐ[D.μ] n := hn.mono fun _ hx => ite_eq_left hx
  have ht' : ∀ᵐ x ∂D.μ, m x ᵥ* G x = 0 := by
    filter_upwards [he, ht] with x hx hy
    rwa [hx]
  obtain ⟨d, hd, hr⟩ := (h.congr he.symm EventuallyEq.rfl).realize_of_tangent hm ht'
  exact ⟨d, hd.symm ▸ he, hr⟩

/-- Exact realization of sphere-valued Sobolev data, without a separate
orthogonality or moving-frame integrability hypothesis. -/
theorem H1.realize (h : H1 D n G tr) (hc : Pullback.ChainRule D)
    (hn : ∀ x, UnitVec (n x)) :
    ∃ d : Director, d.n = n ∧ d.tr = tr ∧ d.G =ᵐ[D.μ] G ∧ d.H1 D ∧ FiniteJet D.μ d.jet :=
  h.realize_of_tangent hn (h.tangent hc (Eventually.of_forall hn))

/-- The same result for a bulk representative taking unit values only a.e. -/
theorem H1.realize_ae (h : H1 D n G tr) (hc : Pullback.ChainRule D)
    (hn : ∀ᵐ x ∂D.μ, UnitVec (n x)) :
    ∃ d : Director, d.n =ᵐ[D.μ] n ∧ d.tr = tr ∧ d.G =ᵐ[D.μ] G ∧ d.H1 D ∧
      FiniteJet D.μ d.jet :=
  h.realize_ae_of_tangent hn (h.tangent hc hn)

open Colloid (derivativeMatrix)

/-- The ordinary derivative is tangential at every differentiability point. -/
theorem tangent_at (hn : ∀ x, UnitVec (n x)) {x : Space} (hd : DifferentiableAt ℝ n x) :
    n x ᵥ* derivativeMatrix n x = 0 := by
  have h := (potential_deriv (n x)).comp x hd.hasFDerivAt
  have hz : potential ∘ n = fun _ => 0 := funext fun y => (on_sphere (hn y)).1
  rw [hz, (on_sphere (hn x)).2] at h
  have he := h.unique (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x)
  funext j
  have hcol : (fun i => derivativeMatrix n x i j) =
      fderiv ℝ n x (EuclideanSpace.single j 1) := by
    funext i
    rw [derivativeMatrix, Matrix.of_apply, (hasFDerivAt_pi'.mp hd.hasFDerivAt i).fderiv]
    rfl
  change n x ⬝ᵥ (fun i => derivativeMatrix n x i j) = 0
  rw [hcol]
  exact congrArg (fun L : Space →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) he

/-- The exceptional set may be any null set. The prescribed matrix can
take arbitrary values there. -/
theorem tangent_off (hn : ∀ x, UnitVec (n x)) {A : Set Space} (ha : μ A = 0)
    (hd : ∀ x ∉ A, DifferentiableAt ℝ n x)
    (hg : ∀ x ∉ A, G x = derivativeMatrix n x) : ∀ᵐ x ∂μ, n x ᵥ* G x = 0 := by
  have h : ∀ᵐ x ∂μ, x ∉ A := by simpa [ae_iff] using ha
  filter_upwards [h] with x hx
  rw [hg x hx]
  exact tangent_at hn (hd x hx)

/-- The Dirichlet integrand in laboratory coordinates. -/
theorem grad_eq {d : Director} (hg : d.G =ᵐ[μ] G) :
    (fun x => (d.jet x).grad) =ᵐ[μ] fun x => frob (G x) := by
  filter_upwards [hg] with x hx
  rw [← hx, Director.G, Frame.lab_grad]

/-- Frame-independent expression for the elastic density from `Global.energy_lab`. -/
def density (v : Coord) (M : Mat) (s t k q : ℝ) :=
  t / 2 * frob M + (s-t) / 2 * M.trace ^ 2 +
    (k-t) / 2 * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) + (q-t) / 2 * nullTerm M

theorem energy_eq {d : Director} (hn : d.n =ᵐ[μ] n) (hg : d.G =ᵐ[μ] G) (s t k q : ℝ) :
    (∫ x, (d.jet x).energy s t k q ∂μ) = ∫ x, density (n x) (G x) s t k q ∂μ := by
  apply integral_congr_ae
  filter_upwards [hn, hg] with x hx hy
  rw [Global.energy_lab, hx, hy, density]

end Nematic.RawMap

namespace Nematic.Pair

open Colloid (derivativeMatrix)
open RawMap (director)

/-- The two-point hypotheses on an ordinary sphere-valued map. -/
structure RawCompetitor (p q : Space) (v : Coord) (n : Space → Coord) : Prop where
  unit : ∀ x, Tubes.UnitVec (n x)
  smooth : ContDiffOn ℝ ∞ n ({p,q} : Set Space)ᶜ
  finite : Integrable (fun x => frob (derivativeMatrix n x))
  far : HasCompactSupport (fun x => n x - v)
  pos : Index n p 1
  neg : Index n q (-1)

variable {p q : Space} {v : Coord} {n : Space → Coord} {d : Director}

theorem RawCompetitor.gradient (h : RawCompetitor p q v n) (tr : Space → Coord) :
    (director h.unit (derivativeMatrix n) tr).G =ᵐ[volume] derivativeMatrix n := by
  have hf : ({p,q} : Set Space).Finite := (finite_singleton q).insert p
  apply RawMap.director_G
  refine RawMap.tangent_off h.unit (hf.countable.measure_zero volume) ?_ (fun _ _ => rfl)
  intro x hx
  exact (h.smooth.differentiableOn (by simp)).differentiableAt
    (hf.isClosed.isOpen_compl.mem_nhds hx)

/-- The classical map supplies all the frame data for a pair competitor.
Its values at the singularities and an arbitrary trace are retained. -/
theorem Competitor.of_raw (h : RawCompetitor p q v n) (tr : Space → Coord) :
    Competitor p q v (director h.unit (derivativeMatrix n) tr) := by
  have hg := h.gradient tr
  refine ⟨?_, ?_, h.finite.congr (RawMap.grad_eq hg).symm, ?_, ?_, ?_⟩
  · rw [RawMap.director_n]
    exact h.smooth
  · rw [Global.Genuine, RawMap.director_n]
    exact hg.mono fun _ hx i j => congrArg (fun M : Mat => M i j) hx
  · rw [RawMap.director_n]
    exact h.far
  · rw [RawMap.director_n]
    exact h.pos
  · rw [RawMap.director_n]
    exact h.neg

private theorem classical_gradient (h : Competitor p q v d) :
    d.G =ᵐ[volume] derivativeMatrix d.n :=
  h.gradient.mono fun _ hx => Matrix.ext hx

theorem Competitor.raw (h : Competitor p q v d) : RawCompetitor p q v d.n :=
  ⟨fun x => (d.frame x).unit, h.smooth, h.finite.congr (RawMap.grad_eq (classical_gradient h)),
    h.far, h.pos, h.neg⟩

/-- The two formulations give exactly the same set of attainable energies,
including for arbitrary saddle-splay coefficient. -/
theorem mem_spectrum_iff_raw (p q : Space) (v : Coord) (s t k a r : ℝ) :
    r ∈ spectrum p q v s t k a ↔ ∃ n : Space → Coord, RawCompetitor p q v n ∧
      r = ∫ x, RawMap.density (n x) (derivativeMatrix n x) s t k a := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d.n, hd.raw, RawMap.energy_eq EventuallyEq.rfl (classical_gradient hd) s t k a⟩
  · rintro ⟨n, hn, rfl⟩
    refine ⟨_, Competitor.of_raw hn n, (RawMap.energy_eq ?_ (hn.gradient n) s t k a).symm⟩
    rw [RawMap.director_n]

end Nematic.Pair
