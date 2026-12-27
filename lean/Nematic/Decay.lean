-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.DecayDomain
public import Nematic.Exponential

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Real Topology
namespace Nematic
namespace Decay

namespace Slice
variable {s : Slice} {B : Body} {p : Parameters}

/-- The right hand side of the active Ericksen–Leslie energy identity. -/
def production (s : Slice) (B : Body) (p : Parameters) := -s.dissipation B p + s.power B p

theorem rate_energy (s : Slice) (B : Body) (hp : p.Positive) {ε : ℝ} (he : 0 ≤ ε) :
    p.rate ε * s.energy B p ≤
    ε * ((p.K^2 * p.c^2 * p.lam / p.γ) * (s.G B)^2 + p.η * p.lam * (s.U B)^2) := by
  have hm := hp.mass
  have hk := hp.elastic
  let a := 2*p.η*p.lam / p.ρ
  let b := 2*p.K*p.c^2*p.lam / p.γ
  rw [Parameters.rate, energy_eq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ he
  rw [mul_add]
  calc
    _ ≤ a * (p.ρ/2 * (s.U B)^2) + b * (p.K/2 * (s.G B)^2) :=
      add_le_add (mul_le_mul_of_nonneg_right (min_le_left a b) (by positivity))
        (mul_le_mul_of_nonneg_right (min_le_right a b) (by positivity))
    _ = _ := by
      dsimp [a, b]
      have := hp.rotational
      field_simp
      ring

/-- Step 4.3 with an activity *upper bound*. Taking ε = 0 includes critical
activity. Taking ε = 1 includes the passive case. -/
theorem estimate (hp : p.Positive) (h : s.Equations B p) (fin : s.Finite B p)
    (ibp : s.IntegrationByParts B) (pc : s.Poincare B p)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hz : |p.ζ| ≤ (1-ε) * p.critical) :
    s.production B p ≤ -p.rate ε * s.energy B p ∧ s.production B p ≤ 0 := by
  let z := (1-ε) * p.critical
  have hz0 : 0 ≤ z := (abs_nonneg p.ζ).trans hz
  have hS : 0 ≤ s.S B := Real.sqrt_nonneg _
  have hD : 0 ≤ s.D B := Real.sqrt_nonneg _
  have hbal : s.production B p ≤ -s.dissipation B p + |z| * √2 * s.S B * s.D B := by
    unfold production
    apply add_le_add_right
    rw [abs_of_nonneg hz0]
    exact (le_abs_self _).trans ((active_bound h fin ibp).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _)) hS) hD))
  obtain ⟨hdec, hmono⟩ := active_spontaneous_flow_decay
    (s.production B p) (s.dissipation B p) z p.K p.c p.lam p.η p.γ ε
    (s.H B p) (s.G B) (s.S B) (s.D B) (s.U B)
    hp.elastic hp.cone hp.dirichlet hp.viscosity hp.rotational he he'
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hS hD (Real.sqrt_nonneg _) hbal
    (dissipation_floor hp h fin) (cone_coercivity hp h fin ibp pc)
    (director_poincare hp h fin pc) (velocity_poincare h fin ibp pc)
    (abs_of_nonneg hz0)
  refine ⟨hdec.trans ?_, hmono⟩
  rw [neg_mul, neg_mul]
  exact neg_le_neg (rate_energy s B hp he)

end Slice

/-- Active energy equality before estimates. Active.Smooth.interval
derives this specialization from the energy identity with a body force.
Both sides use the same fields. -/
def EnergyBalance (F : Flow) (B : Body) (p : Parameters) (t : ℝ) : Prop :=
  HasDerivAt (energy F B p) ((F t).production B p) t

/-- Hypotheses at a time in the smooth lifespan. -/
structure AtTime (F : Flow) (B : Body) (p : Parameters) (t : ℝ) : Prop where
  equations : (F t).Equations B p
  corotation : Corotation F B t
  regular : (F t).Regular B
  ibp : (F t).IntegrationByParts B
  poincare : (F t).Poincare B p
  balance : EnergyBalance F B p t

variable {F : Flow} {B : Body} {p : Parameters} {t : ℝ}

theorem AtTime.finite (h : AtTime F B p t) (hp : p.Positive) : (F t).Finite B p :=
  h.regular.finite hp h.equations

theorem derivative_bound (hp : p.Positive) (h : AtTime F B p t)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hz : |p.ζ| ≤ (1-ε) * p.critical) :
    deriv (energy F B p) t ≤ -p.rate ε * energy F B p t ∧ deriv (energy F B p) t ≤ 0 := by
  rw [HasDerivAt.deriv h.balance]
  exact Slice.estimate hp h.equations (h.finite hp) h.ibp h.poincare he he' hz

/-- Theorem 4(c), including equality at the critical activity. -/
theorem derivative_nonpos (hp : p.Positive) (h : AtTime F B p t) (hz : |p.ζ| ≤ p.critical) :
    deriv (energy F B p) t ≤ 0 :=
  (derivative_bound hp h (le_refl 0) zero_le_one (by simpa using hz)).2

/-- Monotonicity on any interval of existence on which the cone persists. -/
theorem monotonicity {I : Set ℝ} (hI : Convex ℝ I) (hp : p.Positive)
    (h : ∀ t ∈ I, AtTime F B p t) (hz : |p.ζ| ≤ p.critical) :
    AntitoneOn (energy F B p) I := by
  apply antitoneOn_of_deriv_nonpos hI
  · exact fun t ht => (HasDerivAt.continuousAt (h t ht).balance).continuousWithinAt
  · exact fun t ht =>
      (HasDerivAt.differentiableAt (h t (interior_subset ht)).balance).differentiableWithinAt
  · exact fun t ht => derivative_nonpos hp (h t (interior_subset ht)) hz

/-- Theorem 4(c) with any subcritical upper bound, and any initial time.
The rate is ε times the minimum of the kinetic and elastic rates. -/
theorem exponential_decay (hp : p.Positive) (h : ∀ t : ℝ, 0 ≤ t → AtTime F B p t)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hz : |p.ζ| ≤ (1-ε) * p.critical) :
    0 < p.rate ε ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      energy F B p b ≤ energy F B p a * Real.exp (-p.rate ε * (b-a)) := by
  refine ⟨hp.rate he, ?_⟩
  intro a b ha hab
  have hg := gronwall_energy (fun u => energy F B p (a+u)) (p.rate ε)
    (fun u hu => by
      have hs := h (a+u) (add_nonneg ha hu)
      have hd : HasDerivAt (energy F B p) _ (a+u) := hs.balance
      have hcomp := hd.comp u ((hasDerivAt_id' u).const_add a)
      rw [mul_one] at hcomp
      exact ⟨_, hcomp, (Slice.estimate hp hs.equations (hs.finite hp) hs.ibp hs.poincare
        he.le he' hz).1⟩) (b-a) (sub_nonneg.mpr hab)
  simpa only [add_zero, add_sub_cancel] using hg

theorem energy_nonneg (F : Flow) (B : Body) (hp : p.Positive) (t : ℝ) :
    0 ≤ energy F B p t := by
  rw [energy, Slice.energy_eq]
  have := hp.mass
  have := hp.elastic
  positivity

/-- Every strictly subcritical solution on the forward half-line tends to
zero in total energy, including the passive case. -/
theorem energy_tendsto_zero (hp : p.Positive) (h : ∀ t : ℝ, 0 ≤ t → AtTime F B p t)
    (hz : |p.ζ| < p.critical) : Tendsto (energy F B p) atTop (𝓝 0) := by
  let ε := 1 - |p.ζ| / p.critical
  have he : 0 < ε := sub_pos.mpr ((div_lt_one hp.critical).mpr hz)
  have he' : ε ≤ 1 := sub_le_self _ (div_nonneg (abs_nonneg _) hp.critical.le)
  have heq : |p.ζ| = (1-ε) * p.critical := by
    dsimp [ε]
    rw [sub_sub_cancel, div_mul_cancel₀ _ hp.critical.ne']
  obtain ⟨hr, hdec⟩ := exponential_decay hp h he he' heq.le
  have ht : Tendsto (fun t : ℝ => -p.rate ε * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr)
  have hlim : Tendsto (fun t => energy F B p 0 * Real.exp (-p.rate ε * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (energy F B p 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (energy_nonneg F B hp)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht'
  simpa only [sub_zero] using hdec 0 t le_rfl ht'

/-- A finite lifespan suffices. At the endpoints only continuity of the
total energy is needed, so there is no extension assumption in time. -/
theorem exponential_on {a b : ℝ} (hab : a ≤ b) (hp : p.Positive)
    (hc : ContinuousOn (energy F B p) (Icc a b))
    (h : ∀ t ∈ Ioo a b, AtTime F B p t)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hz : |p.ζ| ≤ (1-ε) * p.critical) :
    energy F B p b ≤ energy F B p a * Real.exp (-p.rate ε * (b-a)) := by
  let E := energy F B p
  let r := p.rate ε
  let g := fun t => E t * Real.exp (r*t)
  have hg (t : ℝ) (ht : t ∈ interior (Icc a b)) :
      HasDerivAt g (deriv E t * Real.exp (r*t) + E t * (Real.exp (r*t) * r)) t ∧
      deriv E t * Real.exp (r*t) + E t * (Real.exp (r*t) * r) ≤ 0 := by
    rw [interior_Icc] at ht
    have hs := h t ht
    have hd : HasDerivAt E (deriv E t) t :=
      (HasDerivAt.differentiableAt hs.balance).hasDerivAt
    have hr := (hasDerivAt_id' t).const_mul r
    rw [mul_one] at hr
    refine ⟨hd.mul hr.exp, ?_⟩
    have hle : deriv E t ≤ -r * E t := (derivative_bound hp hs he he' hz).1
    linarith only [mul_le_mul_of_nonneg_right hle (Real.exp_pos (r*t)).le]
  have hm : AntitoneOn g (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact hc.mul (by fun_prop)
    · exact fun t ht => (hg t ht).1.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg t ht).1.deriv]
      exact (hg t ht).2
  have hend : E b * Real.exp (r*b) ≤ E a * Real.exp (r*a) :=
    hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  change E b ≤ E a * Real.exp (-r * (b-a))
  rw [show -r * (b-a) = r*a - r*b by ring, Real.exp_sub, ← mul_div_assoc]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr hend

/-- The smooth physical data for the global theorem. The scalar domain inputs
are independent of this solution. The PDE input is stated as an equality. -/
structure SmoothSolution (F : Flow) (B : Body) (p : Parameters) : Prop where
  director : ∀ t : ℝ, 0 ≤ t → C2 B (F t).d.n
  velocity : ∀ t : ℝ, 0 ≤ t → C2 B (F t).u
  equations : ∀ t : ℝ, 0 ≤ t → (F t).Equations B p
  corotation : ∀ t : ℝ, 0 ≤ t → Corotation F B t
  balance : ∀ t : ℝ, 0 ≤ t → EnergyBalance F B p t

theorem SmoothSolution.atTime (h : SmoothSolution F B p)
    (hb : Bornology.IsBounded B.region) (green : Green B) (pc : DirichletPoincare B p.lam)
    (t : ℝ) (ht : 0 ≤ t) : AtTime F B p t := by
  have hn := h.director t ht
  have hu := h.velocity t ht
  exact ⟨h.equations t ht, h.corotation t ht,
    ⟨hb, hn, fun x hx i => hu.component i x hx⟩,
    green.integration_by_parts hb hn hu (h.equations t ht),
    ⟨pc.vector hb hn _, pc.vector hb hu _⟩, h.balance t ht⟩

/-- Theorem 4(c) on a bounded body with scalar Green and Dirichlet Poincaré
theorems. Both estimates concern the same kinetic plus Oseen–Frank integral.
The exponential estimate also applies from any later initial time. -/
theorem theorem4c (hp : p.Positive) (hb : Bornology.IsBounded B.region)
    (green : Green B) (pc : DirichletPoincare B p.lam) (h : SmoothSolution F B p) :
    (|p.ζ| ≤ p.critical →
      (∀ t : ℝ, 0 ≤ t → deriv (energy F B p) t ≤ 0) ∧ AntitoneOn (energy F B p) (Ici 0)) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → |p.ζ| ≤ (1-ε) * p.critical →
      0 < p.rate ε ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        energy F B p b ≤ energy F B p a * Real.exp (-p.rate ε * (b-a))) := by
  have hs := h.atTime hb green pc
  exact ⟨fun hz => ⟨fun t ht => derivative_nonpos hp (hs t ht) hz,
    monotonicity (convex_Ici 0) hp hs hz⟩,
    fun _ he he' hz => exponential_decay hp hs he he' hz⟩

namespace Example

/-- A nonzero activity at half the critical value. -/
def coeff : Parameters := ⟨1, 1, 3/5, 1, 3/5, 0, -1/2, 1/2, 2, 0, 0⟩

theorem coeff_positive : coeff.Positive := by
  constructor <;> norm_num [coeff, Parameters.γ, Parameters.γ₂, Parameters.shear,
    Parameters.extensional, Parameters.backflow]

theorem constants : coeff.critical = 6/5 ∧
    |coeff.ζ| = (1-1/2) * coeff.critical ∧ coeff.rate (1/2) = 9/25 := by
  norm_num [coeff, Parameters.critical, Parameters.rate, Parameters.γ,
    Parameters.γ₂, Parameters.shear, Parameters.extensional, Parameters.backflow,
    Parameters.η, min_def]

def tilted : Frame where
  O := !![(3:ℝ)/5, 0, 4/5; 0, 1, 0; -4/5, 0, 3/5]
  ortho := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  orient := by norm_num [Matrix.det_fin_three]

def shear : Rate := ⟨-16/25, 0, 16/25, 0, 12/25, 0, -1, 0⟩

/-- With the strain equal to the projector difference, the sharp tensor and
vertical-field inequalities are attained simultaneously at nonzero tilt. -/
theorem sharp_example :
    tilted.axis 2 = coeff.c ∧ shear.a + shear.b + shear.d = 0 ∧
    0 < shear.sq ∧ 0 < shear.hSq coeff ∧
    (shear.d - shear.lab tilted 2 2)^2 = (2 * sinSq tilted) * shear.sq ∧
    (shear.field tilted coeff 2)^2 = shear.hSq coeff * sinSq tilted := by
  norm_num [tilted, Frame.axis, coeff, shear, Rate.sq, Rate.hSq, Rate.h₁, Rate.h₂,
    Rate.lab, Rate.matrix, Rate.field, Parameters.γ, Parameters.γ₂, sinSq,
    Matrix.mul_apply, Fin.sum_univ_succ]

/-- The uniformly anchored, quiescent solution, on any bounded body. -/
def aligned : Frame := ⟨1, by simp, by simp⟩
def flat : Jet := ⟨0, 0, 0, 0, 0, 0⟩
def still : Rate := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def rest : Flow := fun _ =>
  ⟨⟨fun _ => aligned, fun _ => flat, fun _ => axial 1⟩, fun _ => 0, fun _ => still⟩

theorem aligned_axis : aligned.axis = axial 1 := by
  funext i
  fin_cases i <;> norm_num [aligned, Frame.axis, axial, Matrix.one_apply]

theorem flat_matrix : flat.matrix = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [flat, Jet.matrix]

theorem still_matrix : still.matrix = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [still, Rate.matrix]

theorem grad_const (v : Coord) (x : Space) : gradient (fun _ => v) x = 0 := by
  ext i j
  simp [gradient]

theorem lap_const (v : Coord) (x : Space) (i : Fin 3) :
    laplacian (fun _ => v) x i = 0 := by simp [laplacian, grad_const]

theorem symm_zero : symmPart 0 = 0 := by ext i j; simp [symmPart]

theorem frob_zero : frob 0 = 0 := by simp [frob]

theorem rest_n (t : ℝ) : (rest t).d.n = fun _ => axial 1 := by
  funext x
  exact aligned_axis

theorem rest_G (t : ℝ) (x : Space) : (rest t).d.G x = 0 := by
  simp [rest, Director.G, Frame.lab, flat_matrix]

theorem rest_D (t : ℝ) (x : Space) : ((rest t).r x).lab ((rest t).d.frame x) = 0 := by
  simp [rest, Rate.lab, still_matrix]

theorem rest_equations (B : Body) (t : ℝ) : (rest t).Equations B coeff := by
  constructor <;> (try simp only [rest_n, rest_D, rest_G]) <;>
    simp [rest, Director.strong, grad_const, lap_const, symm_zero, coeff,
      Rate.field, Rate.h₁, Rate.h₂, still, flat, Jet.grad, axial]
  norm_num

theorem rest_solution (B : Body) (hB : Bornology.IsBounded B.region) (t : ℝ) :
    AtTime rest B coeff t := by
  refine ⟨rest_equations B t, ?_, ⟨hB, fun _ _ _ => contDiffAt_const,
    fun _ _ _ => contDiffAt_const⟩, ?_, ?_, ?_⟩
  · apply Eventually.of_forall
    intro x i
    simpa [rest, Director.n, still, grad_const] using
      (hasDerivAt_const t (aligned.axis i))
  · constructor <;> (try simp only [rest_n]) <;> simp [rest, grad_const, lap_const]
  · constructor <;> (try simp only [rest_n]) <;>
      simp [Slice.Dirichlet, rest, grad_const, frob_zero, lengthSq]
  · unfold EnergyBalance
    have he : energy rest B coeff = fun _ => (rest 0).energy B coeff := rfl
    rw [he]
    simpa [Slice.production, Slice.dissipation, Slice.power, rest, Rate.phi, Rate.sq, still]
      using (hasDerivAt_const t ((rest 0).energy B coeff))

theorem rest_smooth (B : Body) (hB : Bornology.IsBounded B.region) :
    SmoothSolution rest B coeff :=
  ⟨fun _ _ _ _ _ => contDiffAt_const, fun _ _ _ _ _ => contDiffAt_const,
   fun t _ => rest_equations B t, fun t _ => (rest_solution B hB t).corotation,
   fun t _ => (rest_solution B hB t).balance⟩

theorem rest_decay (B : Body) (hB : Bornology.IsBounded B.region)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    energy rest B coeff b ≤ energy rest B coeff a * Real.exp (-(9/25) * (b-a)) := by
  rw [← constants.2.2]
  exact (exponential_decay coeff_positive (fun t _ => rest_solution B hB t)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) constants.2.1.le).2 a b ha hab

end Example
end Decay
end Nematic
