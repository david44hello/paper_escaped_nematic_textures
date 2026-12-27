-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Leslie
public import Nematic.Geometry

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic
namespace Stationary

/-! Theorem 4(a,b). Work in a local orthonormal frame with third vector n.
The strain and co-rotational derivative below are independent of the director
gradient `Jet`. A probability space will supply the normalized space-time average. -/

namespace Leslie

variable (c : Leslie)

theorem Admissible.perp_pos {c : Leslie} (hc : c.Admissible) : 0 < c.perp :=
  lt_min hc.plane_pos hc.bf_pos

end Leslie

namespace Strain

variable (s : Strain)

theorem symmetric : s.matrix.IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem trace_zero : s.matrix.trace = 0 := by
  simpa [matrix, Matrix.trace, Matrix.diag, Fin.sum_univ_succ, add_assoc] using s.incompressible

theorem frob_matrix : frob s.matrix = s.Dsq := by
  simp [frob, matrix, Dsq, Fin.sum_univ_succ]
  ring

def residual := 2 * s.plane + 4 * s.shear

theorem residual_nonneg : 0 ≤ s.residual := by
  unfold residual plane shear
  positivity

theorem split_sq : 2 * s.Dsq = 3 * s.D33 ^ 2 + s.residual := by
  have h : s.D33 = -(s.D11 + s.D22) := by linarith only [s.incompressible]
  unfold Dsq residual plane shear
  rw [h]
  ring

variable (c : Leslie)

end Strain

variable {c : Leslie}

/-- Theorem 4(a). The Schur complement, both Miesowicz identities and
the isotropic lower bound for the same six Leslie coefficients. -/
theorem dissipation_modes (hc : c.Admissible) (s : Strain) :
    s.phi c = (1 / c.γ₁) * s.hsq c + 2 * c.M₃ * s.plane +
      3 * c.ext * s.D33 ^ 2 + 4 * c.bf * s.shear ∧
    c.bf = c.M₁ - c.α₃ ^ 2 / c.γ₁ ∧
    c.bf = c.M₂ - c.α₂ ^ 2 / c.γ₁ ∧
    (1 / c.γ₁) * s.hsq c + 2 * c.least * s.Dsq ≤ s.phi c := by
  have hmode := el_schur_complement_dissipation c.α₁ c.α₄ c.α₅ c.α₆ c.γ₁ c.γ₂
    s.D11 s.D22 s.D33 s.D12 s.d1 s.d2 s.N1 s.N2 hc.gamma_pos.ne' s.incompressible
  obtain ⟨h₁, h₂⟩ := miesowicz_parodi_backflow_identity c.α₂ c.α₃ c.α₄ c.α₅ c.α₆
    hc.gamma_pos.ne' hc.parodi
  refine ⟨hmode, h₁, h₂, ?_⟩
  exact (el_dissipation_isotropic_floor c.γ₁ c.M₃ c.ext c.bf (s.hsq c)
    s.D11 s.D22 s.D33 s.D12 s.d1 s.d2 s.incompressible).trans_eq hmode.symm

/-- Keep the exact extensional cost and charge transverse strain at the
cheaper of the two shear viscosities. -/
theorem transverse_floor (hc : c.Admissible) (s : Strain) :
    3 * c.ext * s.D33 ^ 2 + c.perp * s.residual ≤ s.phi c := by
  rw [(dissipation_modes hc s).1]
  have hh : 0 ≤ (1 / c.γ₁) * s.hsq c := by
    have := hc.gamma_pos
    unfold Strain.hsq
    positivity
  have hp : c.perp * s.plane ≤ c.M₃ * s.plane :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by unfold Strain.plane; positivity)
  have hs : c.perp * s.shear ≤ c.bf * s.shear :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (by unfold Strain.shear; positivity)
  unfold Strain.residual
  linarith only [hh, hp, hs]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : X → Strain}

/-- Only these four scalar observables need to be integrable. -/
structure IntegrableData (μ : Measure X) (c : Leslie) (s : X → Strain) : Prop where
  axial : Integrable (fun x => (s x).D33) μ
  axial_sq : Integrable (fun x => (s x).D33 ^ 2) μ
  strain : Integrable (fun x => (s x).Dsq) μ
  diss : Integrable (fun x => (s x).phi c) μ

/-- Integrate the pointwise lower bound without discarding the transverse term. -/
theorem averaged_floor (hc : c.Admissible) (hf : IntegrableData μ c s) :
    let m₂ := ∫ x, (s x).D33 ^ 2 ∂μ
    let Z := 2 * ∫ x, (s x).Dsq ∂μ
    let Φ := ∫ x, (s x).phi c ∂μ
    3 * m₂ ≤ Z ∧ 3 * c.ext * m₂ + c.perp * (Z - 3 * m₂) ≤ Φ := by
  intro m₂ Z Φ
  have hr : Integrable (fun x => (s x).residual) μ := by
    refine ((hf.strain.const_mul 2).sub (hf.axial_sq.const_mul 3)).congr
      (ae_of_all _ fun x => ?_)
    change 2 * (s x).Dsq - 3 * (s x).D33 ^ 2 = (s x).residual
    rw [(s x).split_sq, add_sub_cancel_left]
  have heq : Z = 3 * m₂ + ∫ x, (s x).residual ∂μ := by
    dsimp only [Z, m₂]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hf.axial_sq.const_mul 3) hr]
    exact integral_congr_ae (ae_of_all _ fun x => (s x).split_sq)
  constructor
  · rw [heq]
    exact le_add_of_nonneg_right (integral_nonneg fun x => (s x).residual_nonneg)
  · rw [heq, add_sub_cancel_left]
    have h := integral_mono ((hf.axial_sq.const_mul (3 * c.ext)).add (hr.const_mul c.perp))
      hf.diss (fun x => transverse_floor hc (s x))
    simp only [Pi.add_apply] at h
    rw [integral_add (hf.axial_sq.const_mul (3 * c.ext)) (hr.const_mul c.perp),
      integral_const_mul, integral_const_mul] at h
    exact h

/-- Variance inequality from the nonnegative mean of (f − a)² at a = mean f. -/
theorem mean_sq_le [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let a := ∫ x, f x ∂μ
  have h : 0 ≤ ∫ x, (f x ^ 2 - 2 * a * f x) + a ^ 2 ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ f x ^ 2 - 2 * a * f x + a ^ 2
    rw [show f x ^ 2 - 2 * a * f x + a ^ 2 = (f x - a) ^ 2 by ring]
    exact sq_nonneg _
  have hg : Integrable (fun x => f x ^ 2 - 2 * a * f x) μ := hf₂.sub (hf.const_mul (2 * a))
  rw [integral_add hg (integrable_const (a ^ 2)),
    integral_sub hf₂ (hf.const_mul (2 * a)), integral_const_mul, integral_const] at h
  simp only [probReal_univ, one_smul] at h
  dsimp only [a] at h
  linarith only [h]

/-- The averaged EL energy identity is an input, with E' the mean energy
rate per unit volume. Statistical stationarity sets this rate to zero. -/
theorem energy_balance (hf : IntegrableData μ c s) {ζ E' : ℝ}
    (energy : E' = ∫ x, -(s x).phi c + ζ * (s x).D33 ∂μ) (stationary : E' = 0) :
    (∫ x, (s x).phi c ∂μ) = ζ * ∫ x, (s x).D33 ∂μ := by
  have hd : Integrable (fun x => -(s x).phi c) μ := hf.diss.neg
  rw [stationary, integral_add hd (hf.axial.const_mul ζ),
    integral_neg, integral_const_mul] at energy
  linarith only [energy]

/-- At zero activity the energy identity alone forces the axial entry
and the transverse contribution to vanish almost everywhere. -/
theorem zero_activity (hc : c.Admissible) (hf : IntegrableData μ c s)
    {E' : ℝ} (energy : E' = ∫ x, -(s x).phi c ∂μ) (stationary : E' = 0) :
    ∀ᵐ x ∂μ, (s x).phi c = 0 ∧ (s x).D33 = 0 ∧ (s x).residual = 0 := by
  have he : 0 < 3 * c.ext := mul_pos (by norm_num) hc.ext_pos
  have hp := hc.perp_pos
  have hnn (x : X) : 0 ≤ (s x).phi c :=
    (add_nonneg (mul_nonneg he.le (sq_nonneg _))
      (mul_nonneg hp.le (s x).residual_nonneg)).trans (transverse_floor hc _)
  rw [stationary, integral_neg] at energy
  have hzero := (integral_eq_zero_iff_of_nonneg hnn hf.diss).mp (by linarith only [energy])
  filter_upwards [hzero] with x hx
  change (s x).phi c = 0 at hx
  have hsum := (transverse_floor hc (s x)).trans_eq hx
  have h₁ := mul_nonneg he.le (sq_nonneg (s x).D33)
  have h₂ := mul_nonneg hp.le (s x).residual_nonneg
  have ha : (s x).D33 ^ 2 = 0 :=
    (mul_eq_zero.mp (show 3 * c.ext * (s x).D33 ^ 2 = 0 by
      linarith only [hsum, h₁, h₂])).resolve_left he.ne'
  have hr : c.perp * (s x).residual = 0 := by linarith only [hsum, h₁, h₂]
  exact ⟨hx, sq_eq_zero_iff.mp ha, (mul_eq_zero.mp hr).resolve_left hp.ne'⟩

/-- Optimize with the root mean square a of the axial entry, keeping the
sign of the activity in the energy balance. The a = 0 case needs no division. -/
theorem bounds_of_moments (hc : c.Admissible) {ζ m m₂ Φ Z : ℝ}
    (hbal : Φ = ζ * m) (hcs : m ^ 2 ≤ m₂)
    (hZ : 3 * m₂ ≤ Z) (hf : 3 * c.ext * m₂ + c.perp * (Z - 3 * m₂) ≤ Φ) :
    Φ ≤ dissipationBound c ζ ∧ Z ≤ enstrophyBound c ζ := by
  have hp := hc.perp_pos
  have he := hc.ext_pos
  have hfloor : 3 * c.ext * m₂ ≤ Φ :=
    le_trans (le_add_of_nonneg_right (mul_nonneg hp.le (sub_nonneg.mpr hZ))) hf
  refine ⟨active_dissipation_ceiling Φ ζ m m₂ c.ext he hbal hfloor hcs, ?_⟩
  let a := Real.sqrt m₂
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha₂ : a ^ 2 = m₂ := Real.sq_sqrt ((sq_nonneg m).trans hcs)
  have hm : |m| ≤ a := (Real.sqrt_sq_eq_abs m).symm.le.trans (Real.sqrt_le_sqrt hcs)
  have hwork : Φ ≤ |ζ| * a := by
    rw [hbal]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  have hmax : a ≤ |ζ| / (3 * c.ext) := by
    rcases ha.eq_or_lt with h | h
    · rw [← h]
      positivity
    · apply (le_div_iff₀ (by positivity : 0 < 3 * c.ext)).mpr
      apply le_of_mul_le_mul_right _ h
      calc
        a * (3 * c.ext) * a = 3 * c.ext * a ^ 2 := by ring
        _ ≤ |ζ| * a := by rw [ha₂]; exact hfloor.trans hwork
  have hquad : Z ≤ (|ζ| / c.perp) * a - 3 * (c.ext / c.perp - 1) * a ^ 2 := by
    calc
      Z ≤ (|ζ| * a - 3 * (c.ext - c.perp) * m₂) / c.perp := by
        apply (le_div_iff₀ hp).mpr
        linarith only [hf, hwork]
      _ = _ := by
        rw [ha₂]
        field_simp
  apply hquad.trans
  unfold enstrophyBound
  split
  next hb =>
    simpa only [sq_abs] using active_enstrophy_ceiling_high_ext |ζ| c.perp c.ext a hp hb
  next hb =>
    exact active_enstrophy_ceiling_low_ext ζ c.perp c.ext a hp he (lt_of_not_ge hb) ha hmax

/-- Theorem 4(b) for general local records. By the integrated Temam identity,
the second left side is the mean enstrophy of incompressible no-slip flows. -/
theorem bounds [IsProbabilityMeasure μ] (hc : c.Admissible) (hf : IntegrableData μ c s)
    {ζ E' : ℝ} (energy : E' = ∫ x, -(s x).phi c + ζ * (s x).D33 ∂μ)
    (stationary : E' = 0) :
    (∫ x, (s x).phi c ∂μ) ≤ dissipationBound c ζ ∧
    2 * (∫ x, (s x).Dsq ∂μ) ≤ enstrophyBound c ζ := by
  obtain ⟨hZ, hflo⟩ := averaged_floor hc hf
  exact bounds_of_moments hc (energy_balance hf energy stationary)
    (mean_sq_le hf.axial hf.axial_sq) hZ hflo

/-- Version with the mean squared curl on the left. For no-slip solenoidal
velocities in H¹₀, `temam` is the space-time average of the integrated
Temam identity. No pointwise equality between curl and strain is used. -/
theorem flow_bounds [IsProbabilityMeasure μ] (hc : c.Admissible) (hf : IntegrableData μ c s)
    (G : X → Mat) (hD : ∀ᵐ x ∂μ, symPart (G x) = (s x).matrix)
    (temam : Integrable (fun x => curlSq (G x)) μ ∧
      (∫ x, curlSq (G x) ∂μ) = 2 * ∫ x, frob (symPart (G x)) ∂μ)
    {ζ E' : ℝ} (energy : E' = ∫ x, -(s x).phi c + ζ * (s x).D33 ∂μ)
    (stationary : E' = 0) :
    (∫ x, (s x).phi c ∂μ) ≤ dissipationBound c ζ ∧
    (∫ x, curlSq (G x) ∂μ) ≤ enstrophyBound c ζ := by
  have heq : (∫ x, frob (symPart (G x)) ∂μ) = ∫ x, (s x).Dsq ∂μ := by
    apply integral_congr_ae
    filter_upwards [hD] with x hx
    rw [hx, Strain.frob_matrix]
  rw [temam.2, heq]
  exact bounds hc hf energy stationary

/-! ### Sharpness at constant matrices -/

/-- Axial entry a, in-plane shear p and out-of-plane shear q. The choice
of N cancels the molecular field, including for nonzero backflow coupling. -/
def trial (c : Leslie) (a p q : ℝ) : Strain :=
  ⟨-a / 2, -a / 2, a, p, q, 0, -(c.γ₂ * q) / c.γ₁, 0, by ring⟩

theorem trial_values (hc : c.Admissible) (a p q : ℝ) :
    let t := trial c a p q
    t.h₁ c = 0 ∧ t.h₂ c = 0 ∧
    t.phi c = 3 * c.ext * a ^ 2 + 4 * (c.M₃ * p ^ 2 + c.bf * q ^ 2) ∧
    t.residual = 4 * (p ^ 2 + q ^ 2) := by
  intro t
  have h₁ : t.h₁ c = 0 := by
    change c.γ₁ * (-(c.γ₂ * q) / c.γ₁) + c.γ₂ * q = 0
    rw [mul_div_cancel₀ _ hc.gamma_pos.ne', neg_add_cancel]
  have h₂ : t.h₂ c = 0 := by simp [t, trial, Strain.h₂]
  refine ⟨h₁, h₂, ?_, ?_⟩
  · rw [(dissipation_modes hc t).1, Strain.hsq, h₁, h₂]
    dsimp only [t, trial, Strain.plane, Strain.shear]
    ring
  · dsimp only [t, trial, Strain.residual, Strain.plane, Strain.shear]
    ring

/-- Put the entire transverse contribution r in a cheapest shear mode. -/
def leastCost (c : Leslie) (a r : ℝ) : Strain :=
  if c.M₃ ≤ c.bf then trial c a (Real.sqrt r / 2) 0
  else trial c a 0 (Real.sqrt r / 2)

theorem leastCost_values (hc : c.Admissible) (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    let t := leastCost c a r
    t.D33 = a ∧ t.h₁ c = 0 ∧ t.h₂ c = 0 ∧ t.residual = r ∧
    t.phi c = 3 * c.ext * a ^ 2 + c.perp * r := by
  have hu : 4 * (Real.sqrt r / 2) ^ 2 = r := by
    rw [div_pow, Real.sq_sqrt hr]
    ring
  dsimp only [leastCost]
  split
  next hb =>
    obtain ⟨h₁, h₂, hΦ, hR⟩ := trial_values hc a (Real.sqrt r / 2) 0
    refine ⟨rfl, h₁, h₂, ?_, ?_⟩
    · rw [hR, zero_pow two_ne_zero, add_zero, hu]
    · rw [hΦ, Leslie.perp, min_eq_left hb]
      linarith only [congrArg (c.M₃ * ·) hu]
  next hb =>
    obtain ⟨h₁, h₂, hΦ, hR⟩ := trial_values hc a 0 (Real.sqrt r / 2)
    refine ⟨rfl, h₁, h₂, ?_, ?_⟩
    · rw [hR, zero_pow two_ne_zero, zero_add, hu]
    · rw [hΦ, Leslie.perp, min_eq_right (le_of_not_ge hb)]
      linarith only [congrArg (c.bf * ·) hu]

/-- Any nonnegative transverse budget satisfying the scalar energy equation
is realized by a constant trace-free matrix with zero molecular field. -/
theorem realize (hc : c.Admissible) {ζ a r : ℝ} (hr : 0 ≤ r)
    (he : 3 * c.ext * a ^ 2 + c.perp * r = ζ * a) :
    let t := leastCost c a r
    Balanced c ζ t ∧ t.phi c = ζ * a ∧ 2 * frob t.matrix = 3 * a ^ 2 + r := by
  intro t
  obtain ⟨hd, h₁, h₂, hR, hΦ⟩ := leastCost_values hc a hr
  have hb : t.phi c = ζ * a := hΦ.trans he
  refine ⟨⟨t.symmetric, t.trace_zero, h₁, h₂, hb.trans (congrArg (ζ * ·) hd.symm)⟩, hb, ?_⟩
  rw [t.frob_matrix, t.split_sq]
  exact congrArg₂ (· + ·) (congrArg (fun b => 3 * b ^ 2) hd) hR

/-- Pure extension attains the dissipation ceiling for every admissible
material. Its strain also attains the low-extensional-viscosity ceiling. -/
theorem dissipation_attained (hc : c.Admissible) (ζ : ℝ) :
    let t := leastCost c (ζ / (3 * c.ext)) 0
    Balanced c ζ t ∧ t.phi c = dissipationBound c ζ ∧
    2 * frob t.matrix = ζ ^ 2 / (3 * c.ext ^ 2) := by
  have he := hc.ext_pos
  have hbal : 3 * c.ext * (ζ / (3 * c.ext)) ^ 2 + c.perp * 0 = ζ * (ζ / (3 * c.ext)) := by
    rw [mul_zero, add_zero]
    field_simp
  obtain ⟨hb, hΦ, hZ⟩ := realize hc le_rfl hbal
  refine ⟨hb, hΦ.trans ?_, hZ.trans ?_⟩
  · unfold dissipationBound
    ring
  · rw [add_zero]
    field_simp

/-- When the extensional viscosity is large, add the exact nonnegative
transverse strain left over at the vertex of the enstrophy parabola. -/
theorem high_enstrophy_attained (hc : c.Admissible) (ζ : ℝ) (h : 2 * c.perp ≤ c.ext) :
    let a := ζ / (6 * (c.ext - c.perp))
    let r := ζ ^ 2 * (c.ext - 2 * c.perp) / (12 * c.perp * (c.ext - c.perp) ^ 2)
    let t := leastCost c a r
    Balanced c ζ t ∧ 2 * frob t.matrix = ζ ^ 2 / (12 * c.perp * (c.ext - c.perp)) := by
  intro a r t
  have hp := hc.perp_pos
  have hd : 0 < c.ext - c.perp := by linarith only [h, hp]
  have hr : 0 ≤ r := by
    have := sub_nonneg.mpr h
    unfold r
    positivity
  have he : 3 * c.ext * a ^ 2 + c.perp * r = ζ * a := by
    unfold a r
    field_simp
    ring
  obtain ⟨hb, _, hZ⟩ := realize hc hr he
  refine ⟨hb, hZ.trans ?_⟩
  unfold a r
  field_simp
  ring

/-- Sharpness in Theorem 4(b) at the level of constant matrices. The two
optimizers need not coincide. Equality at the branch boundary is included. -/
theorem sharpness (hc : c.Admissible) (ζ : ℝ) :
    (∃ t : Strain, Balanced c ζ t ∧ t.phi c = dissipationBound c ζ) ∧
    (∃ t : Strain, Balanced c ζ t ∧ 2 * frob t.matrix = enstrophyBound c ζ) := by
  obtain ⟨hb, hΦ, hZ⟩ := dissipation_attained hc ζ
  refine ⟨⟨_, hb, hΦ⟩, ?_⟩
  unfold enstrophyBound
  split
  next h =>
    obtain ⟨hb', hZ'⟩ := high_enstrophy_attained hc ζ h
    exact ⟨_, hb', hZ'⟩
  next => exact ⟨_, hb, hZ⟩

/-- Constant records give genuine probability averages satisfying precisely
the integrability and stationary balance hypotheses of `bounds`. -/
theorem Balanced.constant {ζ : ℝ} {t : Strain} (hb : Balanced c ζ t)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    IntegrableData μ c (fun _ => t) ∧
    (0 : ℝ) = (∫ _x, -t.phi c + ζ * t.D33 ∂μ) ∧
    (∫ _x, t.phi c ∂μ) = t.phi c ∧ 2 * (∫ _x, t.Dsq ∂μ) = 2 * frob t.matrix := by
  refine ⟨⟨integrable_const _, integrable_const _, integrable_const _, integrable_const _⟩, ?_⟩
  simp [hb.balance, t.frob_matrix]

/-- With γ₁ = γ₂ = 1, the backflow viscosity is 1, below M₃ = 2.
At activities −14 and +14 the axial strain has opposite signs. The same
out-of-plane shear and N₁ = −1 give mean dissipation 14 and sharp mean
enstrophy 7 for each sign. -/
theorem signed_activity_example (μ : Measure X) [IsProbabilityMeasure μ]
    (ζ : ℝ) (hζ : ζ = -14 ∨ ζ = 14) :
    let b : Leslie := ⟨7, 0, 1, 4, -2, -1⟩
    let t := trial b (ζ / 14) 0 1
    b.Admissible ∧ Balanced b ζ t ∧ IntegrableData μ b (fun _ => t) ∧
    (0 : ℝ) = (∫ _x, -t.phi b + ζ * t.D33 ∂μ) ∧
    (∫ _x, t.phi b ∂μ) = 14 ∧ 14 < dissipationBound b ζ ∧
    2 * (∫ _x, t.Dsq ∂μ) = 7 ∧ enstrophyBound b ζ = 7 := by
  intro b t
  have ha : b.Admissible := by
    constructor <;> norm_num [b, Leslie.γ₁, Leslie.γ₂, Leslie.M₃, Leslie.ext, Leslie.bf]
  have hz : ζ ^ 2 = 196 := by rcases hζ with rfl | rfl <;> norm_num
  obtain ⟨h₁, h₂, hΦ, hR⟩ := trial_values ha (ζ / 14) 0 1
  have hp : t.phi b = 14 := by
    refine hΦ.trans ?_
    norm_num [b, Leslie.ext, Leslie.M₃, Leslie.bf, Leslie.γ₁, Leslie.γ₂, div_pow, hz]
  have hb : Balanced b ζ t := by
    refine ⟨t.symmetric, t.trace_zero, h₁, h₂, hp.trans ?_⟩
    change (14 : ℝ) = ζ * (ζ / 14)
    rw [← mul_div_assoc, ← sq, hz]
    norm_num
  obtain ⟨hf, he, hp', hZ⟩ := hb.constant μ
  refine ⟨ha, hb, hf, he, hp'.trans hp, ?_, hZ.trans ?_, ?_⟩
  · norm_num [dissipationBound, b, Leslie.ext, hz]
  · rw [t.frob_matrix, t.split_sq]
    change 3 * (ζ / 14) ^ 2 + (trial b (ζ / 14) 0 1).residual = 7
    rw [hR, div_pow, hz]
    norm_num
  · norm_num [enstrophyBound, b, Leslie.ext, Leslie.perp, Leslie.M₃, Leslie.bf,
      Leslie.γ₁, Leslie.γ₂, min_def, hz]

end Stationary
end Nematic
