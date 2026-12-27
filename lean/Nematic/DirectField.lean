-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Sharpness

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology

namespace Nematic.Sharpness

variable {D : Body}

private theorem dirichletValues_nonneg {Ω : Set Space} {ν : Space → Coord} {r : ℝ}
    (hr : r ∈ dirichletValues Ω ν) : 0 ≤ r := by
  obtain ⟨_, _, hm, _, rfl⟩ := hr
  exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) hm.le

/-- The Dirichlet bound in the physical normalization follows directly
from the infimum over zero-trace Sobolev functions. -/
theorem Genuine.dirichlet_bound (hD : Genuine D) {f : Scalar} (hf : f.H1 D)
    (ht : ∀ᵐ x ∂D.σ, f.tr x = 0) :
    dirichletLambda D.region D.ν * f.mass D ≤ f.cost D := by
  rcases (f.mass_nonneg D).eq_or_lt with hm | hm
  · rw [← hm, mul_zero]
    exact f.cost_nonneg D
  unfold dirichletLambda
  refine (le_div_iff₀ hm).mp (csInf_le ⟨0, fun _ hr => dirichletValues_nonneg hr⟩ ?_)
  rw [hD.dirichlet_values]
  exact ⟨f, hf, hm, ht, rfl⟩

/-- The outward normal identity gives the constant scalar its unit trace. -/
theorem Genuine.oneScalar_H1 (hD : Genuine D) : oneScalar.H1 D := by
  have : IsFiniteMeasure D.μ := isFiniteMeasure_restrict.mpr hD.bounded.measure_lt_top.ne
  have : IsFiniteMeasure D.σ := hD.finite
  refine ⟨memLp_const _, memLp_const _, fun _ => MemLp.zero', ?_⟩
  intro φ hφ _ i
  simpa [oneScalar, Body.μ] using hD.outward φ (hφ.of_le (by simp)) i

/-- The vertical director is an admissible witness in both anchoring classes. -/
theorem Genuine.vertical_strong (hD : Genuine D) : vertical ∈ strongClass D := by
  refine ⟨⟨?_, ?_⟩, ?_, (vertical_uniform D).2⟩
  · intro i
    fin_cases i <;>
      simp [Director.component, vertical, Director.n, Frame.axis, Director.G, Frame.lab,
        Jet.matrix, axial, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      first | exact zero_scalar D | exact hD.oneScalar_H1
  · filter_upwards with x
    simp [vertical, axial]
  · constructor <;> exact MemLp.zero'

/-- The opposite constant sign satisfies the same Sobolev test directly
by the C¹ divergence formula, without using a composition theorem. -/
theorem Genuine.downward_weak (hD : Genuine D) : downward ∈ weakClass D := by
  have hm : (Scalar.mk (fun _ => -1) (fun _ _ => 0) (fun _ => -1)).H1 D := by
    have : IsFiniteMeasure D.μ := isFiniteMeasure_restrict.mpr hD.bounded.measure_lt_top.ne
    have : IsFiniteMeasure D.σ := hD.finite
    refine ⟨memLp_const _, memLp_const _, fun _ => MemLp.zero', ?_⟩
    intro φ hφ _ i
    simp [Body.μ, integral_neg, hD.outward φ (hφ.of_le (by simp)) i]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;>
      simp [Director.component, downward, Director.n, Director.G, tilted, oneScalar, tiltFrame,
        tiltJet, Frame.axis, Frame.lab, Jet.matrix, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      first | exact zero_scalar D | exact hm
  · filter_upwards with x
    simp [downward, tilted, oneScalar]
  · simp [downward, tilted, oneScalar, tiltJet]
    constructor <;> exact MemLp.zero'

private theorem uniform_of_zero_grad (hD : Genuine D) {d : Director}
    (hd : d.H1 D) (hj : FiniteJet D.μ d.jet) (ht : d.strong D) (hz : d.grad D = 0) :
    d.uniform D 1 := by
  have := hD.area_ne_zero
  have hn (i : Fin 3) : ∀ᵐ x ∂D.μ, d.n x i = axial 1 i := by
    have hc := le_antisymm ((Director.cost_le hd hj i).trans hz.le) (Scalar.cost_nonneg _ _)
    obtain ⟨c, hv, htr⟩ := hD.rigidity _ (hd.1 i) hc
    obtain ⟨x, hx, hy⟩ := (htr.and ht).exists
    have he : c = axial 1 i := hx.symm.trans (congrFun hy i)
    rw [← he]
    exact hv
  have hg : ∀ᵐ x ∂D.μ, (d.jet x).grad = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun x => (d.jet x).grad_nonneg))
      hj.grad).mp hz
  refine ⟨?_, ht⟩
  filter_upwards [ae_all_iff.mpr hn, hg] with x hx hxg
  exact ⟨funext hx, hxg⟩

/-- Strong anchoring with the zero-trace Rayleigh infimum as threshold. -/
theorem direct_strong_field (hD : Genuine D) {d : Director}
    (hd : d.H1 D) (hj : FiniteJet D.μ d.jet) (ht : d.strong D)
    (s t k q h : ℝ) (hs : 0 < s) (htw : 0 < t) (hk : 0 < k)
    (hh : h < kmin s t k * dirichletLambda D.region D.ν) :
    (kmin s t k * dirichletLambda D.region D.ν - h)/2 * (d.component 0).mass D ≤
      d.total D s t k q 0 h ∧
    0 ≤ d.total D s t k q 0 h ∧ (d.total D s t k q 0 h = 0 ↔ d.uniform D 1) := by
  have hk' : 0 < kmin s t k := lt_min (lt_min hs htw) hk
  have hx : ∀ᵐ x ∂D.σ, (d.component 0).tr x = 0 := by
    filter_upwards [ht] with x hx
    exact congrFun hx 0
  have hy := (hD.dirichlet_bound (hd.1 0) hx).trans (Director.cost_le hd hj 0)
  have hb : 0 ≤ d.wall D := by
    rw [Director.wall_eq hd]
    exact add_nonneg (Scalar.wall_nonneg _ _) (Scalar.wall_nonneg _ _)
  have hc := field_comparison _ _ _ _ _ 0 h _ (d.grad_nonneg D) hb
    ((d.component 0).mass_nonneg D) hk' le_rfl (strong_coercivity hd hj ht hD.minors s t k q)
    (by rw [zero_mul, add_zero, mul_assoc]; exact mul_le_mul_of_nonneg_left hy hk'.le) hh
  exact ⟨hc.1, hc.2.1, fun he => uniform_of_zero_grad hD hd hj ht (hc.2.2 he).1,
    fun hf => Director.uniform_energy 1 hf (by norm_num) _ _ _ _ _ _⟩

/-- Theorem 3(a) for genuine bodies, with both thresholds defined by
Sobolev Rayleigh quotients and no additional scalar assumptions. -/
theorem direct_minimizers (hD : Genuine D)
    (s t k q W h : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hq : 0 < q) (hqt : q < 2*min s t) (hW : 0 < W) :
    (h < kmin s t k * dirichletLambda D.region D.ν →
      IsLeast (fieldValues D (strongClass D) s t k q 0 h) 0 ∧
      ∀ d ∈ strongClass D, d.total D s t k q 0 h = 0 ↔ d.uniform D 1) ∧
    (h < kpw s t k q * robinLambda D.region D.ν (W/kpw s t k q) →
      IsLeast (fieldValues D (weakClass D) s t k q W h) 0 ∧
      (∃ d ∈ weakClass D, d.uniform D 1) ∧ (∃ d ∈ weakClass D, d.uniform D (-1)) ∧
      ∀ d ∈ weakClass D, d.total D s t k q W h = 0 ↔ d.uniform D 1 ∨ d.uniform D (-1)) := by
  have := hD.area_ne_zero
  have hv := hD.vertical_strong
  have he := Director.uniform_energy 1 (vertical_uniform D) (by norm_num)
  constructor
  · intro hh
    have hf (d : Director) (a : d ∈ strongClass D) :=
      (direct_strong_field hD a.1 a.2.1 a.2.2 s t k q h hs ht hk hh).2
    refine ⟨⟨⟨vertical, hv, he _ _ _ _ _ _⟩, ?_⟩, fun d a => (hf d a).2⟩
    rintro _ ⟨d, a, rfl⟩
    exact (hf d a).1
  · rw [hD.robin_eq]
    intro hh
    have hf (d : Director) (a : d ∈ weakClass D) :=
      (weak_field a.1 a.2 hD.rigidity s t k q W h hk hq hqt hW hh).2
    refine ⟨⟨⟨vertical, ⟨hv.1, hv.2.1⟩, he _ _ _ _ _ _⟩, ?_⟩,
      ⟨vertical, ⟨hv.1, hv.2.1⟩, vertical_uniform D⟩,
      ⟨downward, hD.downward_weak, downward_uniform D⟩, fun d a => (hf d a).2⟩
    rintro _ ⟨d, a, rfl⟩
    exact (hf d a).1

/-- A quotient strictly below the rescaled field suffices for instability.
One interior test ensures nonemptiness of the Sobolev class. -/
private theorem direct_strong_trial (hD : Genuine D) (hc : Published.Chain D)
    {K h : ℝ} (hk : 0 < K) (hh : K * dirichletLambda D.region D.ν < h) :
    ∃ d ∈ strongClass D, d.total D K K K K 0 h < 0 := by
  have hne : (dirichletValues D.region D.ν).Nonempty := by
    rw [hD.dirichlet_values]
    obtain ⟨u, hu, hu0⟩ := exists_test hD.isOpen hD.connected.nonempty
    refine ⟨_, testScalar u, testScalar_H1 hu, ?_, Eventually.of_forall (fun _ => rfl), rfl⟩
    rw [testScalar_mass hu]
    exact HubbardCoexistence.Phys.FreeDomain.l2Mass_pos hu hu0
  obtain ⟨r, hr, hrh⟩ := exists_lt_of_csInf_lt hne ((lt_div_iff₀' hk).mpr hh)
  rw [hD.dirichlet_values] at hr
  obtain ⟨f, hf, hm, ht, rfl⟩ := hr
  obtain ⟨d, hd, hs, hn⟩ := trial_instability (W := 0) (h := h)
    hc hk hf hm True (fun _ => ht) (by simpa using hrh)
  exact ⟨d, ⟨hd.1, hd.2, hs trivial⟩, hn⟩

/-- With equal constants both negative-energy intervals follow from the
Sobolev infima and the sine and cosine chain rule. -/
theorem direct_intervals (hD : Genuine D) (hc : Published.Chain D) {K W : ℝ}
    (hk : 0 < K) (hW : 0 < W) :
    negativeFields D (strongClass D) K 0 = Ioi (K * dirichletLambda D.region D.ν) ∧
    negativeFields D (weakClass D) K W = Ioi (K * robinLambda D.region D.ν (W/K)) := by
  have low (h : ℝ) := direct_minimizers hD K K K K W h hk hk hk hk
    (by rw [min_self]; linarith) hW
  simp only [kmin_equal, kpw_equal, hD.robin_eq] at low
  have hd0 : 0 ≤ dirichletLambda D.region D.ν :=
    Real.sInf_nonneg fun _ hr => dirichletValues_nonneg hr
  rw [hD.robin_eq]
  exact ⟨negativeFields_eq (mul_nonneg hk.le hd0)
      (fun h hh => ((low h).1 hh).1) (fun _ => direct_strong_trial hD hc hk),
    negativeFields_eq (mul_nonneg hk.le (robin_nonneg D (div_nonneg hW.le hk.le)))
      (fun h hh => ((low h).2 hh).1)
      (fun h => (variational_trials hD.isOpen hD.connected.nonempty hc hk W h).2)⟩

/-- The exact nonlinear onsets for equal constants in the physical
normalization, assuming only the scalar chain rule on a genuine body. -/
theorem direct_onsets (hD : Genuine D) (hc : Published.Chain D) {K W : ℝ}
    (hk : 0 < K) (hW : 0 < W) :
    onset D (strongClass D) K 0 = K * dirichletLambda D.region D.ν ∧
    onset D (weakClass D) K W = K * robinLambda D.region D.ν (W/K) := by
  obtain ⟨hs, hw⟩ := direct_intervals hD hc hk hW
  exact ⟨onset_of_interval hs, onset_of_interval hw⟩

end Nematic.Sharpness
