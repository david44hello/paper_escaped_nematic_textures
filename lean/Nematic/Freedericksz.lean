-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Comparison

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

variable {D : Body} {d : Director}

private theorem constant_director (hd : d.H1 D) (hj : FiniteJet D.μ d.jet)
    (hr : Published.Rigidity D) (hz : d.grad D = 0) :
    ∃ c : Coord, (∀ᵐ x ∂D.μ, d.n x = c ∧ (d.jet x).grad = 0) ∧
      ∀ᵐ x ∂D.σ, d.tr x = c := by
  have hzero : ∀ i, (d.component i).cost D = 0 := by
    intro i
    exact le_antisymm ((Director.cost_le hd hj i).trans hz.le) (Scalar.cost_nonneg _ _)
  choose c hval ht using fun i => hr (d.component i) (hd.1 i) (hzero i)
  have hgrad : ∀ᵐ x ∂D.μ, (d.jet x).grad = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun x => (d.jet x).grad_nonneg))
      hj.grad).mp hz
  refine ⟨c, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hval, hgrad] with x hx hg
    exact ⟨funext hx, hg⟩
  · filter_upwards [ae_all_iff.mpr ht] with x hx
    exact funext hx

private theorem strong_uniform [NeZero D.σ] (hd : d.H1 D) (hj : FiniteJet D.μ d.jet)
    (hr : Published.Rigidity D) (hz : d.grad D = 0) (ht : d.strong D) :
    d.uniform D 1 := by
  obtain ⟨c, h, htr⟩ := constant_director hd hj hr hz
  obtain ⟨x, hx, hy⟩ := (htr.and ht).exists
  rw [← hx, hy] at h
  exact ⟨h, ht⟩

private theorem weak_uniform [NeZero D.σ] (hd : d.H1 D) (hj : FiniteJet D.μ d.jet)
    (hr : Published.Rigidity D) (hz : d.grad D = 0) (hw : d.wall D = 0) :
    d.uniform D 1 ∨ d.uniform D (-1) := by
  obtain ⟨c, h, htr⟩ := constant_director hd hj hr hz
  rw [Director.wall_eq hd] at hw
  have h0 (i : Fin 3) (hi : i = 0 ∨ i = 1) : c i = 0 := by
    have hz' : (d.component i).wall D = 0 := by
      rcases hi with hi | hi <;> subst i <;>
        linarith [(d.component 0).wall_nonneg D, (d.component 1).wall_nonneg D]
    have hw0 : ∀ᵐ x ∂D.σ, (d.tr x i)^2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun _ => sq_nonneg _))
        (hd.1 i).2.1.integrable_sq).mp hz'
    obtain ⟨x, hx, hx0⟩ := (htr.and hw0).exists
    rw [hx] at hx0
    exact sq_eq_zero_iff.mp hx0
  have h1 := h0 0 (Or.inl rfl)
  have h2 := h0 1 (Or.inr rfl)
  have h3 : c 2 = 1 ∨ c 2 = -1 := by
    obtain ⟨x, hx, hu⟩ := (htr.and hd.2).exists
    rw [hx, h1, h2] at hu
    have hp : (c 2 - 1)*(c 2 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hp with p|p
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have ha : c = axial (c 2) := by
    funext i
    fin_cases i <;> simp [axial, h1, h2]
  have hf : d.uniform D (c 2) := by unfold Director.uniform; rw [← ha]; exact ⟨h, htr⟩
  rcases h3 with h3|h3
  · exact Or.inl (h3 ▸ hf)
  · exact Or.inr (h3 ▸ hf)

/-- Theorem 3(a), strong anchoring, with h equal to the susceptibility times the
field strength squared. Includes the equality case over arbitrary Sobolev directors. -/
theorem strong_field [NeZero D.σ] (hd : d.H1 D) (hj : FiniteJet D.μ d.jet)
    (ht : d.strong D) (hr : Published.Rigidity D) (hg : Published.ConstantTraceMinors D)
    (hray : Published.DirichletBound D)
    (s t k q h : ℝ) (hs : 0 < s) (htw : 0 < t) (hk : 0 < k)
    (hh : h < kmin s t k * firstDirichlet D.region) :
    (kmin s t k * firstDirichlet D.region - h)/2 * (d.component 0).mass D ≤
      d.total D s t k q 0 h ∧
    0 ≤ d.total D s t k q 0 h ∧ (d.total D s t k q 0 h = 0 ↔ d.uniform D 1) := by
  have hk' : 0 < kmin s t k := lt_min (lt_min hs htw) hk
  have hx : ∀ᵐ x ∂D.σ, (d.component 0).tr x = 0 := by
    filter_upwards [ht] with x hx
    exact congrFun hx 0
  have hy := (hray _ (hd.1 0) hx).trans (Director.cost_le hd hj 0)
  have hb : 0 ≤ d.wall D := by
    rw [Director.wall_eq hd]
    exact add_nonneg (Scalar.wall_nonneg _ _) (Scalar.wall_nonneg _ _)
  have ht' := field_comparison _ _ _ _ _ 0 h _ (d.grad_nonneg D) hb
    ((d.component 0).mass_nonneg D) hk' le_rfl (strong_coercivity hd hj ht hg s t k q)
    (by rw [zero_mul, add_zero, mul_assoc]; exact mul_le_mul_of_nonneg_left hy hk'.le) hh
  exact ⟨ht'.1, ht'.2.1, fun he => strong_uniform hd hj hr (ht'.2.2 he).1 ht,
    fun hf => Director.uniform_energy 1 hf (by norm_num) _ _ _ _ _ _⟩

/-- Theorem 3(a), Robin anchoring. No boundary regularity of the director beyond
its Sobolev trace is required. Equality below the threshold forces a global sign. -/
theorem weak_field [NeZero D.σ] (hd : d.H1 D) (hj : FiniteJet D.μ d.jet)
    (hr : Published.Rigidity D) (s t k q W h : ℝ)
    (hk : 0 < k) (hq : 0 < q) (hqt : q < 2*min s t) (hW : 0 < W)
    (hh : h < kpw s t k q * firstRobin D (W/kpw s t k q)) :
    (kpw s t k q * firstRobin D (W/kpw s t k q)-h)/2 * (d.component 0).mass D ≤
      d.total D s t k q W h ∧
    0 ≤ d.total D s t k q W h ∧
    (d.total D s t k q W h = 0 ↔ d.uniform D 1 ∨ d.uniform D (-1)) := by
  let p := kpw s t k q
  have hp : 0 < p := kpw_pos _ _ _ _ hk hq hqt
  have hw1 := (d.component 1).wall_nonneg D
  have hw0 := (d.component 0).wall_nonneg D
  have hwal : 0 ≤ d.wall D := by rw [Director.wall_eq hd]; exact add_nonneg hw0 hw1
  have hy := robin_bound (W/p) (div_nonneg hW.le hp.le) (hd.1 0)
  have hcomp : p * firstRobin D (W/p) * (d.component 0).mass D ≤ p*d.grad D + W*d.wall D := by
    rw [mul_assoc, Director.wall_eq hd]
    apply le_trans (mul_le_mul_of_nonneg_left hy hp.le)
    rw [mul_add, ← mul_assoc p (W/p), mul_div_cancel₀ _ hp.ne']
    exact add_le_add (mul_le_mul_of_nonneg_left (Director.cost_le hd hj 0) hp.le)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hw1) hW.le)
  have ht' := field_comparison _ _ _ _ _ W h _ (d.grad_nonneg D) hwal
    ((d.component 0).mass_nonneg D) hp hW.le (Director.elastic_bound hj s t k q) hcomp hh
  refine ⟨ht'.1, ht'.2.1, ?_, ?_⟩
  · intro he
    obtain ⟨hz, hw⟩ := ht'.2.2 he
    exact weak_uniform hd hj hr hz ((mul_eq_zero.mp hw).resolve_left hW.ne')
  · rintro (hf|hf)
    · exact Director.uniform_energy 1 hf (by norm_num) _ _ _ _ _ _
    · exact Director.uniform_energy (-1) hf (by norm_num) _ _ _ _ _ _

end Nematic
