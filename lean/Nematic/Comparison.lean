-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Frank
public import Nematic.Inputs.Published

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

variable {D : Body} {d : Director}

theorem constant_total_det (hd : d.H1 D) {c : Coord}
    (hstrong : ∀ᵐ x ∂D.σ, d.tr x = c) (hgreen : Published.ConstantTraceMinors D) :
    (∫ x, (d.jet x).det ∂D.μ) = 0 := by
  have hG (i l : Fin 3) : MemLp (fun x => d.G x i l) 2 D.μ := (hd.1 i).2.2.1 l
  have hp (i l a b : Fin 3) :
      Integrable (fun x => d.G x i l * d.G x a b) D.μ :=
    memLp_one_iff_integrable.mp ((hG i l).mul (hG a b))
  let M := fun i l x => d.G x i l * d.G x l i - d.G x i i * d.G x l l
  have hm (i l : Fin 3) : Integrable (M i l) D.μ :=
    (hp i l l i).sub (hp i i l l)
  have tr (i : Fin 3) : ∃ c, ∀ᵐ x ∂D.σ, (d.component i).tr x = c := by
    refine ⟨c i, ?_⟩
    filter_upwards [hstrong] with x hx
    exact congrFun hx i
  have hz (i l : Fin 3) : (∫ x, M i l x ∂D.μ) = 0 := by
    unfold M
    rw [integral_sub (hp _ _ _ _) (hp _ _ _ _)]
    exact sub_eq_zero.mpr (hgreen _ _ (hd.1 i) (hd.1 l) (tr i) (tr l) l i)
  have h : (∫ x, -2 * (d.jet x).det ∂D.μ) = 0 := by
    calc
      _ = ∫ x, ∑ i, ∑ l, M i l x ∂D.μ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [← (d.frame x).lab_null]
        change nullTerm (d.G x) = _
        simp only [nullTerm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          sq, Finset.sum_mul, Finset.mul_sum, M, Finset.sum_sub_distrib]
        exact congrArg (_ - ·) Finset.sum_comm
      _ = 0 := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => hm i l))]
        apply Finset.sum_eq_zero
        intro i _
        rw [integral_finsetSum _ (fun l _ => hm i l)]
        exact Finset.sum_eq_zero (fun l _ => hz i l)
  rw [integral_const_mul] at h
  linarith

theorem strong_coercivity (hd : d.H1 D) (hj : FiniteJet D.μ d.jet)
    (hstrong : d.strong D) (hgreen : Published.ConstantTraceMinors D) (s t k q : ℝ) :
    kmin s t k / 2 * d.grad D ≤ d.elastic D s t k q := by
  let r := kmin s t k
  have h1 : r ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : r ≤ t := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : r ≤ k := min_le_right _ _
  have hr : kpw s t k r = r := by
    unfold kpw
    rw [min_eq_left h3, min_eq_right (by linarith : r ≤ 2*t-r),
      min_eq_right (by linarith : r ≤ 2*s-r)]
  have h := Director.elastic_bound hj s t k r
  rw [hr] at h
  unfold Director.elastic
  rw [energy_shift hj s t k q r, constant_total_det hd (c := axial 1) hstrong hgreen, mul_zero, add_zero]
  exact h

theorem robin_bound (β : ℝ) (hb : 0 ≤ β) {f : Scalar} (hf : f.H1 D) :
    firstRobin D β * f.mass D ≤ f.cost D + β*f.wall D := by
  have hn (g : Scalar) : 0 ≤ g.cost D + β*g.wall D :=
    add_nonneg (g.cost_nonneg D) (mul_nonneg hb (g.wall_nonneg D))
  rcases (f.mass_nonneg D).eq_or_lt with h|h
  · rw [← h, mul_zero]
    exact hn _
  apply (le_div_iff₀ h).mp
  refine csInf_le ⟨0, ?_⟩ ⟨f, hf, h, rfl⟩
  rintro _ ⟨g, _, hg, rfl⟩
  exact div_nonneg (hn g) hg.le

/-- Strict positivity of the surplus forces all derivative and tilt costs to vanish
in an equality case. -/
theorem field_comparison (E G B X K W H lam : ℝ)
    (hG : 0 ≤ G) (hB : 0 ≤ B) (hX : 0 ≤ X) (hK : 0 < K) (hW : 0 ≤ W)
    (hE : K/2 * G ≤ E) (hr : K*lam*X ≤ K*G + W*B) (hh : H < K*lam) :
    (K*lam-H)/2*X ≤ E+W/2*B-H/2*X ∧ 0 ≤ E+W/2*B-H/2*X ∧
    (E+W/2*B-H/2*X = 0 → G = 0 ∧ W*B = 0) := by
  have hf : (K*lam-H)/2*X ≤ E+W/2*B-H/2*X := by linarith
  have hpos : 0 < (K*lam-H)/2 := by linarith
  refine ⟨hf, (mul_nonneg hpos.le hX).trans hf, ?_⟩
  intro he
  have hx : X = 0 := by
    by_contra! hn
    linarith [mul_pos hpos (lt_of_le_of_ne hX (Ne.symm hn))]
  rw [hx] at he
  have hw := mul_nonneg hW hB
  have hg := mul_nonneg hK.le hG
  have hz : K*G = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hz).resolve_left hK.ne', by linarith⟩

/-- The equal-volume comparison uses the verified Dirichlet result and an
explicit Robin input at positive surface strength. -/
theorem ball_comparison (D B : Body) (r : ℝ) (hr : 0 < r)
    (hΩ : IsOpen D.region) (hd : Bornology.IsBounded D.region)
    (hball : B.region = Metric.ball (0 : Space) r) (hv : volume B.region = volume D.region)
    (hrobin : Published.BosselDaners D B)
    (k p W : ℝ) (hk : 0 < k) (hp : 0 < p) (hW : 0 < W) :
    k * firstDirichlet B.region ≤ k * firstDirichlet D.region ∧
    p * firstRobin B (W/p) ≤ p * firstRobin D (W/p) := by
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hk.le
    rw [hball] at hv ⊢
    exact HubbardCoexistence.Phys.FaberKrahn.faber_krahn (d := 3) (by decide) _ _ hΩ hd hr hv
  · exact mul_le_mul_of_nonneg_left (hrobin r hr hball hv (W/p) (div_pos hW hp)) hp.le

end Nematic
