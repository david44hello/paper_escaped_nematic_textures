-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.SpectralParts

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic
namespace Spectral

/-! The two matrix indices in Q and dQ are laboratory indices throughout. -/

def minor (J : CoreJet) (i j k : Fin 3) : ℝ :=
  J.dQ i j k * J.dQ j i k - J.dQ j j k * J.dQ i i k

theorem contraction (J : CoreJet) :
    J.mixed - J.divSq = ∑ i, ∑ j, ∑ k, minor J i j k := by
  simp only [minor, Finset.sum_sub_distrib, CoreJet.mixed, CoreJet.divSq,
    pow_two, Finset.sum_mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _

variable {D : Body} {J : Space → CoreJet} {fB : Mat → ℝ} {feq L₂ L₃ : ℝ}
  {B : LatticeBasis} {T : Space → Mat} {R : Space → Fin 3 → Mat}

theorem integral_triple {μ : Measure Space} {u : Fin 3 → Fin 3 → Fin 3 → Space → ℝ}
    (h : ∀ i j k, Integrable (u i j k) μ) :
    (∫ x, ∑ i, ∑ j, ∑ k, u i j k x ∂μ) =
      ∑ i, ∑ j, ∑ k, ∫ x, u i j k x ∂μ := by
  have h₁ (i j) := integrable_finsetSum Finset.univ fun k _ => h i j k
  have h₂ (i) := integrable_finsetSum Finset.univ fun j _ => h₁ i j
  rw [integral_finsetSum _ (fun i _ => h₂ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h₁ i j)]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ (fun k _ => h i j k)

theorem product_integrable (h : Field D J) (i j k a b c : Fin 3) :
    Integrable (fun x => (J x).dQ i j k * (J x).dQ a b c) D.μ :=
  memLp_one_iff_integrable.mp ((h.gradient i j k).mul (h.gradient a b c))

theorem integral_contraction (h : Field D J) (hd : Core.Data D.μ J fB feq) :
    (∫ x, (J x).mixed ∂D.μ) - (∫ x, (J x).divSq ∂D.μ) =
      ∑ i, ∑ j, ∑ k, ∫ x, minor (J x) i j k ∂D.μ := by
  rw [← integral_sub hd.integrable_mixed hd.integrable_divSq]
  simp only [contraction]
  exact integral_triple (u := fun i j k x => minor (J x) i j k) fun i j k =>
    (product_integrable h i j k j i k).sub (product_integrable h j j k i i k)

theorem integral_minor (h : Field D J) (i j k : Fin 3) :
    (∫ x, minor (J x) i j k ∂D.μ) = (∫ x, (J x).dQ i j k * (J x).dQ j i k ∂D.μ) -
      (∫ x, (J x).dQ j j k * (J x).dQ i i k ∂D.μ) :=
  integral_sub (product_integrable h i j k j i k) (product_integrable h j j k i i k)

theorem identity_of_exchange (h : Field D J) (hd : Core.Data D.μ J fB feq)
    (he : ∀ i j k, (∫ x, (J x).dQ i j k * (J x).dQ j i k ∂D.μ) =
      ∫ x, (J x).dQ j j k * (J x).dQ i i k ∂D.μ) : WeakIdentity D J := by
  unfold WeakIdentity
  apply sub_eq_zero.mp
  rw [integral_contraction h hd]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => ?_
  rw [integral_minor h, he i j k, sub_self]

theorem dirichlet (h : Field D J) (hd : Core.Data D.μ J fB feq)
    (density : DirichletDensity D) (h₀ : Dirichlet D J) : WeakIdentity D J := by
  obtain ⟨T, A, ht, ha⟩ := h₀
  refine identity_of_exchange h hd fun i j k => (h.weak j k).exchange_zero
    (density _ (ht i k) ⟨A i k, ?_⟩) i j
  exact ha.mono fun x hx => congrArg (fun M : Mat => M i k) hx

theorem periodic (h : Field D J) (hd : Core.Data D.μ J fB feq)
    (density : PeriodicDensity D B) (hp : Cell D J B) : WeakIdentity D J :=
  identity_of_exchange h hd fun i j k => (h.weak j k).exchange_periodic
    (hp j k) (density _ _ (h.weak i k) (hp i k)) i j

/-- Each scalar Green boundary term before antisymmetrization. -/
def wall (D : Body) (T : Space → Mat) (R : Space → Fin 3 → Mat)
    (i j k : Fin 3) (x : Space) : ℝ :=
  T x j k * R x j i k * D.ν x i - T x j k * R x i i k * D.ν x j

theorem wall_sum (D : Body) (T : Space → Mat) (R : Space → Fin 3 → Mat) (x : Space) :
    flux D T R x = ∑ i, ∑ j, ∑ k, wall D T R i j k x := by
  unfold flux wall
  simp only [mul_comm (D.ν x _), sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]

variable [IsFiniteMeasure D.μ]

theorem wall_minor (h : Field D J) (ho : IsOpen D.region) (green : Green D)
    (h₂ : Second D J T R) (i j k : Fin 3) :
    Integrable (wall D T R i j k) D.σ ∧
    (∫ x, minor (J x) i j k ∂D.μ) = ∫ x, wall D T R i j k x ∂D.σ := by
  obtain ⟨H, hH⟩ := (h₂ i k).2
  have hc := (h.weak i k).commute ho (H := H) (fun a => (hH a).1) j i
  have h₁ := green _ _ (h₂ j k).1 (hH j).2 i
  have h₀ := green _ _ (h₂ j k).1 (hH i).2 j
  refine ⟨h₁.1.sub h₀.1, ?_⟩
  have he : (∫ x, (J x).Q j k * H j x i ∂D.μ) =
      ∫ x, (J x).Q j k * H i x j ∂D.μ :=
    integral_congr_ae (hc.mono fun x hx => congrArg ((J x).Q j k * ·) hx)
  rw [integral_minor h]
  refine Eq.trans ?_ (integral_sub h₁.1 h₀.1).symm
  rw [← h₁.2, ← h₀.2]
  dsimp only [component]
  rw [he, add_sub_add_right_eq_sub]

theorem flux_formula (h : Field D J) (hd : Core.Data D.μ J fB feq)
    (ho : IsOpen D.region) (green : Green D) (h₂ : Second D J T R) :
    (∫ x, (J x).mixed ∂D.μ) - (∫ x, (J x).divSq ∂D.μ) = ∫ x, flux D T R x ∂D.σ := by
  rw [integral_contraction h hd]
  simp only [wall_sum]
  rw [integral_triple (u := wall D T R) (fun i j k => (wall_minor h ho green h₂ i j k).1)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => (wall_minor h ho green h₂ i j k).2

theorem regime (h : Field D J) (hd : Core.Data D.μ J fB feq) (hc : Conditions D J L₂ L₃) :
    Core.Regime D.μ J L₂ L₃ := by
  rcases hc with h₁ | ⟨h₂₃, hb⟩
  · exact .inl h₁
  refine .inr ⟨h₂₃, ?_⟩
  cases hb with
  | constant density trace => exact dirichlet h hd density trace
  | periodic _ density cell => exact periodic h hd density cell
  | vanishing _ _ ho green second zero =>
    exact sub_eq_zero.mp ((flux_formula h hd ho green second).trans zero)
  | weak identity => exact identity

end Spectral
end Nematic
