-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Current
public import Nematic.ScalarRatio
public import Nematic.JetRatio

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped InnerProductSpace
open Flux

/-- A finite list of signed charges. Multiplicities are allowed. -/
structure Charges where
  size : ℕ
  a : Fin size → Space
  d : Fin size → ℤ

def Charges.eval (c : Charges) (f : Space → ℝ) : ℝ :=
  ∑ i, (c.d i : ℝ) * f (c.a i)

def Charges.moment (c : Charges) : Space :=
  ∑ i, (c.d i : ℝ) • c.a i

def Charges.neutral (c : Charges) : Prop := ∑ i, c.d i = 0

def Charges.length (c : Charges) : ℝ :=
  sSup {v : ℝ | ∃ f : Space → ℝ, LipschitzWith 1 f ∧ v = c.eval f}

/-- The charge identity tested against one-Lipschitz functions on Euclidean space.
It integrates the current over the body and uses the almost-everywhere differential
of the test function there. It imposes no condition on exterior values. -/
def Published.ChargeTest (D : Body) (d : Director) (c : Charges) : Prop :=
  ∀ f : Space → ℝ, LipschitzWith 1 f →
    ∃ g : Space → Space, (∀ᵐ x ∂D.μ, ‖g x‖ ≤ 1) ∧
      (∀ᵐ x ∂D.μ, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
      Integrable (fun x => ⟪g x, current d x⟫_ℝ) D.μ ∧
      (∫ x, ⟪g x, current d x⟫_ℝ ∂D.μ) = -(4*π)*c.eval f

/-- Theorem 1(c), including attainment by an actual six-entry gradient. -/
theorem ratio_exact (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hq : q ∈ Icc 0 (2*min s t)) :
    (∀ j : Jet, ratio (min s t) k q * j.mass ≤ j.energy s t k q) ∧
    IsLeast {r : ℝ | ∃ j : Jet, 0 < j.mass ∧ r = j.energy s t k q / j.mass}
      (ratio (min s t) k q) :=
  jet_ratio_min s t k q _ hs ht hk hq (ratio_nonneg _ _ _ (lt_min hs ht) hk hq)
    (scalar_ratio_min _ _ _ (lt_min hs ht) hk hq)

theorem ratio_at_center (m k : ℝ) (hm : 0 < m) (hk : 0 < k) :
    ratio m k m = min m (√(m*k)) := by
  unfold ratio
  by_cases h : k < m
  · have ht : √(m*k) ≤ m := by
      rw [Real.sqrt_le_iff]
      exact ⟨hm.le, by nlinarith⟩
    rw [if_pos ⟨h, by simpa using sub_pos.mpr h⟩, min_eq_right ht]
    simp
  · have ht : m ≤ √(m*k) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    rw [if_neg (fun a => h a.1), min_eq_left ht, show 2*m-m = m by ring, min_self]

theorem ratio_max (m k : ℝ) (hm : 0 < m) (hk : 0 < k) :
    IsGreatest (ratio m k '' Icc 0 (2*m)) (min m (√(m*k))) := by
  refine ⟨⟨m, ⟨hm.le, by linarith⟩, ratio_at_center m k hm hk⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have h := (scalar_ratio_min _ _ _ hm hk hq).2
  have point (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) :
      ratio m k q ≤ weightW m k u + (m-q)*u := h ⟨u, hu, rfl⟩
  have w : weightW m k 1 = m := by
    unfold weightW
    rw [show m * (k + (m-k)*1^2) = m^2 by ring, Real.sqrt_sq hm.le]
  have w' : weightW m k (-1) = m := by simpa [weightW] using w
  apply le_min
  · have p := point 1 (by constructor <;> norm_num)
    have n := point (-1) (by constructor <;> norm_num)
    linarith
  · simpa [weightW] using point 0 (by constructor <;> norm_num)

theorem connection_bound {D : Body} {d : Director} {c : Charges}
    (hj : FiniteJet D.μ d.jet) (htest : Published.ChargeTest D d c) :
    4*π*c.length ≤ ∫ x, (d.jet x).mass ∂D.μ := by
  have hp : 0 < 4*π := by positivity
  apply (le_div_iff₀' hp).mp
  unfold Charges.length
  apply csSup_le
  · exact ⟨_, (fun _ => 0), (LipschitzWith.const 0).weaken (by simp), rfl⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨g, hg, _, hi, he⟩ := htest f hf
  apply (le_div_iff₀' hp).mpr
  have h : (∫ x, -⟪g x, current d x⟫_ℝ ∂D.μ) ≤ ∫ x, (d.jet x).mass ∂D.μ := by
    apply integral_mono_ae hi.neg (mass_integrable hj)
    filter_upwards [hg] with x hx
    change -⟪g x, current d x⟫_ℝ ≤ _
    rw [← norm_current]
    exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hx))
  rw [integral_neg, he] at h
  linarith

/-- The finite-system bound with the dual connection length in the paper.
The original saddle-splay coefficient need not itself satisfy the positivity bound. -/
theorem connections {D : Body} {d : Director} {c : Charges}
    (hj : FiniteJet D.μ d.jet) (htest : Published.ChargeTest D d c)
    (hn : (∫ x, (d.jet x).det ∂D.μ) = 0)
    (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    let m := min s t
    IsGreatest (ratio m k '' Icc 0 (2*m)) (min m (√(m*k))) ∧
    4*π*min m (√(m*k))*c.length ≤ d.elastic D s t k q := by
  intro m
  have hm : 0 < m := lt_min hs ht
  refine ⟨ratio_max m k hm hk, ?_⟩
  have hl := connection_bound hj htest
  have hq : m ∈ Icc 0 (2*m) := ⟨hm.le, by linarith⟩
  have h := integral_mono ((mass_integrable hj).const_mul (ratio m k m))
      (hj.energy s t k m) (fun x => (ratio_exact s t k m hs ht hk hq).1 (d.jet x))
  rw [integral_const_mul, ratio_at_center _ _ hm hk] at h
  unfold Director.elastic
  rw [energy_shift hj s t k q m, hn, mul_zero, add_zero]
  apply le_trans _ h
  have h0 : 0 ≤ min m (√(m*k)) := le_min hm.le (Real.sqrt_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hl h0]

/-- A pair of opposite unit charges. -/
def pair (p n : Space) : Charges := ⟨2, ![p,n], ![1,-1]⟩

theorem pair_moment (p n : Space) : (pair p n).neutral ∧ (pair p n).moment = p-n := by
  change (∑ i : Fin 2, (![1,-1] : Fin 2 → ℤ) i) = 0 ∧
    (∑ i : Fin 2, (((![1,-1] : Fin 2 → ℤ) i) : ℝ) • ![p,n] i) = p-n
  simp [Fin.sum_univ_two, sub_eq_add_neg]

end Nematic
