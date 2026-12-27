-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.ColloidEnergy

@[expose] public section

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Real Topology ContDiff
namespace Nematic
namespace Colloid

/-! Topological part of Step 2.2. We use boundary degree on bounded open
sets. In particular no degree of an exterior region, no sum of charges
and no flux balance for the given punctured domain are input data. -/

/-- The two classical surface theorems in separate normalizations. -/
structure GaussBonnet (deg : Degree) (P : Surface) (g : ℕ) : Prop where
  areaFormula : 4 * π * (deg.val P.body.region P.body.ν : ℝ) = ∫ x, P.gauss x ∂P.body.σ
  total : (∫ x, P.gauss x ∂P.body.σ) = 2 * π * (2 - 2 * (g : ℝ))

variable {deg : Degree} {P : Surface} {d : Director} {A : Finset Space}
  {charge : Space → ℤ} {g : ℕ}

theorem normal_degree (hg : GaussBonnet deg P g) :
    deg.val P.body.region P.body.ν = 1 - (g : ℤ) := by
  have h : (deg.val P.body.region P.body.ν : ℝ) = 1 - (g : ℝ) := by
    apply mul_left_cancel₀ (show 4 * π ≠ 0 by positivity)
    rw [hg.areaFormula, hg.total]
    ring
  exact_mod_cast h

theorem unit (d : Director) : UnitMap d.n := fun x => (d.frame x).unit

/-- An intermediate domain covers just the particle and defects in B.
All unprocessed defects lie strictly outside its closure. -/
structure Cover (P : Surface) (A B : Finset Space) (U : Set Space) : Prop where
  open_set : IsOpen U
  bounded : Bornology.IsBounded U
  includes : P.body.region ⊆ U
  inside : ∀ a ∈ B, a ∈ U
  outside : ∀ a ∈ A, a ∉ B → a ∉ closure U

theorem Cover.regular {B : Finset Space} {U : Set Space} (h : Cover P A B U) :
    frontier U ⊆ P.body.regionᶜ \ (A : Set Space) := by
  intro x hx
  rw [frontier, h.open_set.interior_eq] at hx
  refine ⟨fun hp => hx.2 (h.includes hp), fun ha => ?_⟩
  exact h.outside x ha (fun hb => hx.2 (h.inside x hb)) hx.1

/-- Pick a small disjoint ball using only the local degree at its center.
The finite set of *other* defects is closed. -/
theorem add_ball (hl : LocalDegrees deg d A charge) {B : Finset Space} {U : Set Space}
    (h : Cover P A B U) {a : Space} (ha : a ∈ A) (hb : a ∉ B) :
    ∃ r : ℝ, Disjoint (closure U) (closure (ball a r)) ∧
      Cover P A (insert a B) (U ∪ ball a r) ∧ deg.val (ball a r) d.n = charge a := by
  classical
  let F := closure U ∪ (↑(A.erase a) : Set Space)
  have hc : IsClosed F := isClosed_closure.union (A.erase a).finite_toSet.isClosed
  have ho : a ∈ Fᶜ := by
    rintro (hx | hx)
    · exact h.outside a ha hb hx
    · exact Finset.notMem_erase a A hx
  obtain ⟨ε, he, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hc.isOpen_compl.mem_nhds ho)
  obtain ⟨r, hr, hdeg⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT he)).and (hl a ha)).exists
  have hcl : closure (ball a r) ⊆ Fᶜ :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_closedBall hr.2).trans hsub)
  refine ⟨r, disjoint_left.mpr (fun _ hu hv => hcl hv (Or.inl hu)), ?_, hdeg⟩
  refine ⟨h.open_set.union isOpen_ball, h.bounded.union isBounded_ball,
    h.includes.trans subset_union_left, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr (mem_ball_self hr.1)
    · exact Or.inl (h.inside x hx)
  · intro x hx hn
    rw [closure_union]
    rintro (hu | hv)
    · exact h.outside x hx (fun hB => hn (Finset.mem_insert_of_mem hB)) hu
    · exact hcl hv (Or.inr (Finset.mem_erase.mpr
        ⟨fun heq => hn (Finset.mem_insert.mpr (Or.inl heq)), hx⟩))

theorem cover_degree (hn : Texture P d A) (hl : LocalDegrees deg d A charge)
    (B : Finset Space) (hb : B ⊆ A) :
    ∃ U, Cover P A B U ∧
      deg.val U d.n = deg.val P.body.region d.n + ∑ a ∈ B, charge a := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨P.body.region, ⟨P.open_region, P.bounded, Subset.rfl, by simp,
      fun a ha _ => hn.defects a ha⟩, by simp⟩
  | @insert a B ha ih =>
    obtain ⟨U, hu, hdeg⟩ := ih (Finset.subset_insert a B |>.trans hb)
    obtain ⟨r, hd, hv, hr⟩ := add_ball hl hu (hb (Finset.mem_insert_self a B)) ha
    refine ⟨_, hv, ?_⟩
    rw [deg.add hu.open_set hu.bounded isOpen_ball isBounded_ball hd (unit d)
      (hn.continuous.mono hv.regular), hdeg, hr, Finset.sum_insert ha]
    ring

/-- Excision to a far sphere proves the signed charge identity, before
using any curvature information. -/
theorem charge_balance (hn : Texture P d A) (hl : LocalDegrees deg d A charge) :
    (∑ a ∈ A, charge a) = -deg.val P.body.region P.body.ν := by
  obtain ⟨U, h, hdeg⟩ := cover_degree hn hl A (Finset.Subset.refl A)
  obtain ⟨K, hK, v, hv⟩ := hn.far
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_ball (0 : Space)).mp
    (h.bounded.closure.union hK.isBounded)
  have hs : closure U ⊆ ball (0 : Space) r := subset_union_left.trans hr
  have hsame : deg.val (ball (0 : Space) r) d.n = deg.val U d.n := by
    apply deg.annulus h.open_set isOpen_ball isBounded_ball hs (unit d)
    apply hn.continuous.mono
    exact fun x hx => ⟨fun hp => hx.2 (h.includes hp), fun ha => hx.2 (h.inside x ha)⟩
  have heq : EqOn d.n (fun _ => v) (frontier (ball (0 : Space) r)) := by
    intro x hx
    rw [frontier, isOpen_ball.interior_eq] at hx
    exact hv x (fun hk => hx.2 (hr (Or.inr hk)))
  rw [deg.congr heq, deg.constant, hdeg, deg.congr hn.anchored] at hsame
  omega

theorem charge_sum (hn : Texture P d A) (hl : LocalDegrees deg d A charge)
    (hg : GaussBonnet deg P g) : (∑ a ∈ A, charge a) = (g : ℤ) - 1 := by
  rw [charge_balance hn hl, normal_degree hg]
  ring

end Colloid
end Nematic
