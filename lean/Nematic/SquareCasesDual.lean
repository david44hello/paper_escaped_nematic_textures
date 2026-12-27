-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Connections
public import Mathlib.Data.Set.Finite.List

@[expose] public section

noncomputable section
open Set

namespace Nematic.Sphere

/-! The finite matching duality needed to identify the Euclidean pairing
length of Section 8 with the Lipschitz supremum in Theorem 1(c).

Given a minimizing matching, let w i j be the extra length incurred by
moving the endpoint of edge i to that of edge j. Every simple cycle has
nonnegative cost. Minimum path costs d i therefore satisfy d i ≤ w i j + d j.
The minimum of the functions z ↦ dist z (y i) + d i attains the dual bound. -/

/-- Split each integer charge into unit copies. Neutrality makes the two
index sets equinumerous. This preserves the action on every scalar test. -/
theorem exists_unit_lists {c : Charges} (hc : c.neutral) :
    ∃ (n : ℕ) (x y : Fin n → Space), ∀ f : Space → ℝ,
      c.eval f = ∑ i, (f (x i) - f (y i)) := by
  let P := Σ i : Fin c.size, Fin (c.d i).toNat
  let N := Σ i : Fin c.size, Fin (-c.d i).toNat
  have hd (i : Fin c.size) : ((c.d i).toNat : ℤ) - ((-c.d i).toNat : ℤ) = c.d i := by
    omega
  have he : (∑ i, ((c.d i).toNat : ℤ)) = ∑ i, ((-c.d i).toNat : ℤ) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [hd]
    exact hc
  have hcard : Fintype.card P = Fintype.card N := by
    simp only [P, N, Fintype.card_sigma, Fintype.card_fin]
    exact_mod_cast he
  let ep := Fintype.equivFin P
  let en := Fintype.equivFinOfCardEq hcard.symm
  refine ⟨Fintype.card P, fun i => c.a (ep.symm i).1, fun i => c.a (en.symm i).1, ?_⟩
  intro f
  rw [Finset.sum_sub_distrib, ← Equiv.sum_comp ep (fun i => f (c.a (ep.symm i).1)),
    ← Equiv.sum_comp en (fun i => f (c.a (en.symm i).1))]
  simp only [Equiv.symm_apply_apply, P, N, Fintype.sum_sigma, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_mul]
  exact congrArg (fun t : ℝ => t * f (c.a i)) (by exact_mod_cast (hd i).symm)

variable {ι : Type*}

/-- Cost of following a list of vertices starting at i. -/
private def walkCost (w : ι → ι → ℝ) (i : ι) : List ι → ℝ
  | [] => 0
  | j :: l => w i j + walkCost w j l

private theorem walkCost_split (w : ι → ι → ℝ) (i j : ι) (l r : List ι) :
    walkCost w i (l ++ j :: r) = walkCost w i (l ++ [j]) + walkCost w j r := by
  induction l generalizing i with
  | nil => simp [walkCost]
  | cons a l ih => simp [walkCost, ih, add_assoc]

private theorem walkCost_sum [DecidableEq ι] (w : ι → ι → ℝ) (σ : Equiv.Perm ι)
    (i j : ι) (l : List ι) (hd : (i :: l).Nodup)
    (hs : ∀ n (h : n < l.length),
      σ ((i :: l)[n]'(Nat.lt_succ_of_lt h)) = (i :: l)[n+1]'(Nat.succ_lt_succ h))
    (he : σ (i :: l)[l.length] = j) :
    walkCost w i (l ++ [j]) = ∑ a ∈ (i :: l).toFinset, w a (σ a) := by
  induction l generalizing i with
  | nil => simpa [walkCost] using congrArg (w i) he.symm
  | cons a l ih =>
    have hi : σ i = a := hs 0 (Nat.succ_pos _)
    have htail : ∀ n (h : n < l.length),
        σ ((a :: l)[n]'(Nat.lt_succ_of_lt h)) = (a :: l)[n+1]'(Nat.succ_lt_succ h) :=
      fun n h => hs (n+1) (Nat.succ_lt_succ h)
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hd.notMem), hi,
      List.cons_append, walkCost, ih a hd.of_cons htail he]

variable [Fintype ι]

/-- A simple cycle rearranges the matched endpoints by a permutation. -/
private theorem cycle_nonneg (w : ι → ι → ℝ) (hdiag : ∀ i, w i i = 0)
    (hopt : ∀ σ : Equiv.Perm ι, 0 ≤ ∑ i, w i (σ i))
    (i : ι) (l : List ι) (hd : (i :: l).Nodup) : 0 ≤ walkCost w i (l ++ [i]) := by
  classical
  let σ := (i :: l).formPerm
  rw [walkCost_sum w σ i i l hd
    (fun n hn => List.formPerm_apply_lt_getElem _ hd n (Nat.succ_lt_succ hn))
    (List.formPerm_apply_getElem_length _ _)]
  rw [Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => ?_)]
  · exact hopt σ
  · have h : a ∉ i :: l := by simpa using ha
    rw [show σ a = a from List.formPerm_apply_of_notMem h, hdiag]

/-- Minimize over simple paths, which form a finite set. Prepending an edge
either gives another simple path or closes a cycle of nonnegative cost. -/
private theorem exists_potential (w : ι → ι → ℝ) (hdiag : ∀ i, w i i = 0)
    (hopt : ∀ σ : Equiv.Perm ι, 0 ≤ ∑ i, w i (σ i)) :
    ∃ d : ι → ℝ, ∀ i j, d i ≤ w i j + d j := by
  classical
  have hmin (i : ι) : ∃ l : List ι, (i :: l).Nodup ∧
      ∀ r : List ι, (i :: r).Nodup → walkCost w i l ≤ walkCost w i r := by
    have hfin : {l : List ι | (i :: l).Nodup}.Finite :=
      (List.finite_length_le ι (Fintype.card ι)).subset fun _ h =>
        (List.nodup_cons.mp h).2.length_le_card
    exact Set.exists_min_image _ (walkCost w i) hfin ⟨[], by simp⟩
  choose path hd hleast using hmin
  refine ⟨fun i => walkCost w i (path i), fun i j => ?_⟩
  change walkCost w i (path i) ≤ walkCost w i (j :: path j)
  by_cases hi : i ∈ j :: path j
  · obtain ⟨l, r, he⟩ := List.append_of_mem hi
    have hn := hd j
    rw [he] at hn ⊢
    have hp : (i :: l).Nodup := by
      rw [← List.singleton_append, List.nodup_append_comm]
      exact (show (l ++ [i] ++ r).Nodup by simpa using hn).of_append_left
    rw [walkCost_split]
    exact (hleast i r hn.of_append_right).trans
      (le_add_of_nonneg_left (cycle_nonneg w hdiag hopt i l hp))
  · exact hleast i _ (List.nodup_cons.mpr ⟨hi, hd j⟩)

/-- A minimum Euclidean matching admits a single 1-Lipschitz test saturating
each of its edges. The negative sites are indexed in their matched order. -/
theorem exists_matching_test (x y : ι → Space)
    (hopt : ∀ σ : Equiv.Perm ι, ∑ i, dist (x i) (y i) ≤ ∑ i, dist (x i) (y (σ i))) :
    ∃ f : Space → ℝ, LipschitzWith 1 f ∧ ∀ i, f (x i) - f (y i) = dist (x i) (y i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨fun _ => 0, LipschitzWith.mk_one (by simp [dist_nonneg]), isEmptyElim⟩
  | inr h =>
    let w (i j : ι) := dist (x i) (y j) - dist (x i) (y i)
    have hw (σ : Equiv.Perm ι) : 0 ≤ ∑ i, w i (σ i) := by
      unfold w
      rw [Finset.sum_sub_distrib]
      exact sub_nonneg.mpr (hopt σ)
    obtain ⟨d, hd⟩ := exists_potential w (fun _ => sub_self _) hw
    let f (z : Space) := ⨅ i, dist z (y i) + d i
    have hle (z : Space) (i : ι) : f z ≤ dist z (y i) + d i :=
      ciInf_le (finite_range _).bddBelow i
    have hdist (z z' : Space) : f z - f z' ≤ dist z z' := by
      obtain ⟨i, hi⟩ := Finite.ciInf_mem (fun i => dist z' (y i) + d i)
      change dist z' (y i) + d i = f z' at hi
      linarith only [hi, hle z i, dist_triangle z z' (y i)]
    have hf : LipschitzWith 1 f := by
      apply LipschitzWith.mk_one
      intro z z'
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith only [hdist z' z, dist_comm z z'], hdist z z'⟩
    refine ⟨f, hf, fun i => le_antisymm (hdist _ _) ?_⟩
    have hx : dist (x i) (y i) + d i ≤ f (x i) := by
      refine le_ciInf fun j => ?_
      have hij := hd i j
      unfold w at hij
      linarith only [hij]
    have hy := hle (y i) i
    rw [dist_self, zero_add] at hy
    linarith only [hx, hy]

end Nematic.Sphere
