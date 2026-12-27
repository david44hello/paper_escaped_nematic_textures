-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Global
public import Nematic.ColloidCurrent
public import Nematic.ChargeSurface

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

open scoped Matrix ContDiff
namespace Pair

/-- Distributional Jacobian theorem of Brezis–Coron–Lieb for finite point
singularities, using the degree integral on small enclosing surfaces. Test functions are
smooth and compactly supported. -/
def DegreeCurrent : Prop :=
  ∀ (u : Space → Coord) (v : Coord) (c : Charges), Function.Injective c.a →
    (∀ x, Tubes.UnitVec (u x)) → HasCompactSupport (fun x => u x - v) →
    ContDiffOn ℝ ∞ u (range c.a)ᶜ →
    Integrable (fun x => frob (Colloid.derivativeMatrix u x)) →
    (∀ i, Index u (c.a i) (c.d i)) →
    ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, fderiv ℝ φ x (Colloid.bcl u x)) = -(4*π)*c.eval φ

variable {d : Director} {v : Coord} {p n : Space}

theorem distinct (hne : p ≠ n) : Function.Injective (pair p n).a := by
  change Function.Injective (![p,n] : Fin 2 → Space)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hne, Ne.symm hne]

theorem location (p n : Space) : range (pair p n).a = ({p,n} : Set Space) := by
  ext x
  change (∃ i : Fin 2, (![p,n] : Fin 2 → Space) i = x) ↔ _
  simp [Fin.exists_fin_two, eq_comm]

theorem lower (hc : DegreeCurrent) (hne : p ≠ n)
    (h : Competitor p n v d) (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) :
    (∀ r, Global.energy d s t k q = Global.energy d s t k r) ∧
    4*π*keff (min s t) k*‖p-n‖ ≤ Global.energy d s t k q := by
  have hv : ∀ x ∉ tsupport (fun x => d.n x - v), d.n x = v := by
    intro x hx
    by_contra he
    exact hx (subset_tsupport _ (sub_ne_zero.mpr he))
  have he : ∀ᵐ x, Colloid.derivativeMatrix d.n x = d.G x :=
    h.gradient.mono fun _ hx => Matrix.ext (fun i j => (hx i j).symm)
  have hi : Integrable (fun x => frob (Colloid.derivativeMatrix d.n x)) :=
    h.finite.congr (he.mono fun x hx => by dsimp only; rw [hx]; exact ((d.frame x).lab_grad _).symm)
  have hdeg : ∀ i, Index d.n ((pair p n).a i) ((pair p n).d i) := by
    change ∀ i : Fin 2, Index d.n (![p,n] i) (![1,-1] i)
    intro i
    fin_cases i
    · exact h.pos
    · exact h.neg
  have htest : Global.Distributional d (pair p n) := by
    intro φ hφ hcompact
    have hu (x : Space) : Tubes.UnitVec (d.n x) := (d.frame x).unit
    refine Eq.trans (integral_congr_ae ?_) (hc _ _ _ (distinct hne) hu h.far
      (by rw [location]; exact h.smooth) hi hdeg φ hφ hcompact)
    filter_upwards [he] with x hx
    rw [Colloid.bcl, hx, Director.n, Director.G, Colloid.frame_current]
    rfl
  exact Global.pair_lower_dist h.smooth h.gradient h.finite h.far hv htest s t k q hs ht hk

theorem infimum_of_approx (hc : DegreeCurrent)
    (s t k q : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : 0 < k) (hne : p ≠ n)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ d, Competitor p n v d ∧
      |Global.energy d s t k q - 4*π*keff (min s t) k*‖p-n‖| < ε) :
    IsGLB (spectrum p n v s t k q) (4*π*keff (min s t) k*‖p-n‖) ∧
    infimum p n v s t k q = 4*π*keff (min s t) k*‖p-n‖ := by
  let E := 4*π*keff (min s t) k*‖p-n‖
  have hglb : IsGLB (spectrum p n v s t k q) E := by
    constructor
    · rintro _ ⟨d,hd,rfl⟩
      exact (lower hc hne hd s t k q hs ht hk).2
    · intro a ha
      by_contra! h
      obtain ⟨d,hd,hlt⟩ := approx (a-E) (sub_pos.mpr h)
      have hh : a ≤ Global.energy d s t k q := ha ⟨d,hd,rfl⟩
      have ht' : Global.energy d s t k q - E < a - E := (abs_lt.mp hlt).2
      linarith
  obtain ⟨d,hd,_⟩ := approx 1 one_pos
  have hn : (spectrum p n v s t k q).Nonempty := ⟨_,d,hd,rfl⟩
  exact ⟨hglb,(isGLB_csInf hn ⟨_,hglb.1⟩).unique hglb⟩

end Pair

end Nematic
