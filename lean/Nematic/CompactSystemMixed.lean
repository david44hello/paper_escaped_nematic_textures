-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.CompactComposition
public import Nematic.Mixed

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic.CompactSystem

open Global Flux Nematic.Pullback

/-! Restriction is used solely to apply mixed integration by parts. Both
terms in the weak equation vanish off the compact set, so the restricted
equation holds for every ambient test, even when the region is just K. -/

variable {d : Director} {v : Coord} {K : Set Space} {D : Body}

private theorem restrict_weak {f : Space → ℝ} {g : Space → Coord}
    (hi : K ⊆ D.region) (hf : MemLp f 2)
    (hg : ∀ j, MemLp (fun x => g x j) 2 ∧ WeakPartial f (fun x => g x j) j)
    (hz : ∀ᵐ x, x ∉ K → f x = 0 ∧ g x = 0) :
    Box.Dirichlet D.region f g 0 := by
  refine ⟨hf.restrict _, fun j => (hg j).1.restrict _, ?_⟩
  intro φ hφ hs j
  simp only [sub_zero]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  · exact (hg j).2 φ hφ hs
  · filter_upwards [hz] with x hx h
    obtain ⟨h₁, h₂⟩ := hx (mt (@hi x) h)
    simp [h₁, h₂]

private theorem minor {f k : Space → ℝ} {g l : Space → Coord}
    (hm : MeasurableSet D.region) (hb : Bornology.IsBounded D.region)
    (hf : Box.Dirichlet D.region f g 0) (hk : Box.Dirichlet D.region k l 0)
    (i j : Fin 3) :
    Vanishes D (fun x => g x i * l x j - g x j * l x i) := by
  let domain : Mixed.Domain := ⟨D.region, hm, hb⟩
  have h (a b : Fin 3) : Integrable (fun x => g x a * l x b) D.μ :=
    (hf.2.1 a).integrable_mul (hk.2.1 b)
  refine ⟨(h i j).sub (h j i), ?_⟩
  rw [integral_sub (h i j) (h j i)]
  exact sub_eq_zero.mpr (Mixed.mixed_ibp hf hk i j)

/-- The determinant integral vanishes by pairing the shifted coordinates
themselves. No composition rule is needed for this step. -/
theorem total_det (hd : Sobolev d v) (hK : IsCompact K)
    (hv : ∀ᵐ x, x ∉ K → d.n x = v) (hi : K ⊆ D.region)
    (hm : MeasurableSet D.region) (hb : Bornology.IsBounded D.region) :
    (∫ x, (d.jet x).det ∂D.μ) = 0 := by
  have h (i : Fin 3) : Box.Dirichlet D.region (fun x => d.n x i - v i)
      (fun x => d.G x i) 0 := by
    refine restrict_weak hi (hd.value i) (fun j => ⟨hd.grad i j, hd.weak i j⟩) ?_
    filter_upwards [hv, hd.gradient_zero hK hv] with x hx hg h
    exact ⟨sub_eq_zero.mpr (congrFun (hx h) i), congrArg (fun M : Mat => M i) (hg h)⟩
  have hz : Vanishes D (fun x => -2 * (d.jet x).det) := by
    apply (Vanishes.sum _ fun i => Vanishes.sum _ fun j =>
      minor hm hb (h i) (h j) j i).congr
    intro x
    rw [← (d.frame x).lab_null]
    change _ = nullTerm (d.G x)
    simp only [nullTerm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    exact congrArg (_ - ·) Finset.sum_comm.symm
  have he := hz.2
  rw [integral_const_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

/-- The pairing of two exact target one-forms is a null integral in
each spatial direction. This is the input to the polynomial tests. -/
def ExactPairs (D : Body) (d : Director) : Prop :=
  ∀ {A B : Coord → Coord}, Gradient A → Gradient B → ∀ i : Fin 3,
    Vanishes D (fun x => (d.n x ⬝ᵥ (A (d.n x) ⨯₃ B (d.n x))) * current d x i)

private theorem realize (hc : CompactComposition) (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v) (hi : K ⊆ D.region)
    {A : Coord → Coord} (hA : Gradient A) :
    ∃ f : Space → ℝ, Box.Dirichlet D.region f
      (fun x => (d.G x)ᵀ *ᵥ A (d.n x)) 0 := by
  obtain ⟨ha, F, h0, hF⟩ := hA
  obtain ⟨hf, hg⟩ := hc d v K hd hK hv F A h0 ha hF
  refine ⟨_, restrict_weak hi hf hg ?_⟩
  filter_upwards [hv, hd.gradient_zero hK hv] with x hx hG h
  simp [hx h, hG h]

theorem exact_pairs (hc : CompactComposition) (hd : Sobolev d v)
    (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v) (hi : K ⊆ D.region)
    (hm : MeasurableSet D.region) (hb : Bornology.IsBounded D.region) :
    ExactPairs D d := by
  intro A B hA hB i
  obtain ⟨f, hf⟩ := realize hc hd hK hv hi hA
  obtain ⟨k, hk⟩ := realize hc hd hK hv hi hB
  have h : Vanishes D (fun x =>
      (((d.G x)ᵀ *ᵥ A (d.n x)) ⨯₃ ((d.G x)ᵀ *ᵥ B (d.n x))) i) := by
    fin_cases i
    · exact minor hm hb hf hk 1 2
    · exact minor hm hb hf hk 2 0
    · exact minor hm hb hf hk 0 1
  apply h.congr
  intro x
  rw [cross_gradient]
  rfl

end Nematic.CompactSystem
