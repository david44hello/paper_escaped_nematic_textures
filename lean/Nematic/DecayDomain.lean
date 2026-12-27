-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.DecayRegular

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Real Topology
namespace Nematic
namespace Decay

variable {B : Body} {v : Space → Coord} {f : Space → ℝ} {lam : ℝ}

theorem volume_integrable (hb : Bornology.IsBounded B.region)
    (hf : ContinuousOn f (closure B.region)) : Integrable f B.μ :=
  (hf.integrableOn_compact (μ := volume) hb.isCompact_closure).mono_set subset_closure

theorem C1.cont (h : C1 B f) : ContinuousOn f (closure B.region) :=
  fun x hx => (h x hx).continuousAt.continuousWithinAt

theorem C1.derivative (h : C1 B f) (j : Fin 3) :
    ContinuousOn (diff f j) (closure B.region) :=
  fun x hx => (((h x hx).continuousAt_fderiv (by norm_num)).clm_apply
    (continuousAt_const (y := basis j))).continuousWithinAt

theorem C2.component (h : C2 B v) (i : Fin 3) : C1 B (fun x => v x i) :=
  fun x hx => (h x hx i).of_le (by norm_num)

theorem C2.derivative (h : C2 B v) (i j : Fin 3) : C1 B (fun x => gradient v x i j) :=
  fun x hx => ((h x hx i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem mixed_partials (x : Space) (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    diff (diff f i) j x = diff (diff f j) i x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs := hf.isSymmSndFDerivAt (by simp)
  have he (k l : Fin 3) : diff (diff f k) l x =
      fderiv ℝ (fderiv ℝ f) x (basis l) (basis k) := by
    unfold diff
    rw [fderiv_clm_apply hd (differentiableAt_const (basis k))]
    simp
  rw [he, he, hs.eq]

theorem Green.flux (h : Green B) (hf : C1 B f) (j : Fin 3) :
    (∫ x, diff f j x ∂B.μ) = ∫ x, f x * B.ν x j ∂B.σ := by
  have hh := h f (fun _ => 1) hf (fun _ _ => contDiffAt_const) j
  simpa [diff] using hh

theorem Green.zero_wall (h : Green B) (hf : C1 B f) (hz : ∀ᵐ x ∂B.σ, f x = 0)
    {g : Space → ℝ} (hg : C1 B g) (j : Fin 3) :
    (∫ x, diff f j x * g x ∂B.μ) = -(∫ x, f x * diff g j x ∂B.μ) := by
  apply eq_neg_of_add_eq_zero_left
  rw [h f g hf hg j]
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with x hx
  simp [hx]

theorem Green.exchange_entry (h : Green B) (hv : C2 B v) (hz : ∀ᵐ x ∂B.σ, v x = 0)
    (i j : Fin 3) :
    (∫ x, gradient v x i j * gradient v x j i ∂B.μ) =
    ∫ x, gradient v x i i * gradient v x j j ∂B.μ := by
  have hw : ∀ᵐ x ∂B.σ, v x i = 0 := hz.mono fun x hx => by simp [hx]
  refine (h.zero_wall (hv.component i) hw (hv.derivative j i) j).trans ?_
  refine Eq.trans ?_ (h.zero_wall (hv.component i) hw (hv.derivative j j) i).symm
  congr 1
  apply integral_congr_ae
  have hc : ∀ᵐ x ∂B.μ, x ∈ closure B.region :=
    ae_restrict_of_ae_restrict_of_subset subset_closure (ae_restrict_mem isClosed_closure.measurableSet)
  filter_upwards [hc] with x hx
  exact congrArg (v x i * ·) (mixed_partials x (hv x hx j) i j)

theorem Green.exchange (h : Green B) (hb : Bornology.IsBounded B.region)
    (hv : C2 B v) (hz : ∀ᵐ x ∂B.σ, v x = 0) :
    (∫ x, (gradient v x * gradient v x).trace ∂B.μ) =
    ∫ x, (gradient v x).trace^2 ∂B.μ := by
  have hg (i j : Fin 3) := (hv.derivative i j).cont
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum, integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => h.exchange_entry hv hz i j
    · exact fun j _ => volume_integrable hb ((hg i i).mul (hg j j))
    · exact fun j _ => volume_integrable hb ((hg i j).mul (hg j i))
  · exact fun i _ => volume_integrable hb
      (continuousOn_finsetSum _ fun j _ => (hg i i).mul (hg j j))
  · exact fun i _ => volume_integrable hb
      (continuousOn_finsetSum _ fun j _ => (hg i j).mul (hg j i))

theorem DirichletPoincare.vector (h : DirichletPoincare B lam)
    (hb : Bornology.IsBounded B.region) (hv : C2 B v) (b : Coord) :
    Slice.Dirichlet B lam v b := by
  intro hw
  have hmass (i : Fin 3) : ContinuousOn (fun x => ((v x - b) i)^2) (closure B.region) :=
    ((hv.component i).cont.sub continuousOn_const).pow 2
  unfold lengthSq frob
  rw [integral_finsetSum _ (fun i _ => volume_integrable hb (hmass i)),
      integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_le_sum fun i _ => ?_
    have hh := h (fun x => v x i - b i)
      (fun x hx => (hv.component i x hx).sub contDiffAt_const)
      (hw.mono fun x hx => by simp [hx])
    simpa only [diff, fderiv_sub_const, Pi.sub_apply, gradient, Matrix.of_apply] using hh
  · exact fun i _ => volume_integrable hb
      (continuousOn_finsetSum _ fun j _ => (hv.derivative i j).cont.pow 2)

theorem Green.integration_by_parts {s : Slice} {p : Parameters} (h : Green B)
    (hb : Bornology.IsBounded B.region) (hn : C2 B s.d.n) (hu : C2 B s.u)
    (eqs : s.Equations B p) : s.IntegrationByParts B := by
  refine ⟨?_, h.flux (hu.component 2) 2, h.exchange hb hu⟩
  have hz (j : Fin 3) : ∀ᵐ x ∂B.σ, gradient s.d.n x 2 j = 0 :=
    eqs.wall.mono fun x hx => wall_row _ x hx j
  have hs (j : Fin 3) : Integrable (fun x => gradient s.d.n x 2 j * B.ν x j) B.σ := by
    apply (integrable_zero _ _ _).congr
    filter_upwards [hz j] with x hx
    simp [hx]
  unfold laplacian
  rw [integral_finsetSum, integral_finsetSum _ (fun j _ => hs j)]
  · exact Finset.sum_congr rfl fun j _ => h.flux (hn.derivative 2 j) j
  · exact fun j _ => volume_integrable hb ((hn.derivative 2 j).derivative j)

end Decay
end Nematic
