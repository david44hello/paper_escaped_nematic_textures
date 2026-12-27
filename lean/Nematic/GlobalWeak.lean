-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Pullback

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix InnerProductSpace ContDiff
namespace Nematic.Global

open Flux

/-! Whole-space Sobolev data and restriction to a ball.
For a constant far field v we test the weak derivative of n − v. Both
n − v and its derivative belong to L² on the whole space. -/

/-- Textbook inputs for balls, with the area measure and normal supplied
by the witness D. The scalar constant identity is the divergence theorem. -/
def BallFacts : Prop :=
  ∀ R : ℝ, 0 < R → ∃ D : Body, D.region = Metric.ball (0 : Space) R ∧
    (∀ a : ℝ, (Scalar.mk (fun _ => a) (fun _ _ => 0) (fun _ => a)).H1 D) ∧
    Pullback.ChainRule D

variable {d : Director} {v : Coord} {K : Set Space} {D : Body}

/-- Locality on an open set where the scalar function is zero. -/
theorem WeakPartial.zero {f g : Space → ℝ} {j : Fin 3} {U : Set Space}
    (hw : WeakPartial f g j) (hg : LocallyIntegrable g) (ho : IsOpen U)
    (hf : ∀ᵐ x, x ∈ U → f x = 0) : ∀ᵐ x, x ∈ U → g x = 0 := by
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hg.locallyIntegrableOn _)
  intro φ hφ hs ht
  refine Eq.trans (integral_congr_ae ?_) (hw φ hφ hs)
  filter_upwards [hf] with x hx
  change φ x * g x = f x * fderiv ℝ φ x (axisVector j) + g x * φ x
  by_cases h : x ∈ U
  · rw [hx h, zero_mul, zero_add, mul_comm]
  · rw [fderiv_of_notMem_tsupport ℝ (fun he => h (ht he))]
    simp [mul_comm]

theorem Sobolev.gradient_zero (hd : Sobolev d v) (hK : IsCompact K)
    (hv : ∀ᵐ x, x ∉ K → d.n x = v) : ∀ᵐ x, x ∉ K → d.G x = 0 := by
  have h (i j : Fin 3) : ∀ᵐ x, x ∈ Kᶜ → d.G x i j = 0 :=
    (hd.weak i j).zero ((hd.grad i j).locallyIntegrable (by norm_num)) hK.isClosed.isOpen_compl
      (hv.mono fun x hx h => sub_eq_zero.mpr (congrFun (hx h) i))
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx hnot
  exact Matrix.ext fun i j => hx i j hnot

theorem far_unit (hK : IsCompact K) (hv : ∀ᵐ x, x ∉ K → d.n x = v) :
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  have hp : 0 < volume Kᶜ :=
    hK.isClosed.isOpen_compl.measure_pos volume (Set.nonempty_compl.mpr hK.ne_univ)
  obtain ⟨x, hx, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (ae_restrict_of_ae hv)
  rw [← he hx]
  exact (d.frame x).unit

/-- Impose the physical far value as the trace on the auxiliary ball. -/
def traced (d : Director) (v : Coord) : Director := { d with tr := fun _ => v }

theorem Sobolev.restrict (hd : Sobolev d v) (hK : IsCompact K)
    (hv : ∀ᵐ x, x ∉ K → d.n x = v) (hi : K ⊆ D.region)
    (hconst : ∀ a : ℝ, (Scalar.mk (fun _ => a) (fun _ _ => 0) (fun _ => a)).H1 D) :
    (traced d v).H1 D := by
  have hzero := hd.gradient_zero hK hv
  refine ⟨fun i => ?_, Eventually.of_forall (fun _ => far_unit hK hv)⟩
  have hc := hconst (v i)
  have hn : MemLp (fun x => d.n x i) 2 D.μ := by
    apply (((hd.value i).restrict D.region).add hc.1).ae_eq
    filter_upwards with x
    exact sub_add_cancel (d.n x i) (v i)
  have hg (j : Fin 3) : MemLp (fun x => d.G x i j) 2 D.μ := (hd.grad i j).restrict _
  refine ⟨hn, hc.2.1, hg, fun φ hφ hs j => ?_⟩
  let δ := fun x => fderiv ℝ φ x (axisVector j)
  have hδ : MemLp δ 2 D.μ :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ (axisVector j))).restrict _
  have ht : MemLp φ 2 D.μ := (hφ.continuous.memLp_of_hasCompactSupport hs).restrict _
  have h1 : Integrable (fun x => d.n x i * δ x + d.G x i j * φ x) D.μ :=
    (hn.integrable_mul hδ).add ((hg j).integrable_mul ht)
  have h2 : Integrable (fun x => v i * δ x) D.μ := hc.1.integrable_mul hδ
  have hb : (∫ x, v i * δ x ∂D.μ) = ∫ x, v i * φ x * D.ν x j ∂D.σ := by
    simpa [δ, axisVector] using hc.2.2.2 φ hφ hs j
  change (∫ x, d.n x i * δ x + d.G x i j * φ x ∂D.μ) = ∫ x, v i * φ x * D.ν x j ∂D.σ
  rw [← hb, ← sub_eq_zero, ← integral_sub h1 h2, Body.μ]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  · refine Eq.trans (integral_congr_ae ?_) (hd.weak i j φ hφ hs)
    filter_upwards with x
    unfold δ
    ring
  · filter_upwards [hv, hzero] with x hx hG h
    have hm : x ∉ K := fun he => h (hi he)
    simp [hx hm, hG hm]

theorem WeakPartial.sub_const {f g : Space → ℝ} {j : Fin 3} (hw : WeakPartial f g j)
    (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) (a : ℝ) :
    WeakPartial (fun x => f x - a) g j := by
  intro φ hφ hs
  let δ := fun x => fderiv ℝ φ x (axisVector j)
  have hδ : Continuous δ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsδ : HasCompactSupport δ := hs.fderiv_apply ℝ _
  have hi : Integrable (fun x => a * δ x) :=
    (hδ.integrable_of_hasCompactSupport hsδ).const_mul a
  have h0 : (∫ x, a * δ x) = 0 := by
    have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ => a) (g := φ) (v := axisVector j)
      (by simp) hi ((hφ.continuous.integrable_of_hasCompactSupport hs).const_mul a)
      (fun _ _ => differentiableAt_const _) (fun x _ => hφ.differentiable (by simp) x)
    simpa [δ] using he
  have h1 : Integrable (fun x => f x * δ x + g x * φ x) :=
    (hf.integrable_smul_right_of_hasCompactSupport hδ hsδ).add
      (hg.integrable_smul_right_of_hasCompactSupport hφ.continuous hs)
  calc
    _ = ∫ x, f x * δ x + g x * φ x - a * δ x := by
      apply integral_congr_ae
      filter_upwards with x
      unfold δ
      ring
    _ = 0 := by rw [integral_sub h1 hi, h0, sub_zero]; exact hw _ hφ hs

private theorem global_L2 {f : Space → ℝ} (hK : IsCompact K)
    (hi : MemLp f 2 (volume.restrict K)) (hz : ∀ᵐ x, x ∉ K → f x = 0) :
    MemLp f 2 := by
  apply ((memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hi).ae_eq
  filter_upwards [hz] with x hx
  by_cases h : x ∈ K
  · exact indicator_of_mem h f
  · rw [indicator_of_notMem h, hx h]

/-- Localize the weak equations first, then use the compact set to get
the global L² bounds on the offset and its weak derivatives. -/
theorem LocalSobolev.global (hd : LocalSobolev d) (hK : IsCompact K)
    (hv : ∀ᵐ x, x ∉ K → d.n x = v) : Sobolev d v := by
  have hf (i : Fin 3) : LocallyIntegrable (fun x => d.n x i) := by
    refine locallyIntegrable_iff.mpr fun L hL => ?_
    let : IsFiniteMeasure (volume.restrict L) :=
      isFiniteMeasure_restrict.mpr hL.measure_lt_top.ne
    exact (hd.value L hL i).integrable (by norm_num)
  have hg (i j : Fin 3) : LocallyIntegrable (fun x => d.G x i j) := by
    refine locallyIntegrable_iff.mpr fun L hL => ?_
    let : IsFiniteMeasure (volume.restrict L) :=
      isFiniteMeasure_restrict.mpr hL.measure_lt_top.ne
    exact (hd.grad L hL i j).integrable (by norm_num)
  have hw (i j : Fin 3) := (hd.weak i j).sub_const (hf i) (hg i j) (v i)
  have hz (i : Fin 3) : ∀ᵐ x, x ∉ K → d.n x i - v i = 0 :=
    hv.mono fun _ hx h => sub_eq_zero.mpr (congrFun (hx h) i)
  let : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact ⟨fun i => global_L2 hK ((hd.value K hK i).sub (memLp_const _)) (hz i),
    fun i j => global_L2 hK (hd.grad K hK i j)
      ((hw i j).zero (hg i j) hK.isClosed.isOpen_compl (hz i)), hw⟩

end Nematic.Global
