-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.PhysicalScaleWeak
public import Nematic.Box

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology Matrix ContDiff
namespace Nematic.PhysicalScale

open Global

/-- The axial vector of the skew part transforms by the cofactor.
This polynomial identity does not require O to be invertible. -/
theorem curl_conjugate (O M : Mat) :
    curl (O * M * Oᵀ) = O.adjugateᵀ *ᵥ curl M := by
  funext i
  fin_cases i <;>
    simp [curl, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- In an oriented adapted frame, the physical signed twist is c − b. -/
theorem twist_eq (d : Director) (x : Space) :
    twist d x = (d.jet x).c - (d.jet x).b := by
  have hn : (d.frame x).Oᵀ *ᵥ d.n x = Pi.single 2 1 := by
    funext i
    change ((d.frame x).Oᵀ * (d.frame x).O) i 2 = _
    rw [(d.frame x).ortho, Matrix.one_apply, Pi.single_apply]
  rw [twist, Director.G, Frame.lab, curl_conjugate, Pullback.adj_frame,
    Matrix.transpose_transpose, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hn]
  simp [curl, Jet.matrix]

variable {d : Director} {a : ℝ}

theorem Homogeneous.twist_memLp (hd : Homogeneous d) : MemLp (twist d) 2 := by
  have hcurl (i : Fin 3) : MemLp (fun x => curl (d.G x) i) 2 := by
    fin_cases i
    · exact (hd.grad 2 1).sub (hd.grad 1 2)
    · exact (hd.grad 0 2).sub (hd.grad 2 0)
    · exact (hd.grad 1 0).sub (hd.grad 0 1)
  change MemLp (fun x => ∑ i, d.n x i * curl (d.G x) i) 2
  refine memLp_finsetSum _ fun i _ => ?_
  apply (hcurl i).of_le ((hd.value i).mul (hcurl i).aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (coord_bound d i x)

theorem Homogeneous.trace_memLp (hd : Homogeneous d) :
    MemLp (fun x => (d.G x).trace) 2 :=
  memLp_finsetSum _ fun i _ => hd.grad i i

theorem Homogeneous.null_integrable (hd : Homogeneous d) :
    Integrable (fun x => nullTerm (d.G x)) := by
  have h : Integrable (fun x => (d.G x * d.G x).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hd.grad i j).integrable_mul (hd.grad j i)
  exact h.sub hd.trace_memLp.integrable_sq

/-- Integrability for all elastic constants, without requiring a
measurable choice of the tangent frame. -/
theorem Homogeneous.elastic_integrable (hd : Homogeneous d) (s t k q : ℝ) :
    Integrable (fun x => (d.jet x).energy s t k q) := by
  have hg : Integrable (fun x => frob (d.G x)) := by
    simpa only [Director.G, Frame.lab_grad] using hd.grad_integrable
  have hb (i : Fin 3) : MemLp (fun x => (d.G x *ᵥ d.n x) i) 2 := by
    simp only [Matrix.mulVec, dotProduct]
    refine memLp_finsetSum _ fun j _ => ?_
    apply (hd.grad i j).of_le ((hd.grad i j).aestronglyMeasurable.mul (hd.value j))
    filter_upwards with x
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (coord_bound d j x)
  have hb2 : Integrable (fun x => (d.G x *ᵥ d.n x) ⬝ᵥ (d.G x *ᵥ d.n x)) :=
    integrable_finsetSum _ fun i _ => (hb i).integrable_mul (hb i)
  simp_rw [energy_lab]
  exact (((hg.const_mul _).add (hd.trace_memLp.integrable_sq.const_mul _)).add
    (hb2.const_mul _)).add (hd.null_integrable.const_mul _)

/-- The laboratory density from the paper, with bend −(∇n)n. -/
def f₀ (d : Director) (s t k : ℝ) (x : Space) :=
  s / 2 * (d.G x).trace ^ 2 + t / 2 * (d.n x ⬝ᵥ curl (d.G x)) ^ 2 +
    k / 2 * ∑ i, (-((d.G x *ᵥ d.n x) i)) ^ 2

theorem f₀_eq (d : Director) (s t k : ℝ) (x : Space) :
    f₀ d s t k x = (d.jet x).energy s t k 0 := by
  change s / 2 * Box.splay d x ^ 2 + t / 2 * twist d x ^ 2 +
    k / 2 * Box.bendSq d x = _
  rw [Box.splay_eq, twist_eq, Box.bendSq_eq, Jet.energy, zero_mul, sub_zero]

theorem delta_eq (d : Director) (s t k q₀ χ H : ℝ) :
    delta d s t k q₀ χ H = (∫ x, f₀ d s t k x) +
      t * q₀ * (∫ x, d.n x ⬝ᵥ curl (d.G x)) +
      χ * H^2 / 2 * (∫ x, 1 - d.n x 2 ^ 2) := by
  unfold delta E₂ E₁ E₀ Global.energy chiral twist aligning
  simp_rw [f₀_eq]
  rw [integral_const_mul, integral_const_mul]

theorem E₀_nonneg (d : Director) {χ : ℝ} (hχ : 0 < χ) (H : ℝ) : 0 ≤ E₀ d χ H := by
  apply integral_nonneg
  intro x
  have hn : d.n x 0 ^ 2 + d.n x 1 ^ 2 + d.n x 2 ^ 2 = 1 := (d.frame x).unit
  exact mul_nonneg (by positivity) (by linarith [sq_nonneg (d.n x 0), sq_nonneg (d.n x 1)])

@[simp] theorem E₀_zero (d : Director) (χ : ℝ) : E₀ d χ 0 = 0 := by
  simp [E₀, aligning]

@[simp] theorem radial_one (d : Director) (s t k q₀ χ H : ℝ) :
    radial d s t k q₀ χ H 1 = delta d s t k q₀ χ H := by simp [radial]

/-- Identification as functions, so all derivatives and local extrema
transfer directly to the physical variation. -/
theorem radial_eq_excess (d : Director) (s t k q₀ χ H : ℝ) :
    radial d s t k q₀ χ H =
      excess (fun x => (d.jet x).energy s t k 0) (chiral d t q₀) (aligning d χ H) := by
  funext a
  unfold radial delta E₂ Global.energy E₁ E₀ chiral aligning
  simp only [twist_eq]
  exact soliton_densities d.jet (fun x => d.n x 2) s t k q₀ χ H a

theorem radial_scaling (d : Director) (s t k q₀ χ H : ℝ) (ha : 0 < a) :
    radial d s t k q₀ χ H a =
      derrickEnergy (E₂ d s t k) (E₁ d t q₀) (E₀ d χ H) a := by
  rw [radial_eq_excess]
  exact excess_scaling _ _ _ _ ha

theorem null_dilate (d : Director) (ha : 0 < a) :
    (∫ x, nullTerm ((dilate d a).G x)) = (a^2 / a^3) * ∫ x, nullTerm (d.G x) := by
  refine Eq.trans ?_ (scale_integral (fun x => nullTerm (d.G x)) a ha 2)
  apply integral_congr_ae
  filter_upwards with x
  simp only [Director.G, Frame.lab_null, dilate, scaleJet, Jet.det]
  ring

variable {s t k q₀ χ H : ℝ}

theorem Decay.dilate (h : Decay d t q₀ χ H) (ha : 0 < a) :
    Decay (PhysicalScale.dilate d a) t q₀ χ H := by
  refine ⟨?_, h.aligning_int.comp_smul ha.ne', by rw [null_dilate d ha, h.null_zero, mul_zero]⟩
  apply ((h.chiral_int.comp_smul ha.ne').const_mul a).congr
  filter_upwards with x
  simp only [chiral, twist_eq, PhysicalScale.dilate, scaleJet]
  ring

/-- Under the null-integral condition, the elastic part of the
physical energy is independent of the saddle-splay constant. -/
theorem Homogeneous.energy_eq (hd : Homogeneous d)
    (hz : (∫ x, nullTerm (d.G x)) = 0) (s t k q : ℝ) :
    Global.energy d s t k q = E₂ d s t k := by
  have he (x : Space) : (d.jet x).energy s t k q =
      (d.jet x).energy s t k 0 + q / 2 * nullTerm (d.G x) := by
    rw [Director.G, Frame.lab_null]
    unfold Jet.energy
    ring
  unfold E₂ Global.energy
  simp_rw [he]
  rw [integral_add (hd.elastic_integrable s t k 0) (hd.null_integrable.const_mul _),
    integral_const_mul, hz, mul_zero, add_zero]

end Nematic.PhysicalScale
