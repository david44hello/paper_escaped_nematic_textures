-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Beta
public import Nematic.Core

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

namespace Core

def coordinates (A : Mat) : Tensor := ![A 0 0,A 1 1,A 0 1,A 0 2,A 1 2]

theorem tensor_range (z : Tensor) : (matrix z).transpose = matrix z ∧ (matrix z).trace = 0 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp [matrix, Matrix.trace, Fin.sum_univ_succ]
    <;> ring

theorem matrix_coordinates (J : CoreJet) : matrix (coordinates J.Q) = J.Q := by
  have ht := J.spectral.2.1
  simp [Matrix.trace, Fin.sum_univ_succ] at ht
  have hs (i l : Fin 3) : J.Q i l = J.Q l i :=
    congrArg (fun A : Mat => A l i) J.spectral.1
  ext i l
  fin_cases i <;> fin_cases l <;> simp [matrix, coordinates] <;>
    first | exact hs _ _ | linarith

/-- The ordered spectral gap is represented on the independent-entry chart.
Continuity here is the usual Hermitian eigenvalue continuity theorem. -/
structure BulkLaw (fB : Mat → ℝ) (feq : ℝ) (G : Tensor → ℝ) (S : ℝ) : Prop where
  positive : 0 < S
  continuous : Continuous (fun z => fB (matrix z)-feq)
  coercive : Tendsto (fun z => fB (matrix z)-feq) (Bornology.cobounded Tensor) atTop
  nonnegative : ∀ z, 0 ≤ fB (matrix z)-feq
  equilibrium : ∀ z, fB (matrix z) = feq →
    ∃ J : CoreJet, matrix z = J.Q ∧ J.eig 0 = 2*S/3 ∧ J.eig 1 = -S/3
  gap : ∀ J : CoreJet, G (coordinates J.Q) = J.gap
  continuousGap : Continuous G

theorem floor_positive {fB : Mat → ℝ} {feq S η : ℝ} {G : Tensor → ℝ}
    (h : BulkLaw fB feq G S) (hη : η ∈ Ioo (0:ℝ) 1) :
    0 < bulkFloor fB feq G η S := by
  apply positive_core_floor _ _ h.continuous h.continuousGap h.coercive h.nonnegative
    S η h.positive hη.2
  · intro z hz
    obtain ⟨J, hJ, h1, h2⟩ := h.equilibrium z (sub_eq_zero.mp hz)
    have : coordinates (matrix z) = z := by funext i; fin_cases i <;> rfl
    rw [← this, hJ, h.gap, CoreJet.gap, h1, h2]
    ring
  · let J : CoreJet := ⟨1, by simp, 0, le_rfl, le_rfl, by simp, 0, by intros; rfl, 0, 0⟩
    exact ⟨coordinates J.Q, by rw [h.gap]; simpa [J, CoreJet.gap] using (mul_pos hη.1 h.positive).le⟩

theorem floor_le {fB : Mat → ℝ} {feq S η : ℝ} {G : Tensor → ℝ}
    (h : BulkLaw fB feq G S) (J : CoreJet) (hj : J.gap ≤ η*S) :
    bulkFloor fB feq G η S ≤ fB J.Q - feq := by
  refine csInf_le ⟨0, ?_⟩ ⟨coordinates J.Q, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact h.nonnegative z
  · exact (h.gap J).trans_le hj
  · simp only [matrix_coordinates]

/-- The integrated comparison with the infimum over the entire closed
low-gap set, including tensors that do not occur in the field. -/
theorem core_comparison {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {J : X → CoreJet} {fB : Mat → ℝ} {G : Tensor → ℝ}
    {feq L₁ L₂ L₃ η S : ℝ} (law : BulkLaw fB feq G S)
    (h : Data μ J fB feq) (h₁ : 0 < L₁) (hr : Regime μ J L₂ L₃)
    (hη : η ∈ Ioo (0 : ℝ) 1) :
    0 < bulkFloor fB feq G η S ∧
    Conclusions μ J fB feq L₁ L₂ L₃ η S (bulkFloor fB feq G η S) := by
  have hb := floor_positive law hη
  exact ⟨hb, defect_cores h h₁ hr hη law.positive hb
    (Eventually.of_forall (fun x => floor_le law (J x)))⟩

end Core

end Nematic
