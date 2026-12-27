-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Sharp
public import Nematic.Soliton

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology
namespace Nematic

theorem uniform_witness (D : Body) (hc : Published.Chain D) :
    ∃ d : Director, d.H1 D ∧ FiniteJet D.μ d.jet ∧ d.strong D ∧ d.uniform D 1 := by
  let f : Scalar := ⟨fun _ => 0, fun _ _ => 0, fun _ => 0⟩
  have hf : f.H1 D := zero_scalar D
  have ht := tilt_strong (f := f) (D := D) (Eventually.of_forall fun _ => rfl) 0
  refine ⟨tilted f 0, tilt_H1 hf hc 0, tilt_finite hf hc 0, ht, ?_, ht⟩
  filter_upwards with x
  constructor
  · funext i
    fin_cases i <;> simp [Director.n, tilted, tiltFrame, Frame.axis, axial]
  · simp [tilted, tiltJet, Jet.grad]

/-- Theorem 3(a), nonlinear minimization. Here h denotes χₐ H². -/
theorem field_minimizers (D : Body) [NeZero D.σ] (hc : Published.Chain D)
    (hr : Published.Rigidity D) (hg : Published.ConstantTraceMinors D)
    (hd : Published.DirichletBound D) (s t k q W h : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hk : 0 < k)
    (hq : 0 < q) (hqt : q < 2*min s t) (hW : 0 < W) :
    (h < kmin s t k * firstDirichlet D.region →
      IsLeast (fieldValues D (strongClass D) s t k q 0 h) 0 ∧
      ∀ d ∈ strongClass D, d.total D s t k q 0 h = 0 ↔ d.uniform D 1) ∧
    (h < kpw s t k q * firstRobin D (W/kpw s t k q) →
      IsLeast (fieldValues D (weakClass D) s t k q W h) 0 ∧
      ∀ d ∈ weakClass D, d.total D s t k q W h = 0 ↔ d.uniform D 1 ∨ d.uniform D (-1)) := by
  obtain ⟨v, hv, hj, ha, hu⟩ := uniform_witness D hc
  have he := Director.uniform_energy 1 hu (by norm_num)
  constructor
  · intro hh
    have hf (d : Director) (a : d.H1 D ∧ FiniteJet D.μ d.jet ∧ d.strong D) :=
      (strong_field a.1 a.2.1 a.2.2 hr hg hd s t k q h hs ht hk hh).2
    refine ⟨⟨⟨v, ⟨hv,hj,ha⟩,he _ _ _ _ _ _⟩, ?_⟩, fun d a => (hf d a).2⟩
    rintro _ ⟨d,a,rfl⟩
    exact (hf d a).1
  · intro hh
    have hf (d : Director) (a : d.H1 D ∧ FiniteJet D.μ d.jet) :=
      (weak_field a.1 a.2 hr s t k q W h hk hq hqt hW hh).2
    refine ⟨⟨⟨v, ⟨hv,hj⟩,he _ _ _ _ _ _⟩, ?_⟩, fun d a => (hf d a).2⟩
    rintro _ ⟨d,a,rfl⟩
    exact (hf d a).1

/-- Above each equal-constant threshold an admissible director has negative
total energy. The corresponding first mode supplies the perturbation. -/
theorem sharp_thresholds (D : Body) (K W h : ℝ) (hk : 0 < K) (hc : Published.Chain D)
    (hd : Published.Eigenmode D 0 (firstDirichlet D.region) True)
    (hr : Published.Eigenmode D (W/K) (firstRobin D (W/K)) False) :
    (K * firstDirichlet D.region < h →
      ∃ d ∈ strongClass D, d.total D K K K K 0 h < 0) ∧
    (K * firstRobin D (W/K) < h →
      ∃ d ∈ weakClass D, d.total D K K K K W h < 0) := by
  constructor
  · intro hlt
    obtain ⟨d, hf, hj, hs, he⟩ := tilt_instability K 0 h _ hk hlt True hc (by simpa using hd)
    exact ⟨d, ⟨hf,hj,hs trivial⟩,he⟩
  · intro hlt
    obtain ⟨d, hf, hj, _, he⟩ := tilt_instability K W h _ hk hlt False hc hr
    exact ⟨d, ⟨hf,hj⟩,he⟩

end Nematic
