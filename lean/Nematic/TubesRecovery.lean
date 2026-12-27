-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesField

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

def target (L s t k : ℝ) := 4*π*keff (min s t) k * L

/-- The input from the independent planar profile proof. -/
structure Ideal (P : Profile) (s t k q β : ℝ) : Prop where
  axis : AxisRegular P β
  value : plane (radialEnergy s t k q β P.θ) = 4*π*keff (min s t) k

variable {L δ η : ℝ} (S : Taper L δ) (M : Distance L δ)
    (P : Profile) (C : Cutoff) (U : Switch)

def error (L s t k q α δ η : ℝ) :=
  stiffness s t k q*(2+δ^2)*(2*δ)*
    (plane (radialGrad P.θ) + 64*π*tailConst P C*η^2) +
  stiffness s t k q*(4*α*U.B)^2 * shell L δ +
  L * (64*π*(stiffness s t k q * tailConst P C)*η^2)

theorem total_integral (H : PolarFormula) (K : SteinerFormula L)
    (hd : 0 < δ) (hu : δ < 1) (hl : 2*δ < L) (he : 0 < η) (he' : η < 1/8)
    (s t k q β α b : ℝ) :
    let E := fun x => (jet S M P C U β η α b x).energy s t k q
    Integrable E ∧
    |(∫ x, E x) - L*plane (radialEnergy s t k q β P.θ)| ≤
      error P C U L s t k q α δ η := by
  obtain ⟨hi,ei⟩ := inner_integral S P C H hd hl he he' s t k q β
  obtain ⟨ho,eo⟩ := layer_integral M U K hd hu s t k q α b
  have hc := (cut_energy P C s t k q β he he').2
  have hg := (abs_le.mp (cut_grad P C he he').2).2
  have hp := stiffness_nonneg s t k q
  have hL : 0 < L := by linarith
  dsimp only
  simp_rw [split_energy S M P C U s t k q β α b hd hu he]
  refine ⟨hi.add ho, ?_⟩
  rw [integral_add hi ho]
  have h1 := mul_le_mul_of_nonneg_left hg (show
    0 ≤ stiffness s t k q * (2+δ^2) * (2*δ) by positivity)
  have h2 := (abs_le.mp hc)
  have h3 := mul_le_mul_of_nonneg_left h2.1 hL.le
  have h4 := mul_le_mul_of_nonneg_left h2.2 hL.le
  unfold error
  rw [abs_le] at ei eo ⊢
  constructor <;> linarith only [ei.1, ei.2, eo.1, eo.2, h1, h3, h4]

theorem finite_grad (H : PolarFormula) (K : SteinerFormula L)
    (hd : 0 < δ) (hu : δ < 1) (hl : 2*δ < L) (he : 0 < η) (he' : η < 1/8)
    (β α b : ℝ) :
    Integrable (fun x => (jet S M P C U β η α b x).grad) := by
  have h := (total_integral S M P C U H K hd hu hl he he' 1 1 1 1 β α b).1
  convert h.const_mul 2 using 1
  ext x
  rw [Jet.equal_energy]
  ring

/-- Quantitative two-parameter recovery, without taking any limit. -/
theorem recover (H : PolarFormula) (K : SteinerFormula L)
    (hd : 0 < δ) (hu : δ < 1) (hl : 2*δ < L) (he : 0 < η) (he' : η < 1/8)
    (s t k q β α b : ℝ) (I : Ideal P s t k q β) :
    ∃ d : Director, d.n = texture S M P C U β η α b ∧
      d.jet = jet S M P C U β η α b ∧ Admissible L (polar b α) (upper δ) d ∧
      Integrable (fun x => (d.jet x).energy s t k q) ∧
      |d.elastic whole s t k q - target L s t k| ≤ error P C U L s t k q α δ η := by
  obtain ⟨d,hn,hj,hG⟩ := realize (unit S M P C U β α b hd hu he)
    (smooth S M P C U β α b hd he I.axis) (jet_valid S M P C U β α b hd hu he)
  refine ⟨d,hn,hj,?_,?_⟩
  · unfold Admissible
    rw [hn,hj]
    rw [hn] at hG
    exact ⟨smooth S M P C U β α b hd he I.axis,hG,finite_grad S M P C U H K hd hu hl he he' β α b,
      charges S M P C U β α b hd hu hl he, fun _ => far S M P C U β α b hd hu he⟩
  · rw [elastic_eq, hj, target, mul_comm _ L, ← I.value]
    exact total_integral S M P C U H K hd hu hl he he' s t k q β α b

theorem error_tendsto (L s t k q α : ℝ) :
    Tendsto (fun δ => error P C U L s t k q α δ δ) (𝓝[>] 0) (𝓝 0) := by
  let F := fun δ : ℝ =>
    stiffness s t k q*(2+δ^2)*(2*δ)*(plane (radialGrad P.θ)+64*π*tailConst P C*δ^2)
  let G := fun δ : ℝ => L*(64*π*(stiffness s t k q * tailConst P C)*δ^2)
  have hf : Continuous F := by unfold F; fun_prop
  have hg : Continuous G := by unfold G; fun_prop
  have ht := ((hf.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have hm := (hg.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hh := (ht.add ((shell_tendsto L).const_mul (stiffness s t k q*(4*α*U.B)^2))).add hm
  simpa [F,G,error] using hh

/-- A sequence of physical directors. The complete tube, including
the transition layer, lies inside the shrinking radii R n. -/
def Sequence (L s t k q : ℝ) (v : Coord) : Prop :=
  ∃ (R : ℕ → ℝ) (d : ℕ → Director),
    StrictAnti R ∧ (∀ n, 0 < R n) ∧ Tendsto R atTop (𝓝 0) ∧
    (∀ n, Admissible L v (R n) (d n) ∧
      Integrable (fun x => ((d n).jet x).energy s t k q)) ∧
    Tendsto (fun n => (d n).elastic whole s t k q) atTop (𝓝 (target L s t k))

/-- One diagonal suffices, since the bound on the cutoff Dirichlet energy
is uniform. The same cutoff and switch work for every tube. -/
theorem sequence_of_smoothing (C : Cutoff) (U : Switch) (H : PolarFormula) (K : SteinerFormula L)
    (T : ∀ δ : ℝ, 0 < δ → 2*δ < L → Nonempty (Taper L δ))
    (D : ∀ δ : ℝ, 0 < δ → Nonempty (Distance L δ))
    (hL : 0 < L) (s t k q β : ℝ) (I : Ideal P s t k q β)
    (v : Coord) (hv : UnitVec v) : Sequence L s t k q v := by
  obtain ⟨α,b,_,hv'⟩ := far_angles hv
  obtain ⟨u,ha,hp,ht⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  have ht' : Tendsto u atTop (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((ht'.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/8))).and
    (ht'.eventually (gt_mem_nhds (show 0 < L/2 by positivity))))
  let a (n : ℕ) := u (n+N)
  have ha' : StrictAnti a := fun _ _ hij => ha (Nat.add_lt_add_right hij N)
  have ht0 : Tendsto a atTop (𝓝[>] 0) := ht.comp (tendsto_add_atTop_nat N)
  have ht1 : Tendsto a atTop (𝓝 0) := ht0.mono_right nhdsWithin_le_nhds
  have hex (n : ℕ) : ∃ d : Director, Admissible L v (upper (a n)) d ∧
      Integrable (fun x => (d.jet x).energy s t k q) ∧
      |d.elastic whole s t k q - target L s t k| ≤ error P C U L s t k q α (a n) (a n) := by
    have hd : 0 < a n := hp _
    have hh : a n < 1/8 ∧ a n < L/2 := hN _ (Nat.le_add_left N n)
    have hl : 2*a n < L := by linarith [hh.2]
    obtain ⟨S'⟩ := T (a n) hd hl
    obtain ⟨M'⟩ := D (a n) hd
    obtain ⟨d,_,_,hA,hi,he⟩ := recover S' M' P C U H K hd (by linarith [hh.1]) hl hd
      hh.1 s t k q β α b I
    exact ⟨d, hv' ▸ hA, hi, he⟩
  choose d hd using hex
  refine ⟨fun n => upper (a n), d, ?_, ?_, ?_, fun n => ⟨(hd n).1,(hd n).2.1⟩, ?_⟩
  · intro i j hij
    exact mul_lt_mul_of_pos_left (ha' hij) (by norm_num)
  · exact fun n => mul_pos (by norm_num) (hp _)
  · simpa [upper] using ht1.const_mul (9/8 : ℝ)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]; exact (hd n).2.2)
      ((error_tendsto P C U L s t k q α).comp ht0)

def energies (L s t k q : ℝ) (v : Coord) (R : ℝ) : Set ℝ :=
  {e | ∃ d : Director, Admissible L v R d ∧
    Integrable (fun x => (d.jet x).energy s t k q) ∧ d.elastic whole s t k q = e}

theorem Sequence.approx {s t k q R : ℝ} {v : Coord} (hs : Sequence L s t k q v)
    (hR : 0 < R) {ε : ℝ} (he : 0 < ε) :
    ∃ e ∈ energies L s t k q v R, |e - target L s t k| < ε := by
  obtain ⟨r,d,_,_,hr,hA,ht⟩ := hs
  obtain ⟨n,hn,hn'⟩ := ((hr.eventually (gt_mem_nhds hR)).and
    ((Metric.tendsto_nhds.mp ht) ε he)).exists
  obtain ⟨⟨h1,h2,h3,h4,h5⟩,hi⟩ := hA n
  exact ⟨_,⟨d n,⟨h1,h2,h3,h4,fun x hx => h5 x (hn.le.trans hx)⟩,hi,rfl⟩,
    by simpa [Real.dist_eq] using hn'⟩

/-- Applies also to the larger unrestricted class, by inclusion. -/
theorem Sequence.lower_bound_le {s t k q R c : ℝ} {v : Coord} (hs : Sequence L s t k q v)
    (hR : 0 < R) (hc : ∀ e ∈ energies L s t k q v R, c ≤ e) :
    c ≤ target L s t k := by
  by_contra! h
  obtain ⟨e,he,hh⟩ := hs.approx hR (sub_pos.mpr h)
  linarith [hc e he, (abs_lt.mp hh).2]

end Nematic.Tubes
