-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.Profile
public import Nematic.Anchoring

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology

namespace Nematic.Escape

/-! Cross sections in logarithmic radius s = log (ρ/R).
Here u = cos θ and du = du/ds. The selected elastic constant m is K₂ for
the circular (twist = true) texture and K₁ for the radial texture. -/

/-- The two diagonal terms before angular integration, with sin² θ = 1 - u². -/
def core (m b : ℝ) (twist : Bool) (u du : ℝ) : ℝ :=
  if twist then
    m * du^2 / (1-u^2) + (b+(m-b)*u^2) * (1-u^2)
  else
    (b+(m-b)*u^2) * du^2 / (1-u^2) + m * (1-u^2)

/-- Energy per ds, including both the mixed term and the saddle-splay.
Their sum is π (m-q) times the derivative of 1-u². -/
def density (m b q : ℝ) (twist : Bool) (u du : ℝ) : ℝ :=
  π * (core m b twist u du - 2 * (m-q) * u * du)

def integrand (m b q : ℝ) (twist : Bool) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  density m b q twist (u s) (deriv u s)

def fullEnergy (m b q : ℝ) (twist : Bool) (u : ℝ → ℝ) : ℝ :=
  ∫ s, integrand m b q twist u s

def halfEnergy (m b q : ℝ) (twist : Bool) (u : ℝ → ℝ) : ℝ :=
  ∫ s in Iic (0 : ℝ), integrand m b q twist u s

/-- The normalized increasing full-sphere solution. -/
structure Full (m b : ℝ) (twist : Bool) (u : ℝ → ℝ) : Prop where
  zero : u 0 = 0
  mem : ∀ s, u s ∈ Ioo (-1 : ℝ) 1
  ode : ∀ s, HasDerivAt u (speed m b twist (u s)) s
  left : Tendsto u atBot (𝓝 (-1))
  right : Tendsto u atTop (𝓝 1)

variable {m b : ℝ} {twist : Bool} {u : ℝ → ℝ}

theorem full_exists (hm : 0 < m) (hb : 0 < b) (twist : Bool) :
    ∃ u, Full m b twist u := by
  obtain ⟨u, hz, h, hl, hr⟩ := profile_exists m b hm hb twist
  exact ⟨u, hz, fun s => (h s).1, fun s => (h s).2, hl, hr⟩

theorem sin_sq_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1-x^2 := by
  rw [show 1-x^2 = (1-x)*(1+x) by ring]
  exact mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1])

theorem weight_pos (hm : 0 < m) (hb : 0 < b) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < weightW m b x :=
  Real.sqrt_pos.mpr (weightW_arg_pos m b x hm hb (sub_pos.mp (sin_sq_pos hx)).le)

theorem speed_neg (m b : ℝ) (twist : Bool) (x : ℝ) :
    speed m b twist (-x) = speed m b twist x := by
  simp [speed, weightW]

/-- Completion of the square before imposing the profile ODE. -/
theorem core_square (hm : 0 < m) (hb : 0 < b) (twist : Bool)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (dx : ℝ) :
    core m b twist x dx = 2 * weightW m b x * dx +
      ((if twist then m else b+(m-b)*x^2) / (1-x^2)) * (dx-speed m b twist x)^2 := by
  have hw := weight_pos hm hb hx
  have hd := sin_sq_pos hx
  have hc : b + (m-b)*x^2 = weightW m b x ^ 2 / m := by
    rw [eq_div_iff hm.ne', weightW, Real.sq_sqrt (weightW_arg_pos m b x hm hb
      (sub_pos.mp hd).le).le, mul_comm]
  unfold core speed
  rw [hc]
  cases twist <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp <;> ring

theorem core_speed (hm : 0 < m) (hb : 0 < b) (twist : Bool)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    core m b twist x (speed m b twist x) = 2 * weightW m b x * speed m b twist x := by
  simp [core_square hm hb twist hx]

/-- Orientation-independent inequality and its exact equality case. -/
theorem core_bound (hm : 0 < m) (hb : 0 < b) (twist : Bool)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (dx : ℝ) :
    2 * weightW m b x * |dx| ≤ core m b twist x dx ∧
    (core m b twist x dx = 2 * weightW m b x * |dx| ↔ |dx| = speed m b twist x) := by
  have hc := sin_sq_pos hx
  have hk : 0 < (if twist then m else b+(m-b)*x^2) / (1-x^2) := by
    apply div_pos _ hc
    split
    · exact hm
    · exact pos_of_mul_pos_right (weightW_arg_pos m b x hm hb (sub_pos.mp hc).le) hm.le
  have he := core_square hm hb twist hx |dx|
  rw [show core m b twist x |dx| = core m b twist x dx by simp [core]] at he
  rw [he]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hk.le (sq_nonneg _)),
    by simp [hk.ne', sub_eq_zero]⟩

theorem density_neg (m b q : ℝ) (twist : Bool) (x dx : ℝ) :
    density m b q twist (-x) (-dx) = density m b q twist x dx := by
  simp [density, core]

theorem Full.deriv_pos (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b) (s : ℝ) :
    0 < deriv u s := by
  rw [(h.ode s).deriv, speed]
  have hw := weight_pos hm hb (h.mem s)
  apply mul_pos (sin_sq_pos (h.mem s))
  split
  · exact div_pos hw hm
  · exact div_pos hm hw

theorem Full.half (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b) :
    Half m b twist (fun s => -u s) := by
  have hmono := strictMono_of_deriv_pos (h.deriv_pos hm hb)
  refine ⟨by simp [h.zero], ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact ⟨neg_pos.mpr ((hmono hs).trans_eq h.zero), neg_lt.mp (h.mem s).1⟩
  · intro s _
    rw [speed_neg]
    exact (h.ode s).neg
  · simpa using h.left.neg
  · exact continuous_iff_continuousAt.mpr fun s => (h.ode s).neg.continuousAt

theorem Full.reflect (h : Full m b twist u) (q : ℝ) :
    integrand m b q twist (fun s => -u s) = integrand m b q twist u := by
  funext s
  unfold integrand
  change density m b q twist (-u s) (deriv (-u) s) = _
  rw [((h.ode s).neg).deriv, (h.ode s).deriv, density_neg]

theorem Full.continuous (h : Full m b twist u) : Continuous u :=
  continuous_iff_continuousAt.mpr fun s => (h.ode s).continuousAt

theorem Full.hasDeriv (h : Full m b twist u) (s : ℝ) : HasDerivAt u (deriv u s) s :=
  (h.ode s).differentiableAt.hasDerivAt

/-- The variation on the whole real line is obtained by exhaustion with [-r,r]. -/
theorem Full.integrable_deriv (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b) :
    Integrable (deriv u) := by
  have hp := h.deriv_pos hm hb
  have hi (a c : ℝ) : IntervalIntegrable (deriv u) volume a c :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg h.continuous.continuousOn
      (fun x _ => h.hasDeriv x) (fun x _ => (hp x).le)
  refine integrable_of_intervalIntegral_norm_tendsto (1 - (-1))
    (fun i => (hi (-i) i).1) tendsto_neg_atTop_atBot tendsto_id ?_
  have hn : ∀ x, ‖deriv u x‖ = deriv u x := fun x => Real.norm_of_nonneg (hp x).le
  simp_rw [hn]
  have he (r : ℝ) : (∫ x in -r..r, deriv u x) = u r - u (-r) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.hasDeriv x) (hi (-r) r)
  simp_rw [he]
  exact h.right.sub (h.left.comp tendsto_neg_atTop_atBot)

theorem Full.integrable_mul (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun s => f (u s) * deriv u s) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact (h.integrable_deriv hm hb).bdd_mul (hf.comp h.continuous).aestronglyMeasurable
    (Eventually.of_forall fun s => hC (u s) (Ioo_subset_Icc_self (h.mem s)))

/-- A primitive of the density on the increasing solution, in the variable u. -/
def primitive (m b q x : ℝ) : ℝ :=
  π * (-2 * cap m b x + (m-q) * (1-x^2))

theorem primitive_deriv (m b q x : ℝ) :
    HasDerivAt (primitive m b q) (π * (2 * weightW m b x - 2 * (m-q) * x)) x := by
  unfold primitive
  convert (((cap_deriv m b x).const_mul (-2)).add
    ((((hasDerivAt_id' x).pow 2).const_sub 1).const_mul (m-q))).const_mul π using 1
  simp
  ring

theorem primitive_continuous (m b q : ℝ) : Continuous (primitive m b q) :=
  continuous_iff_continuousAt.mpr fun x => (primitive_deriv m b q x).continuousAt

theorem Full.integrand_eq (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b) (q s : ℝ) :
    integrand m b q twist u s =
      π * (2 * weightW m b (u s) - 2 * (m-q) * u s) * deriv u s := by
  rw [integrand, density, (h.ode s).deriv, core_speed hm hb twist (h.mem s)]
  ring

theorem Full.integrable (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b) (q : ℝ) :
    Integrable (integrand m b q twist u) := by
  rw [funext (h.integrand_eq hm hb q)]
  exact h.integrable_mul hm hb (f := fun x => π * (2 * weightW m b x - 2 * (m-q) * x))
    (by have := weight_continuous m b; fun_prop)

theorem Full.ftc (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b) (q s : ℝ) :
    HasDerivAt (fun t => primitive m b q (u t)) (integrand m b q twist u s) s := by
  rw [h.integrand_eq hm hb]
  exact (primitive_deriv m b q (u s)).comp s (h.hasDeriv s)

theorem primitive_left (m b q : ℝ) : primitive m b q (-1) = -4 * π * keff m b := by
  have he : cap m b (-1) = 2 * keff m b := by
    rw [keff_half, cap]
    ring
  rw [primitive, he]
  ring

theorem primitive_right (m b q : ℝ) : primitive m b q 1 = 0 := by
  simp [primitive, cap]

theorem Full.full_integral (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b) (q : ℝ) :
    fullEnergy m b q twist u = 4 * π * keff m b := by
  have hc := primitive_continuous m b q
  unfold fullEnergy
  rw [integral_of_hasDerivAt_of_tendsto (h.ftc hm hb q) (h.integrable hm hb q)
    (hc.continuousAt.tendsto.comp h.left) (hc.continuousAt.tendsto.comp h.right),
    primitive_left, primitive_right]
  ring

theorem Full.half_integral (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b) (q : ℝ) :
    halfEnergy m b q twist (fun s => -u s) = 2 * π * keff m b + π * (m-q) := by
  rw [halfEnergy, h.reflect, integral_Iic_of_hasDerivAt_of_tendsto'
    (fun s _ => h.ftc hm hb q s) (h.integrable hm hb q).integrableOn
    ((primitive_continuous m b q).continuousAt.tendsto.comp h.left), h.zero, primitive_left]
  change π * (-2 * keff m b + (m-q) * (1-(0:ℝ)^2)) - _ = _
  ring

/-- Full tube, per unit axial length. The saddle-splay constant is unrestricted. -/
theorem full_attains (m b q : ℝ) (hm : 0 < m) (hb : 0 < b) (twist : Bool) :
    ∃ u, Full m b twist u ∧ Integrable (integrand m b q twist u) ∧
      fullEnergy m b q twist u = 4 * π * keff m b := by
  obtain ⟨u, h⟩ := full_exists hm hb twist
  exact ⟨u, h, h.integrable hm hb q, h.full_integral hm hb q⟩

/-- Strong capillary wall, per unit axial length. The logarithmic interval is (-∞,0]. -/
theorem half_attains (m b q : ℝ) (hm : 0 < m) (hb : 0 < b) (twist : Bool) :
    ∃ u, Half m b twist u ∧ IntegrableOn (integrand m b q twist u) (Iic 0) ∧
      halfEnergy m b q twist u = 2 * π * keff m b + π * (m-q) := by
  obtain ⟨u, h⟩ := full_exists hm hb twist
  refine ⟨fun s => -u s, h.half hm hb, ?_, h.half_integral hm hb q⟩
  rw [h.reflect]
  exact (h.integrable hm hb q).integrableOn

/-- The mixed and saddle-splay densities are obtained by taking c = m and c = -q,
respectively. This isolates each contribution independently of the core. -/
def boundaryTerm (c : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  (-2 * π * c * u s) * deriv u s

theorem density_split (m b q : ℝ) (twist : Bool) (u : ℝ → ℝ) (s : ℝ) :
    integrand m b q twist u s =
      π * core m b twist (u s) (deriv u s) + boundaryTerm m u s + boundaryTerm (-q) u s := by
  unfold integrand density boundaryTerm
  ring

theorem Full.boundary_integrable (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b)
    (c : ℝ) : Integrable (boundaryTerm c u) :=
  h.integrable_mul hm hb (f := fun x => -2 * π * c * x) (by fun_prop)

theorem Full.boundary_deriv (h : Full m b twist u) (c s : ℝ) :
    HasDerivAt (fun t => π * c * (1 - u t ^ 2)) (boundaryTerm c u s) s := by
  convert (((h.hasDeriv s).pow 2).const_sub 1).const_mul (π*c) using 1
  simp [boundaryTerm]
  ring

/-- Each boundary term integrates to zero on the full tube. -/
theorem Full.boundary_full (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b) (c : ℝ) :
    (∫ s, boundaryTerm c u s) = 0 := by
  have hc : Continuous (fun x : ℝ => π*c*(1-x^2)) := by fun_prop
  rw [integral_of_hasDerivAt_of_tendsto (h.boundary_deriv c) (h.boundary_integrable hm hb c)
    (hc.continuousAt.tendsto.comp h.left) (hc.continuousAt.tendsto.comp h.right)]
  ring

/-- On the capillary the mixed term gives πm, and the saddle-splay gives -πq. -/
theorem Full.boundary_half (h : Full m b twist u) (hm : 0 < m) (hb : 0 < b) (c : ℝ) :
    IntegrableOn (boundaryTerm c (fun s => -u s)) (Iic 0) ∧
      (∫ s in Iic (0 : ℝ), boundaryTerm c (fun t => -u t) s) = π * c := by
  have he : boundaryTerm c (fun t => -u t) = boundaryTerm c u := by
    funext s
    change (-2 * π * c * -u s) * deriv (-u) s = _
    rw [((h.hasDeriv s).neg).deriv, boundaryTerm]
    ring
  have hc : Continuous (fun x : ℝ => π*c*(1-x^2)) := by fun_prop
  rw [he]
  refine ⟨(h.boundary_integrable hm hb c).integrableOn, ?_⟩
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun s _ => h.boundary_deriv c s)
    (h.boundary_integrable hm hb c).integrableOn (hc.continuousAt.tendsto.comp h.left), h.zero]
  ring

end Nematic.Escape
