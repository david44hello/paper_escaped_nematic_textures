-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Nematic.StatementData

public import Nematic.TubesDegree

@[expose] public section

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology ContDiff
namespace Nematic.Tubes

def frameMat (A B θ : ℝ) : Mat :=
  !![A*Real.cos θ, -B, A*Real.sin θ;
     B*Real.cos θ, A, B*Real.sin θ;
     -Real.sin θ, 0, Real.cos θ]

def frame (A B θ : ℝ) (h : A^2+B^2=1) : Frame where
  O := frameMat A B θ
  ortho := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frameMat, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      first | ring1
            | linear_combination h
            | linear_combination Real.cos θ * Real.sin θ * h
            | linear_combination Real.cos θ ^ 2 * h + Real.sin_sq_add_cos_sq θ
            | linear_combination Real.sin θ ^ 2 * h + Real.sin_sq_add_cos_sq θ
  orient := by
    simp [frameMat, Matrix.det_fin_three]
    linear_combination (Real.sin θ ^ 2 + Real.cos θ ^ 2) * h + Real.sin_sq_add_cos_sq θ

def rows (g h : Coord) : Mat :=
  Matrix.of (fun i => if i = 0 then g else if i = 1 then h else fun _ => 0)

/-- The first two rows in the moving target frame. -/
lemma lab_rows (E : Frame) (j : Jet) (g h : Coord)
    (hj : j.matrix = rows g h * E.O) (i l : Fin 3) :
    E.lab j i l = E.O i 0 * g l + E.O i 1 * h l := by
  rw [Frame.lab, hj, Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp E.ortho, Matrix.mul_one]
  simp [Matrix.mul_apply, Fin.sum_univ_succ, rows]

def ca (c d β : ℝ) := c*Real.cos β-d*Real.sin β
def sa (c d β : ℝ) := c*Real.sin β+d*Real.cos β

lemma phase_unit (c d β : ℝ) (hc : c^2 + d^2 = 1) : ca c d β ^ 2 + sa c d β ^ 2 = 1 := by
  unfold ca sa
  linear_combination (c^2+d^2)*Real.sin_sq_add_cos_sq β + hc

lemma cyl_rows (c d β θ u w v : ℝ) (hc : c^2 + d^2 = 1) :
    (cylJet β θ u w v).matrix =
      rows ![u*c,u*d,v] ![-w*d,w*c,0] * frameMat (ca c d β) (sa c d β) θ := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [cylJet, Jet.matrix, rows, Matrix.mul_apply, frameMat, Fin.sum_univ_succ, ca, sa]
  · linear_combination -u*Real.cos θ*Real.cos β*hc
  · linear_combination u*Real.sin β*hc
  · linear_combination -u*Real.sin θ*Real.cos β*hc
  · linear_combination -w*Real.cos θ*Real.sin β*hc
  · linear_combination -w*Real.cos β*hc
  · linear_combination -w*Real.sin θ*Real.sin β*hc

lemma meridian_rows (b θ v g₀ g₁ g₂ : ℝ) :
    (meridian b θ v g₀ g₁ g₂).matrix =
      rows ![v*g₀,v*g₁,v*g₂] ![0,0,0] * frameMat (Real.cos b) (Real.sin b) θ := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [meridian, Jet.matrix, rows, Matrix.mul_apply, frameMat, Fin.sum_univ_succ] <;> ring

def line (x : Space) (l : Fin 3) (t : ℝ) := x + t • EuclideanSpace.single l 1

@[simp] lemma line_zero (x : Space) (l : Fin 3) : line x l 0 = x := by simp [line]

lemma line_deriv (x : Space) (l : Fin 3) :
    HasDerivAt (line x l) (EuclideanSpace.single l 1) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).smul_const
    (EuclideanSpace.single l (1:ℝ))).const_add x
  rw [one_smul] at h
  exact h

lemma coord_deriv (x : Space) (l i : Fin 3) :
    HasDerivAt (fun t => line x l t i) (if i = l then 1 else 0) 0 := by
  have hh := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (line_deriv x l)
  convert hh using 1
  · rfl
  · simp [EuclideanSpace.proj, EuclideanSpace.single, PiLp.single_apply, eq_comm]

def Valid (n : Space → Coord) (j : Jet) (x : Space) : Prop :=
  ∃ E : Frame, E.axis = n x ∧ ∀ (l i : Fin 3),
    HasDerivAt (fun t => n (line x l t) i) (E.lab j i l) 0

lemma Valid.congr {m n : Space → Coord} {j : Jet} {x : Space}
    (h : Valid m j x) (he : n =ᶠ[𝓝 x] m) : Valid n j x := by
  obtain ⟨E,ha,hd⟩ := h
  refine ⟨E,ha.trans he.eq_of_nhds.symm,fun l i => (hd l i).congr_of_eventuallyEq ?_⟩
  have ht : Tendsto (line x l) (𝓝 0) (𝓝 x) := by
    simpa using (line_deriv x l).continuousAt.tendsto
  filter_upwards [ht.eventually he] with t hh
  rw [hh]

def sph (a b θ : ℝ) : Coord := ![Real.sin θ*a, Real.sin θ*b, Real.cos θ]

lemma sph_valid (A B T : Space → ℝ) (x : Space) (j : Jet) (g h az : Coord)
    (hu : (A x)^2 + (B x)^2 = 1)
    (hj : j.matrix = rows g h * frameMat (A x) (B x) (T x))
    (hg : ∀ l, HasDerivAt (T ∘ line x l) (g l) 0)
    (ha : ∀ l, HasDerivAt (A ∘ line x l) (-(B x)*az l) 0)
    (hb : ∀ l, HasDerivAt (B ∘ line x l) (A x*az l) 0)
    (hh : ∀ l, h l = Real.sin (T x) * az l) :
    Valid (fun y => sph (A y) (B y) (T y)) j x := by
  let E := frame (A x) (B x) (T x) hu
  refine ⟨E,?_,?_⟩
  · funext i
    fin_cases i <;> simp [E, Frame.axis, frame, frameMat, sph, mul_comm]
  intro l i
  rw [lab_rows E j g h hj, hh]
  have h1 := (hg l).sin.fun_mul (ha l)
  have h2 := (hg l).sin.fun_mul (hb l)
  have h3 := (hg l).cos
  simp only [Function.comp_apply, line_zero] at h1 h2 h3
  fin_cases i
  · convert h1 using 1 <;> simp [E, frame, frameMat, sph] ; ring
  · convert h2 using 1 <;> simp [E, frame, frameMat, sph] ; ring
  · convert h3 using 1 <;> simp [E, frame, frameMat, sph]

lemma outer_valid {L δ : ℝ} (M : Distance L δ) (U : Switch) (α b : ℝ) (hd : 0 < δ)
    (x : Space) : Valid (outerMap M U α b) (layerJet M U α b x) x := by
  let v := deriv (angle U δ α) (M.d x)
  refine sph_valid (fun _ => Real.cos b) (fun _ => Real.sin b)
    (fun y => angle U δ α (M.d y)) x _
    ![v*partialD M 0 x, v*partialD M 1 x, v*partialD M 2 x] ![0,0,0] (fun _ => 0)
    (Real.cos_sq_add_sin_sq _) (meridian_rows ..) ?_ ?_ ?_ ?_
  · intro l
    have hd' : DifferentiableAt ℝ (angle U δ α) (M.d x) :=
      ((contDiffAt_const.mul (U.smooth.contDiffAt.comp _ (log_smooth δ hd (M.pos x)))) :
        ContDiffAt ℝ ∞ (angle U δ α) (M.d x)).differentiableAt (by simp)
    have hh := (M.smooth.differentiable (by simp) (line x l 0)).hasFDerivAt.comp_hasDerivAt
      0 (line_deriv x l)
    have ht : HasDerivAt (fun t => angle U δ α (M.d (line x l t))) (v * partialD M l x) 0 := by
      have hc : DifferentiableAt ℝ (angle U δ α) ((M.d ∘ line x l) 0) := by simpa using hd'
      simpa [Function.comp_def, v, partialD] using hc.hasDerivAt.comp 0 hh
    fin_cases l <;> exact ht
  · intro l; simpa [Function.comp_def] using hasDerivAt_const (0:ℝ) (Real.cos b)
  · intro l; simpa [Function.comp_def] using hasDerivAt_const (0:ℝ) (Real.sin b)
  · intro l; fin_cases l <;> simp

def ux (x : Space) := x 0 / radius x
def uy (x : Space) := x 1 / radius x

lemma u_unit {x : Space} (hr : 0 < radius x) : ux x ^2 + uy x ^2 = 1 := by
  rw [ux, uy, div_pow, div_pow, ← add_div, div_eq_iff (by positivity),
    one_mul, radius, Real.sq_sqrt (by positivity)]

def dr (x : Space) : Coord := ![ux x, uy x, 0]
def da (x : Space) : Coord := ![-uy x / radius x, ux x / radius x, 0]

lemma dr_line {x : Space} (hr : 0 < radius x) (l : Fin 3) :
    HasDerivAt (radius ∘ line x l) (dr x l) 0 := by
  have h := (((coord_deriv x l 0).pow 2).add ((coord_deriv x l 1).pow 2)).sqrt
    (by simpa using (Real.sqrt_pos.mp hr).ne')
  convert h using 1
  · rfl
  · fin_cases l <;> simp [dr, ux, uy, radius] <;> ring

lemma du_line {x : Space} (hr : 0 < radius x) (l : Fin 3) :
    HasDerivAt (ux ∘ line x l) (-uy x * da x l) 0 ∧
    HasDerivAt (uy ∘ line x l) (ux x * da x l) 0 := by
  have h (i : Fin 3) := (coord_deriv x l i).div (dr_line hr l)
    (by simpa using hr.ne')
  have hsq : radius x ^ 2 = x 0^2+x 1^2 := Real.sq_sqrt (by positivity)
  constructor
  · convert h 0 using 1
    · rfl
    · fin_cases l <;> simp [ux, uy, dr, da] <;> field_simp ; nlinarith
  · convert h 1 using 1
    · rfl
    · fin_cases l <;> simp [ux, uy, dr, da] <;> field_simp ; nlinarith

def Tangle (w f : ℝ → ℝ) (x : Space) := f (radius x / w (height x))

lemma Tangle_line {w f : ℝ → ℝ} (hw : Differentiable ℝ w) (hf : Differentiable ℝ f)
    {x : Space} (hr : 0 < radius x) (hp : 0 < w (height x)) (l : Fin 3) :
    let u := deriv f (radius x / w (height x)) / w (height x)
    HasDerivAt (Tangle w f ∘ line x l)
      (![u*ux x, u*uy x, axialSlope w f (height x) (radius x)] l) 0 := by
  have h := (hw _).hasDerivAt.comp 0 (coord_deriv x l 2)
  have ht := (hf _).hasDerivAt.comp 0 ((dr_line hr l).div h (by simpa [height] using hp.ne'))
  dsimp only
  convert ht using 1
  · rfl
  · unfold height at hp
    fin_cases l <;> simp [dr, axialSlope, height] <;> field_simp

lemma disk_sph (β θ : ℝ) (x : Space) :
    disk β θ x = sph (ca (ux x) (uy x) β) (sa (ux x) (uy x) β) θ := by
  simp [disk, sph, ca, sa, ux, uy, sub_div, add_div, div_mul_eq_mul_div]

lemma scaled_valid (β : ℝ) {w f : ℝ → ℝ} (hw : Differentiable ℝ w) (hf : Differentiable ℝ f)
    {x : Space} (hr : 0 < radius x) (hp : 0 < w (height x)) :
    Valid (fun y => disk β (Tangle w f y) y) (innerJet β w f (height x) (radius x)) x := by
  let u := deriv f (radius x / w (height x)) / w (height x)
  let a := (Real.sin (Tangle w f x)/(radius x / w (height x))) / w (height x)
  let v := axialSlope w f (height x) (radius x)
  simp_rw [disk_sph]
  refine sph_valid _ _ _ x _ ![u*ux x,u*uy x,v] ![-a*uy x,a*ux x,0] (da x)
    (phase_unit _ _ _ (u_unit hr)) (cyl_rows _ _ β _ u a v (u_unit hr)) (Tangle_line hw hf hr hp)
    ?_ ?_ ?_
  · intro l
    obtain ⟨hac,hbc⟩ := du_line hr l
    convert (hac.mul_const (Real.cos β)).sub (hbc.mul_const (Real.sin β)) using 1
    · rfl
    · unfold sa; ring
  · intro l
    obtain ⟨hac,hbc⟩ := du_line hr l
    convert (hac.mul_const (Real.sin β)).add (hbc.mul_const (Real.cos β)) using 1
    · rfl
    · unfold ca; ring
  · intro l
    fin_cases l <;> simp [a, da] <;> field_simp
end Nematic.Tubes
