import Lean_Code.Foundations.Geometry.FacePatch

/-! Ordered edge frames. The first and second spatial coordinates are
the transverse plane. Positive orientation starts at the third vertex. -/

noncomputable section
namespace CFMP7.Frame.Edge
open Realization Hyperbolic Spec Real
variable {A B : Realization.Gram}

def width (A : Realization.Gram) (τ : Equiv.Perm Idx) : ℝ :=
  let q := slots (reorder A τ)
  Gram.angle (q 0) (q 1) (q 2) (q 3) (q 4) (q 5)

theorem width_mem (h : Ordinary A) (τ : Equiv.Perm Idx) :
    width A τ ∈ Set.Ioo 0 π := by
  have hp := slots_pos (reorder A τ)
  exact Gram.angle_mem (hp 0) (hp 1).le (hp 2).le (hp 3).le (hp 4).le (reordered h τ)

def spin (α : ℝ) : V4 ≃ₗ[ℝ] V4 where
  toFun u := ![u 0, cos α * u 2 - sin α * u 3, sin α * u 2 + cos α * u 3, u 1]
  invFun v := ![v 0,v 3,cos α * v 1 + sin α * v 2,cos α * v 2 - sin α * v 1]
  left_inv u := by
    funext j
    fin_cases j <;> simp
    · linear_combination u 2 * cos_sq_add_sin_sq α
    · linear_combination u 3 * cos_sq_add_sin_sq α
  right_inv v := by
    funext j
    fin_cases j <;> simp
    · linear_combination v 1 * cos_sq_add_sin_sq α
    · linear_combination v 2 * cos_sq_add_sin_sq α
  map_add' u v := by funext j; fin_cases j <;> simp <;> ring
  map_smul' t v := by funext j; fin_cases j <;> simp <;> ring

def radial (h : Ordinary A) (τ : Equiv.Perm Idx) (α : ℝ) :=
  (orderedFrame h τ).trans (spin α)

theorem radial_form (h : Ordinary A) (τ : Equiv.Perm Idx) (α : ℝ) (x y : Vec) :
    lorentz (radial h τ α x) (radial h τ α y) = form A x y := by
  rw [← ordered_form h τ]
  generalize he : orderedFrame h τ x = u
  generalize he' : orderedFrame h τ y = v
  simp only [radial,LinearEquiv.trans_apply,he,he']
  simp [lorentz,spin]
  linear_combination (u 2 * v 2 + u 3 * v 3) * cos_sq_add_sin_sq α

def leg (a b d : ℝ) := Gram.face a b d / √((a^2-1)*Gram.face a b d)

theorem leg_pos {a b d : ℝ} (ha : 1 < a) (hb : 1 < b) (hd : 1 < d) :
    0 < leg a b d := by
  have h := Gram.face_pos ha.le hb.le hd.le
  exact div_pos h (sqrt_pos.mpr (mul_pos (by nlinarith only [ha]) h))

private theorem coefficients {s d e n w : ℝ} (hs : 0 < s) (hd : 0 < d) (he : 0 < e)
    (hw : 0 < w) :
    e / √(s*e) * (n / √(d*e)) = n / √(s*d) ∧
    e / √(s*e) * (√s*√w / √(d*e)) = √(w/d) := by
  rw [sqrt_mul hs.le, sqrt_mul hd.le, sqrt_mul hs.le, sqrt_div hw.le]
  have hs' := (sqrt_pos.mpr hs).ne'
  have he' := (sqrt_pos.mpr he).ne'
  have hd' := (sqrt_pos.mpr hd).ne'
  constructor
  · field_simp
    rw [sq_sqrt he.le]
  · field_simp
    rw [sq_sqrt he.le]

theorem transverse (h : Ordinary A) (τ : Equiv.Perm Idx) (α : ℝ) (x : Vec) :
    let q := slots (reorder A τ)
    let u := leg (q 0) (q 1) (q 3) * x (τ 2)
    let v := leg (q 0) (q 2) (q 4) * x (τ 3)
    radial h τ α x 1 = u*cos α + v*cos (α + width A τ) ∧
    radial h τ α x 2 = u*sin α + v*sin (α + width A τ) := by
  intro q u v
  have hp : ∀ i, 1 < q i := slots_pos _
  have hw : 0 < Δ q := reordered h τ
  have hd := D_pos hp
  have he : 0 < E q := Gram.face_pos (hp 0).le (hp 2).le (hp 4).le
  have hs := S_pos (hp 0)
  have hc : cos (width A τ) = P q / √(D q * E q) :=
    Gram.cos_angle (hp 0).le (hp 1).le (hp 2).le (hp 3).le (hp 4).le hw.le
  have ht : sin (width A τ) = √(S q)*√(Δ q) / √(D q * E q) :=
    Gram.sin_angle (hp 0).le (hp 1).le (hp 2).le (hp 3).le (hp 4).le hw.le
  obtain ⟨H,K⟩ := coefficients (n := P q) hs hd he hw
  have hl : orderedFrame h τ x 2 = u + v*cos (width A τ) := by
    change (D q * x (τ 2) + P q * x (τ 3))/√(S q * D q) =
      D q / √(S q * D q) * x (τ 2) + E q / √(S q * E q) * x (τ 3) * _
    rw [hc,mul_right_comm _ (x (τ 3)),H]
    ring
  have hr : orderedFrame h τ x 3 = v*sin (width A τ) := by
    change √(Δ q / D q) * x (τ 3) = E q / √(S q * E q) * x (τ 3) * _
    rw [ht,mul_right_comm _ (x (τ 3)),K]
  change cos α * orderedFrame h τ x 2 - sin α * orderedFrame h τ x 3 = _ ∧
    sin α * orderedFrame h τ x 2 + cos α * orderedFrame h τ x 3 = _
  rw [hl,hr,cos_add,sin_add]
  constructor <;> ring

end CFMP7.Frame.Edge
