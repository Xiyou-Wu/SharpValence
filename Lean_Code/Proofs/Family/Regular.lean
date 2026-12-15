import Lean_Code.Proofs.Volume.Regular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! R2 §11, regular volume estimate. We use dyadic subdivision of the
support inequalities instead of interchanging a derivative and an
integral at the ideal endpoint. -/
noncomputable section
namespace CFMPA.Family.Reg
open CFMPA.Global CFMPA.Volume CFMP7 CFMP7.Cell Real Filter Topology

theorem regular_ratio {t : ℝ} (ht : 0 < t) (hu : t ≤ 2*π/7) :
    (2*cos t-1) * cosh (rLen t) = cos t := by
  obtain ⟨hl,ha,_⟩ := rLen_properties 0 t ht hu
  let a := cosh (rLen t)
  have he : Gram.angle a a a a a a = t := congrFun ha 0
  have hp : 1 < a := one_lt_cosh.mpr hl.ne'
  have hd := Hessian.delta_of_angle hp hp.le hp.le hp.le hp.le
    (show Gram.angle a a a a a a ∈ Set.Ioo 0 π by rw [he]; exact ⟨ht,by linarith [pi_pos]⟩)
  have hc := Gram.cos_angle hp.le hp.le hp.le hp.le hp.le hd.le
  have hf := Gram.face_pos hp.le hp.le hp.le
  rw [he,sqrt_mul_self hf.le] at hc
  change _ * a = _
  rw [hc]
  field_simp
  unfold Gram.num Gram.face
  ring

theorem length_small {t : ℝ} (ht : 0 < t) (hu : t ≤ π/5) :
    rLen t ≤ 29/20*t := by
  have h := regular_ratio ht (by linarith [pi_pos])
  have hl := (rLen_properties 0 t ht (by linarith [pi_pos])).1
  have ht2 : t^2 ≤ 1/2 := by
    have H : t ≤ 7/10 := by linarith [pi_lt_d2]
    nlinarith
  have hc : 1 - t^2/2 ≤ cos t := one_sub_sq_div_two_le_cos
  have hc' : 3/4 ≤ cos t := by linarith
  have hs : rLen t ^ 2 / 2 ≤ cosh (rLen t)-1 := by
    have H := sq_le_sq₀ (by positivity : 0 ≤ rLen t/2) (sinh_nonneg_iff.mpr (by positivity : 0 ≤ rLen t/2))
    have K := H.mpr (self_le_sinh_iff.mpr (by positivity))
    have D := cosh_two_mul (rLen t/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at D
    linarith only [K,D,cosh_sq_sub_sinh_sq (rLen t/2)]
  have he : cosh (rLen t)-1 ≤ t^2 := by
    have hpos : 0 ≤ cosh (rLen t)-1 := sub_nonneg.mpr (one_le_cosh _)
    nlinarith [mul_nonneg hpos (sub_nonneg.mpr hc')]
  nlinarith [sq_nonneg t]

def rad (t : ℝ) := if t = 0 then 0 else rLen t
def R (v t : ℝ) := obj (cov (2*v)) (diag t) (diag (rad t))

theorem rad_nonneg {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 2*π/7) : 0 ≤ rad t := by
  unfold rad
  split
  · exact le_rfl
  · exact (rLen_properties 0 t (lt_of_le_of_ne ht (Ne.symm (by assumption))) hu).1.le

theorem R_regular (v : ℝ) {t : ℝ} (ht : 0 < t) (hu : t ≤ 2*π/7) :
    R v t = regular (F v) t := by
  unfold R rad
  rw [if_neg ht.ne']
  exact (rLen_properties v t ht hu).2.2

theorem R_zero (v : ℝ) : R v 0 = v := by
  have he : diag (rad 0) = (0:Cell.Six) := by funext i; simp [diag,rad]
  rw [R,obj,he,cov_zero]
  simp

theorem step (v : ℝ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ π/5) :
    R v x - R v y ≤ 87/20 * y * (y-x) := by
  rcases h.eq_or_lt with he|hl
  · subst y
    simp
  have h7 : y ≤ 2*π/7 := by linarith [pi_pos]
  have yp := hx.trans_lt hl
  have hr := (rLen_properties v y yp h7).1
  have B := cov_support (2*v) (x := diag (rad x)) (y := diag (rLen y))
    (fun _ => rad_nonneg hx (h.trans h7)) (fun _ => hr.le)
  have ax : angle (diag (rad x)) = diag x := by
    rcases hx.eq_or_lt with e|e
    · subst x
      funext i
      change angle (diag (rad 0)) i = 0
      rw [show rad 0 = 0 by simp [rad]]
      simp only [angle,diag,cosh_zero]
      exact Gram.angle_zero _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl
    · rw [rad,if_neg e.ne']
      exact (rLen_properties v x e (h.trans h7)).2.1
  rw [angleForm_apply,ax] at B
  rw [R,R,obj,obj,show rad y = rLen y from if_neg yp.ne']
  simp [diag] at B ⊢
  linarith only [B,mul_le_mul_of_nonneg_right (length_small yp hy) (sub_nonneg.mpr h)]

theorem dyadic (v : ℝ) (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ π/5) :
    R v x - R v y ≤ 87/40 * (y^2 - x^2 + (1/2:ℝ)^m * (y-x)^2) := by
  induction m generalizing x y with
  | zero =>
    rw [pow_zero]
    linarith only [step v hx h hy]
  | succ m ih =>
    have H := ih hx (show x ≤ (x+y)/2 by linarith) (by linarith)
    have K := ih (show 0 ≤ (x+y)/2 by linarith) (show (x+y)/2 ≤ y by linarith) hy
    rw [pow_succ _ m]
    linarith only [H,K]

theorem loss (v : ℝ) {t : ℝ} (ht : 0 < t) (hu : t ≤ π/5) :
    v - regular (F v) t < 9*t^2/4 := by
  have H := dyadic v 6 (x := 0) (y := t) le_rfl ht.le hu
  rw [R_zero,R_regular v ht (by linarith [pi_pos])] at H
  linarith only [H,sq_pos_of_pos ht]

theorem ceiling (v : ℝ) {t : ℝ} (ht : 0 < t) (hu : t ≤ 2*π/7) :
    regular (F v) t ≤ v := by
  obtain ⟨hl,ha,ho⟩ := rLen_properties v t ht hu
  have H := cov_support (2*v) (x := diag (rLen t)) (y := 0)
    (fun _ => hl.le) (fun _ => le_rfl)
  rw [angleForm_apply,ha,cov_zero] at H
  rw [← ho,obj]
  simp [diag] at H ⊢
  linarith

end CFMPA.Family.Reg
