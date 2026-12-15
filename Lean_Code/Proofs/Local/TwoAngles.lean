import Lean_Code.Proofs.Global.Two
import Lean_Code.Proofs.Volume.Trig
import Lean_Code.Proofs.Tilt

/-! R2 lines 2790–2804. When the tilt condition fails, each possible
occurrence of the longer edge has angle strictly greater than 2π/7. -/
noncomputable section
namespace CFMPA.Two
open CFMP7 CFMP7.Spec CFMP7.Realization Real Set

private theorem angle_large {a b c d e f : ℝ}
    (h : Gram.num a b c d e f / √(Gram.face a b d * Gram.face a c e) ≤ 28/45) :
    2*π/7 < Gram.angle a b c d e f := by
  have hc := h.trans_lt Volume.cos7
  unfold Gram.angle
  rw [← Real.arccos_cos (show 0 ≤ 2*π/7 by positivity) (show 2*π/7 ≤ π by linarith [pi_pos])]
  by_contra! hle
  have ht := Real.arccos_le_arccos hc.le
  have hs := le_antisymm hle ht
  have hu := Real.arccos_pos.mpr (hc.trans_le (cos_le_one _))
  have hl : -1 < Gram.num a b c d e f / √(Gram.face a b d * Gram.face a c e) := by
    apply Real.arccos_lt_pi.mp
    rw [hs, Real.arccos_cos (by positivity) (by linarith [pi_pos])]
    linarith [pi_pos]
  exact hc.ne (by
    rw [← Real.cos_arccos hl.le (hc.trans_le (cos_le_one _)).le,hs,
      Real.arccos_cos (by positivity) (by linarith [pi_pos])])

theorem opposite {a u f : ℝ} (hu : 1 < u) (hf : u ≤ f) (h : 1+3*u ≤ 2*a) :
    2*π/7 < Gram.angle a u u u u f := by
  have ha : 1 < a := by linarith
  have hr := Gram.face_pos ha.le hu.le hu.le
  apply angle_large
  rw [← sq,Real.sqrt_sq hr.le,div_le_iff₀ hr]
  have hh : 2*(2*u^2 - (a-1)*f) ≤ a-1+2*u^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr ha.le),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*u+1 by linarith),sq_nonneg (u-1),hu]
  unfold Gram.num Gram.face
  unfold Gram.face at hr
  linarith only [hr, mul_le_mul_of_nonneg_left hh (show 0 ≤ a+1 by linarith)]

theorem adjacent {a u : ℝ} (hu : 1 < u) (h : 1+3*u ≤ 2*a) :
    2*π/7 < Gram.angle a a u u u u := by
  have ha : 1 < a := by linarith
  have hr := Gram.face_pos ha.le ha.le hu.le
  have hs := Gram.face_pos ha.le hu.le hu.le
  have ht : 4*(a+1)*(u+1) ≤ 3*(2*a^2+u-1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ 6*a+5*u-1 by linarith),sq_nonneg (u-1),hu]
  have hh : 8*u^2*((a+1)*(u+1)) ≤ 3*((a-1+2*u^2)*(2*a^2+u-1)) := by
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg u),
      mul_nonneg (sub_nonneg.mpr ha.le) (show 0 ≤ 2*a^2+u-1 by nlinarith)]
  have he : 8*(Gram.num a a u u u u)^2 ≤ 3*(Gram.face a a u * Gram.face a u u) := by
    unfold Gram.num Gram.face
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (a+1)*(u+1) by positivity)]
  apply angle_large
  have hq := mul_pos hr hs
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hq)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hq.le]
  linarith only [he,hq]

end CFMPA.Two
