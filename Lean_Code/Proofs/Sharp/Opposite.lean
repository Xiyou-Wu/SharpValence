import Lean_Code.Foundations.Geometry.Gram

/-! R2 §11, L2566–2579. Compare the unclipped cosines algebraically,
then check strictness survives both clipping endpoints. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7.Gram

private theorem anti_clipped {x y : ℝ} (h : x < y) (hx : x < 1) (hy : 0 < y) :
    Real.arccos y < Real.arccos x := by
  rcases le_or_gt x (-1) with hl | hl
  · rw [Real.arccos_of_le_neg_one hl]
    exact Real.arccos_lt_pi.mpr (by linarith)
  rcases le_or_gt y 1 with hu | hu
  · exact Real.arccos_lt_arccos hl.le h hu
  · rw [Real.arccos_of_one_le hu.le]
    exact Real.arccos_pos.mpr hx

private theorem mixed_gap {a b u : ℝ} (ha : 1 < a) (hu : 1 < u)
    (hub : u < b) (h : 0 < 2*u+1-a) :
    (2*u+1-a)^2 * face a b u < (b+u+1-a)^2 * face a u u := by
  have hh : 0 < (b-u) * (2*(2*u+1-a)*(a+1)*(a-1)*(1+u) + 2*(b-u)*(a-1)*(u+1)^2) := by
    have := sub_pos.mpr ha
    have := sub_pos.mpr hub
    positivity
  apply sub_pos.mp
  convert hh using 1
  unfold face
  ring

theorem opposite_angle {a b u : ℝ} (ha : 1 < a) (hu : 1 < u)
    (hub : u < b) (hab : a ≤ b) :
    angle a b u u u u < angle a u u u u b := by
  have hk := face_pos ha.le hu.le hu.le
  have hj := face_pos ha.le (hu.trans hub).le hu.le
  have hd := Real.sqrt_pos.mpr (mul_pos hj hk)
  have he : num a b u u u u = u * (a+1) * (b+u+1-a) := by unfold num; ring
  have he' : num a u u u u u = u * (a+1) * (2*u+1-a) := by unfold num; ring
  have hp : 0 < u * (a+1) := by positivity
  have hb : 0 < b+u+1-a := by linarith
  have hx : num a u u u u b < face a u u := by
    have h := mul_pos (sub_pos.mpr ha) (mul_pos (by linarith : 0 < a+1) (by linarith : 0 < b+1))
    unfold num face
    linarith only [h]
  have hmid : num a u u u u b < num a u u u u u := by
    have h := mul_pos (show 0 < a^2-1 by nlinarith) (sub_pos.mpr hub)
    unfold num
    linarith only [h]
  rw [angle,angle,Real.sqrt_mul_self hk.le,he]
  refine anti_clipped ?_ ((div_lt_one hk).mpr hx) (div_pos (mul_pos hp hb) hd)
  apply (div_lt_div_of_pos_right hmid hk).trans
  rw [he', div_lt_div_iff₀ hk hd, mul_assoc, mul_assoc (u * (a+1))]
  apply mul_lt_mul_of_pos_left _ hp
  rcases le_or_gt (2*u+1-a) 0 with h|h
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h hd.le) (mul_pos hb hk)
  rw [← sq_lt_sq₀ (mul_pos h hd).le (mul_pos hb hk).le,
    mul_pow, mul_pow, Real.sq_sqrt (mul_pos hj hk).le, pow_two (face a u u),
    ← mul_assoc, ← mul_assoc]
  exact mul_lt_mul_of_pos_right (mixed_gap ha hu hub h) hk

end CFMPA.Sharp
