import Lean_Code.Foundations.Descent.Marked

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

private theorem tangent_sq (x : H) (v : V4) :
    0 ≤ lorentz v v + (lorentz v x.val)^2 := by
  let a := lorentz v x.val
  have h : lorentz (v + a • x.val) x.val = 0 := by
    rw [lorentz_add,lorentz_scale,x.property.1]
    unfold a
    ring
  have e := (tangent_positive x _ h).1
  rw [lorentz_add,lorentz_scale,lorentz_swap x.val _, h, lorentz_swap v _,
    lorentz_add,lorentz_scale,lorentz_swap x.val v] at e
  unfold a at e
  linarith

theorem wall_estimate (x : H) {n w : V4} {D : ℝ} (hd : 0 ≤ D)
    (hn : lorentz n n = 1) (hw : lorentz w w ≤ 0)
    (hx : |lorentz n x.val| ≤ D) (hwx : 0 < -lorentz w x.val) :
    -lorentz w n ≤ (1+(D+1)^2) * (-lorentz w x.val) := by
  let b := -lorentz w x.val
  have hb : 0 < b := hwx
  have e := tangent_sq x (w + b • n)
  have he : lorentz (w+b • n) (w+b • n) = lorentz w w + 2*b*lorentz w n + b^2 := by
    rw [lorentz_add, lorentz_scale,lorentz_swap w _,lorentz_swap n _,lorentz_add,
      lorentz_scale,lorentz_swap n w,lorentz_add,lorentz_scale,hn]
    ring
  rw [he,lorentz_add,lorentz_scale,show lorentz w x.val = -b by simp [b],
      show -b + b*lorentz n x.val = b*(lorentz n x.val-1) by ring,mul_pow] at e
  have le : (lorentz n x.val-1)^2 ≤ (D+1)^2 :=
    sq_le_sq.mpr ((abs_sub _ _).trans (by rw [abs_one,abs_of_nonneg (by linarith : 0 ≤ D+1)]; linarith))
  change -lorentz w n ≤ (1+(D+1)^2)*b
  apply le_of_mul_le_mul_left _ hb
  nlinarith [mul_le_mul_of_nonneg_left le (sq_nonneg b),sq_nonneg ((D+1)*b)]

theorem large_time (x : H) {v : V4} {D c : ℝ} (hc : 0 < c)
    (hv : lorentz v v ≤ -c) (h : 0 ≤ -lorentz v x.val) (hl : -lorentz v x.val ≤ D) :
    c * x.val 0 ≤ 2 * D * v 0 := by
  have hp := x.property.2
  have sq : 0 ≤ 2 * v 0 * x.val 0 * (-lorentz v x.val) +
      (x.val 0)^2 * lorentz v v - (v 0)^2 := by
    have hu := x.property.1
    have he : 2 * v 0 * x.val 0 * (-lorentz v x.val) +
        (x.val 0)^2 * lorentz v v - (v 0)^2 =
        (v 0 * x.val 1 - x.val 0 * v 1)^2 + (v 0 * x.val 2 - x.val 0 * v 2)^2 +
        (v 0 * x.val 3 - x.val 0 * v 3)^2 := by
      unfold lorentz at *
      linear_combination -(v 0)^2 * hu
    rw [he]
    positivity
  have he : c * x.val 0 ≤ 2 * (-lorentz v x.val) * v 0 := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (x.val 0)),sq_nonneg (v 0)]
  have hpv : 0 < v 0 := pos_of_mul_pos_right ((mul_pos hc hp).trans_le he) (by positivity)
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith) hpv.le)

end
end CFMP7.Descent.Rigidity
