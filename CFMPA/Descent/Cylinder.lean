import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-! R2 §6. The principal angular difference has the triangle inequality
even when the two increments cross the negative real ray. -/
noncomputable section
namespace CFMPA.Annulus
open Real

theorem arg_swap {z w : ℂ} (_hz : z ≠ 0) (_hw : w ≠ 0) :
    |(z/w).arg| = |(w/z).arg| := by
  rw [← inv_div,Complex.abs_arg_inv]

theorem arg_triangle {z w a : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (ha : a ≠ 0) :
    |(z/w).arg| ≤ |(z/a).arg| + |(a/w).arg| := by
  rcases le_or_gt π (|(z/a).arg| + |(a/w).arg|) with h|h
  · exact (Complex.abs_arg_le_pi _).trans h
  have H := abs_add_le (z/a).arg (a/w).arg
  have hh := abs_lt.mp (H.trans_lt h)
  have he := Complex.arg_mul (div_ne_zero hz ha) (div_ne_zero ha hw) ⟨hh.1,hh.2.le⟩
  rw [div_mul_div_cancel₀ ha] at he
  rw [he]; exact H

theorem arg_triangle' {z w a : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (ha : a ≠ 0) :
    |(z/w).arg| ≤ |(z/a).arg| + |(w/a).arg| := by
  rw [arg_swap hw ha]
  exact arg_triangle hz hw ha

structure Ang where
  val : ℂ
  property : val ≠ 0

instance : PseudoMetricSpace Ang where
  dist x y := |(x.val/y.val).arg|
  dist_self x := by simp
  dist_comm x y := arg_swap x.property y.property
  dist_triangle x y z := arg_triangle x.property z.property y.property

@[simp] theorem Ang.dist_eq (x y : Ang) : dist x y = |(x.val/y.val).arg| := rfl

def cylinder (t : ℝ) (z : ℂ) (s : ℝ) (w : ℂ) :=
  Real.sqrt ((t-s)^2 + (z/w).arg^2)

private theorem hypot {x y a b c : ℝ} (h : |c| ≤ |a| + |b|) :
    √((x+y)^2+c^2) ≤ √(x^2+a^2) + √(y^2+b^2) := by
  have hh : x*y + |a| * |b| ≤ √(x^2+a^2)*√(y^2+b^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg (x* |b|-y* |a|),show x^2* |b|^2 = x^2*b^2 by rw [sq_abs],
      show y^2* |a|^2 = y^2*a^2 by rw [sq_abs],show |a|^2* |b|^2 = a^2*b^2 by rw [sq_abs,sq_abs]]
  have hc := sq_le_sq.mpr (h.trans (le_abs_self _))
  rw [add_sq,sq_abs,sq_abs] at hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity),add_sq (√(_)),sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith

theorem cylinder_triangle (t s u : ℝ) {z w a : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (ha : a ≠ 0) :
    cylinder t z s w ≤ cylinder t z u a + cylinder u a s w := by
  have h := hypot (x := t-u) (y := u-s) (arg_triangle hz hw ha)
  rw [sub_add_sub_cancel] at h
  exact h

theorem cylinder_swap (t s : ℝ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    cylinder t z s w = cylinder s w t z := by
  unfold cylinder
  rw [← sq_abs (z/w).arg,arg_swap hz hw,sq_abs,sub_sq_comm]

end CFMPA.Annulus
