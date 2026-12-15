import Lean_Code.Foundations.Descent.WallStepChart
import Lean_Code.Foundations.Annulus.PlanePacking

noncomputable section
namespace CFMP7.Descent.Rigidity.WallStep
open Spec Real Set Metric Annulus

private theorem centers {first second : V4} {r s : ℝ}
    (hu : lorentz first first = 1) (hv : lorentz second second = 1)
    (hr : r * (first 0 + first 3) = 1) (hs : s * (second 0 + second 3) = 1) :
    dist (r • flat first) (s • flat second) ^ 2 - (r+s)^2 =
      2*r*s*(-lorentz first second - 1) := by
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,flat]
  unfold lorentz at *
  linear_combination r^2 * hu + s^2 * hv +
    (r * (first 0 - first 3) - s * (second 0 - second 3)) * (hr - hs)

private theorem disk_form {point : V4} {r : ℝ} (unit : lorentz point point = 1)
    (den : r * (point 0 + point 3) = 1) (z : ℂ) :
    dist z (r • flat point)^2 - r^2 = -r * lorentz (stereo z) point := by
  change _ = -r * (-((1+‖z‖^2)*point 0) + 2*z.re*point 1 + 2*z.im*point 2 +
    (1-‖z‖^2)*point 3)
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,flat]
  unfold lorentz at unit
  linear_combination r^2 * unit + (r*(point 0-point 3) - (z.re^2+z.im^2)) * den

abbrev Other {I : Type} (p : Fin 2 → I) := {i : I // i ≠ p 0 ∧ i ≠ p 1}

variable {I : Type} {K : Set H} {n : I → V4} {p : Fin 2 → I}

structure Chart (K : Set H) (n : I → V4) (p : Fin 2 → I) extends Axis (n (p 0)) (n (p 1)) where
  walls : Walls K n

namespace Chart
variable (chart : Chart K n p)

def vec (i : I) := chart.move (n i)
def rad (i : Other p) := (chart.vec i.val 0 + chart.vec i.val 3)⁻¹
def center (i : Other p) := chart.rad i • flat (chart.vec i.val)

theorem unit (i : I) : lorentz (chart.vec i) (chart.vec i) = 1 :=
  (chart.iso _ _).trans (chart.walls.unit _)

theorem sep {i j : I} (ne : i ≠ j) : lorentz (chart.vec i) (chart.vec j) ≤ -1 :=
  (chart.iso _ _).trans_le (chart.walls.sep ne)

theorem range_rad (i : Other p) : 0 < chart.rad i ∧ chart.rad i < exp chart.height ∧
    chart.rad i * (chart.vec i.val 0 + chart.vec i.val 3) = 1 := by
  have left := chart.sep i.property.1
  have right := chart.sep i.property.2
  rw [show chart.vec (p 0) = _ from chart.first] at left
  rw [show chart.vec (p 1) = _ from chart.second] at right
  simp [lorentz] at left right
  have pos : 0 < sinh chart.height := by
    rw [sinh_eq]; exact div_pos (sub_pos.mpr (exp_strictMono (by linarith [chart.pos]))) (by norm_num)
  have bound : 1 ≤ (chart.vec i.val 0 + chart.vec i.val 3) * sinh chart.height := by
    linarith [mul_le_mul_of_nonpos_left (sinh_lt_cosh chart.height).le (show chart.vec i.val 3 ≤ 0 by linarith)]
  have den := pos_of_mul_pos_left (zero_lt_one.trans_le bound) pos.le
  unfold rad
  refine ⟨inv_pos.mpr den,?_,inv_mul_cancel₀ den.ne'⟩
  rw [inv_lt_iff_one_lt_mul₀ den,← cosh_add_sinh]
  nlinarith [mul_pos den (cosh_pos chart.height)]

theorem bounds (i : Other p) : 1 ≤ ‖chart.center i‖ - chart.rad i ∧
    ‖chart.center i‖ + chart.rad i ≤ exp chart.height := by
  obtain ⟨positive,small,den⟩ := chart.range_rad i
  have left : (1:ℝ) * (chart.vec (p 0) 0 + chart.vec (p 0) 3) = 1 := by
    simp [vec,chart.first]
  have right : -exp chart.height * (chart.vec (p 1) 0 + chart.vec (p 1) 3) = 1 := by
    rw [show chart.vec (p 1) = _ from chart.second]
    change -exp chart.height * (sinh chart.height + -cosh chart.height) = 1
    rw [show sinh chart.height + -cosh chart.height = -exp (-chart.height) by
      rw [← cosh_sub_sinh]; ring,neg_mul_neg,← exp_add,add_neg_cancel,exp_zero]
  have low := centers (chart.unit _) (chart.unit _) den left
  have high := centers (chart.unit _) (chart.unit _) den right
  have origin (j : Fin 2) : flat (chart.vec (p j)) = 0 := by
    fin_cases j <;> apply Complex.ext <;> simp [flat,vec,chart.first,chart.second]
  rw [origin,smul_zero,dist_zero_right] at low high
  unfold center
  constructor
  · have h := mul_nonneg positive.le (show 0 ≤ -lorentz (chart.vec i.val) (chart.vec (p 0)) - 1 by
      linarith [chart.sep i.property.1])
    nlinarith [norm_nonneg (chart.rad i • flat (chart.vec i.val))]
  · have h := mul_nonneg (mul_nonneg positive.le (exp_pos chart.height).le)
      (show 0 ≤ -lorentz (chart.vec i.val) (chart.vec (p 1)) - 1 by linarith [chart.sep i.property.2])
    nlinarith [norm_nonneg (chart.rad i • flat (chart.vec i.val))]

theorem apart : Pairwise (fun i j => Disjoint (ball (chart.center i) (chart.rad i))
    (ball (chart.center j) (chart.rad j))) := by
  intro i j ne
  obtain ⟨ri,_,hi⟩ := chart.range_rad i
  obtain ⟨rj,_,hj⟩ := chart.range_rad j
  have bound := centers (chart.unit _) (chart.unit _) hi hj
  have neg := chart.sep (show i.val ≠ j.val from fun he => ne (Subtype.ext he))
  apply ball_disjoint_ball
  unfold center
  have h := mul_nonneg (mul_nonneg ri.le rj.le)
    (show 0 ≤ -lorentz (chart.vec i.val) (chart.vec j.val) - 1 by linarith)
  nlinarith [dist_nonneg (x := chart.rad i • flat (chart.vec i.val))
    (y := chart.rad j • flat (chart.vec j.val))]

include chart in
theorem countable : Countable (Other p) :=
  Pairwise.countable_of_isOpen_disjoint (s := fun i => ball (chart.center i) (chart.rad i))
    chart.apart (fun _ => isOpen_ball) (fun i => ⟨_,mem_ball_self (chart.range_rad i).1⟩)

theorem disk_eq (z : ℂ) (i : Other p) :
    dist z (chart.center i)^2 - chart.rad i ^ 2 =
      -chart.rad i * chart.mass z * lorentz (light (chart.sky z)) (n i.val) := by
  have eq := disk_form (chart.unit i.val) (chart.range_rad i).2.2 z
  unfold vec at eq
  rw [← chart.lift_dot,(chart.sky_data z).2,lorentz_scale,← mul_assoc] at eq
  exact eq

theorem inner_eq (z : ℂ) : chart.mass z * lorentz (light (chart.sky z)) (n (p 0)) = 1-‖z‖^2 := by
  rw [← lorentz_scale,← (chart.sky_data z).2,chart.lift_dot,chart.first]
  simp [lorentz,stereo]

theorem outer_eq (z : ℂ) : exp chart.height * chart.mass z * lorentz (light (chart.sky z)) (n (p 1)) =
    ‖z‖^2 - exp chart.height ^ 2 := by
  rw [mul_assoc,← lorentz_scale,← (chart.sky_data z).2,chart.lift_dot,chart.second]
  change exp chart.height * (-((1+‖z‖^2)*sinh chart.height) + 2*z.re*0 + 2*z.im*0 +
    (1-‖z‖^2)* -cosh chart.height) = _
  rw [sinh_eq,cosh_eq,exp_neg]
  field_simp
  ring

end Chart
end CFMP7.Descent.Rigidity.WallStep
