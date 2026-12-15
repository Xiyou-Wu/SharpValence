import Lean_Code.Foundations.Descent.WallStepAxis

noncomputable section
namespace CFMP7.Descent.Rigidity.WallStep
open Spec Real Set Metric

def stereo (z : ℂ) : V4 := ![1+‖z‖^2,2*z.re,2*z.im,1-‖z‖^2]

theorem stereo_pair (z w : ℂ) : lorentz (stereo z) (stereo w) = -2 * dist z w ^ 2 := by
  change -((1+‖z‖^2)*(1+‖w‖^2)) + 2*z.re*(2*w.re) + 2*z.im*(2*w.im) +
    (1-‖z‖^2)*(1-‖w‖^2) = _
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem chord_pair {x y : Space} (hx : ∑ j, x j^2 = 1) (hy : ∑ j, y j^2 = 1) :
    chordSq x y = -2 * lorentz (light x) (light y) := by
  rw [chordSq,Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hx hy
  change _ = -2 * (-(1*1) + x 0*y 0 + x 1*y 1 + x 2*y 2)
  linear_combination hx + hy

def flat (point : V4) : ℂ := ⟨point 1,point 2⟩

def coord (point : V4) : ℂ := ((point 0 + point 3)⁻¹ : ℝ) • flat point

theorem stereo_coord {point : V4} (null : lorentz point point = 0)
    (den : 0 < point 0 + point 3) :
    stereo (coord point) = (2 / (point 0 + point 3)) • point := by
  have size : ‖coord point‖^2 = (point 0 - point 3) / (point 0 + point 3) := by
    rw [coord,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Complex.sq_norm,Complex.normSq_apply]
    change _ * (point 1 * point 1 + point 2 * point 2) = _
    field_simp
    unfold lorentz at null
    linarith only [null]
  unfold stereo
  rw [size]
  funext j
  fin_cases j <;> simp [coord,flat,Complex.smul_re,Complex.smul_im,-Complex.real_smul] <;>
    field_simp <;> ring

variable {u v : V4}

namespace Axis
variable (axis : Axis u v)

def lift (z : ℂ) := axis.move.symm (stereo z)
def mass (z : ℂ) := axis.lift z 0
def sky (z : ℂ) := direction (axis.lift z)
def proj (w : Space) := coord (axis.move (light w))

theorem move_lift (z : ℂ) : axis.move (axis.lift z) = stereo z := axis.move.apply_symm_apply _

theorem lift_dot (z : ℂ) (vec : V4) : lorentz (axis.lift z) vec = lorentz (stereo z) (axis.move vec) := by
  rw [← axis.iso,axis.move_lift]

theorem null (z : ℂ) : lorentz (axis.lift z) (axis.lift z) = 0 := by
  rw [axis.lift_dot,axis.move_lift,stereo_pair,dist_self]; ring

theorem sky_data (z : ℂ) : (∑ i, axis.sky z i^2 = 1) ∧ axis.lift z = axis.mass z • light (axis.sky z) := by
  apply direction_unit (axis.null z)
  intro zero
  have eq := axis.move_lift z
  rw [zero,map_zero] at eq
  have time : 0 = 1 + ‖z‖^2 := congrFun eq 0
  nlinarith [sq_nonneg ‖z‖]

theorem mass_pos (z : ℂ) : 0 < axis.mass z := by
  have neg := (light_sign axis.foot.property.1 (axis.sky_data z).1).mp axis.foot.property.2
  have dot := axis.lift_dot z axis.foot.val
  rw [axis.origin,(axis.sky_data z).2,lorentz_scale] at dot
  have side : lorentz (stereo z) Frame.pole = -(1+‖z‖^2) := by simp [lorentz,stereo,Frame.pole]
  rw [side] at dot
  exact pos_of_mul_neg_left (dot.trans_lt (by have := sq_nonneg ‖z‖; linarith)) neg.le

theorem lift_cont : Continuous axis.lift := by
  have cont : Continuous stereo := by
    refine continuous_pi fun j => ?_
    fin_cases j
    · change Continuous (fun z : ℂ => 1 + ‖z‖^2); fun_prop
    · change Continuous (fun z : ℂ => 2*z.re); fun_prop
    · change Continuous (fun z : ℂ => 2*z.im); fun_prop
    · change Continuous (fun z : ℂ => 1 - ‖z‖^2); fun_prop
  exact axis.move.symm.continuous_of_finiteDimensional.comp cont

theorem sky_cont : Continuous axis.sky := by
  have hl := axis.lift_cont
  exact continuous_pi fun j => ((continuous_apply j.succ).comp hl).div
    ((continuous_apply 0).comp hl) (fun z => (axis.mass_pos z).ne')

theorem scaled_chord (z w : ℂ) :
    axis.mass z * axis.mass w * chordSq (axis.sky z) (axis.sky w) = 4 * dist z w ^ 2 := by
  have eq := axis.lift_dot z (axis.lift w)
  rw [axis.move_lift,stereo_pair,(axis.sky_data z).2,(axis.sky_data w).2,lorentz_scale,
    lorentz_swap _ (_ • _),lorentz_scale,lorentz_swap (light (axis.sky w))] at eq
  rw [chord_pair (axis.sky_data z).1 (axis.sky_data w).1]
  linear_combination -2 * eq

theorem sky_inj : Function.Injective axis.sky := by
  intro z w eq
  have ht := axis.scaled_chord z w
  rw [eq] at ht
  simp [chordSq] at ht
  exact ht

theorem proj_sky (z : ℂ) : axis.proj (axis.sky z) = z := by
  have eq := axis.move_lift z
  rw [(axis.sky_data z).2,map_smul] at eq
  let point := axis.move (light (axis.sky z))
  have den : axis.mass z * (point 0 + point 3) = 2 := by
    have ha : axis.mass z * point 0 = 1+‖z‖^2 := congrFun eq 0
    have hb : axis.mass z * point 3 = 1-‖z‖^2 := congrFun eq 3
    linarith
  have hp : 0 < point 0 + point 3 := pos_of_mul_pos_right (by rw [den]; norm_num) (axis.mass_pos z).le
  have ha : axis.mass z * point 1 = 2*z.re := congrFun eq 1
  have hb : axis.mass z * point 2 = 2*z.im := congrFun eq 2
  change coord point = z
  apply Complex.ext <;> simp only [coord,flat,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;>
    field_simp
  · apply mul_left_cancel₀ (axis.mass_pos z).ne'
    linear_combination ha - z.re * den
  · apply mul_left_cancel₀ (axis.mass_pos z).ne'
    linear_combination hb - z.im * den

theorem den_pos {w : Space} (hw : ∑ i, w i^2 = 1) (side : lorentz (light w) v ≤ 0) :
    0 < axis.move (light w) 0 + axis.move (light w) 3 := by
  have time := (light_sign axis.foot.property.1 hw).mp axis.foot.property.2
  rw [← axis.iso,axis.origin] at time
  simp [lorentz,Frame.pole] at time
  rw [← axis.iso,axis.second] at side
  simp [lorentz] at side
  apply pos_of_mul_pos_right _ (cosh_pos axis.height).le
  linarith [mul_lt_mul_of_pos_right (sinh_lt_cosh axis.height) time]

theorem sky_proj {w : Space} (hw : ∑ i, w i^2 = 1) (side : lorentz (light w) v ≤ 0) :
    axis.sky (axis.proj w) = w := by
  let point := axis.move (light w)
  have den := axis.den_pos hw side
  have nz := (div_pos (by norm_num : (0:ℝ) < 2) den).ne'
  have eq : axis.lift (axis.proj w) = (2 / (point 0 + point 3)) • light w := by
    apply axis.move.injective
    rw [axis.move_lift,map_smul]
    exact stereo_coord ((axis.iso _ _).trans (light_null hw)) den
  unfold sky
  rw [eq]
  funext j
  rw [direction,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ nz]
  fin_cases j <;> exact div_one _

end Axis
end CFMP7.Descent.Rigidity.WallStep
