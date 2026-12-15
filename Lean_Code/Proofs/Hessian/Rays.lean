import Lean_Code.Proofs.Hessian.NorthJac

/-! Exact integration along a ray and across a horizontal section. -/
noncomputable section
namespace CFMPA.Oct
open CFMPA.Density Set MeasureTheory Real

def sectionRate (t u : ℝ) := 1/(2*(2-u*(1+t^2)))
def logTerm (t : ℝ) := log (2/(1-t^2))/(1+t^2)

private theorem inner_pos {t u : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    0 < 2-u*(1+t^2) := by
  nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1),
    mul_le_mul_of_nonneg_right hu.2 (by positivity : 0 ≤ 1+t^2)]

theorem ray_eval {t u : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (hu : u ∈ Ioc (0:ℝ) 1) :
    (∫ s in Ioc (0:ℝ) (roof u), radial u t s) = sectionRate t u := by
  let A := 1+u^2*(1+t^2)/2
  have ha : 0 < A := by unfold A; positivity
  have hp := hu.1
  have hu' : 0 < 1+u := by positivity
  have hr : 0 ≤ roof u := by unfold roof; positivity
  have hq := inner_pos ht ⟨hp.le,hu.2⟩
  have he : 2-roof u*A = u*(2-u*(1+t^2))/(1+u) := by
    unfold A roof
    field_simp
    ring
  have hh (s : ℝ) (hs : s ∈ Icc 0 (roof u)) : 0 < 2-s*A := by
    have := div_pos (mul_pos hp hq) hu'
    linarith only [he,this,mul_le_mul_of_nonneg_right hs.2 ha.le]
  let F (s : ℝ) := (u/4)*s/(2-s*A)
  have hd (s : ℝ) (hs : s ∈ uIcc 0 (roof u)) : HasDerivAt F (radial u t s) s := by
    rw [uIcc_of_le hr] at hs
    have d := hasDerivAt_id' s
    convert (d.const_mul (u/4)).div ((d.mul_const A).const_sub 2) (hh s hs).ne' using 1
    unfold radial A
    ring
  have hc : ContinuousOn (radial u t) (Icc 0 (roof u)) :=
    continuousOn_const.div (show ContinuousOn (fun s => (2-s*A)^2) _ by fun_prop)
      fun s hs => (pow_pos (hh s hs) 2).ne'
  rw [← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hr)]
  unfold F sectionRate
  rw [he,roof]
  field_simp
  ring

theorem section_eval {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    (∫ u in Ioc (0:ℝ) 1, sectionRate t u) = logTerm t / 2 := by
  let A := 1+t^2
  have ha : 0 < A := by unfold A; positivity
  let F (u : ℝ) := -log (2-u*A)/(2*A)
  have hd (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : HasDerivAt F (sectionRate t u) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have hh : 0 < 2-u*A := inner_pos ht hu
    convert ((((hasDerivAt_id' u).mul_const A).const_sub 2).log hh.ne').neg.div_const (2*A) using 1
    change 1/(2*(2-u*A)) = _
    field_simp
  have hc : ContinuousOn (sectionRate t) (Icc 0 1) :=
    continuousOn_const.div (show ContinuousOn (fun u => 2*(2-u*A)) _ by fun_prop)
      fun u hu => (mul_pos zero_lt_two (inner_pos ht hu)).ne'
  have ht' : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc zero_le_one)]
  unfold F A logTerm
  rw [show (2:ℝ)-1*(1+t^2) = 1-t^2 by ring,zero_mul,sub_zero,
    Real.log_div (by norm_num) ht'.ne']
  field_simp
  ring

end CFMPA.Oct
