import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! R2 Lemma 7.2. Tangent arguments of geodesics in the conformal
upper half-plane. Curved geodesics are upper semicircles. -/
noncomputable section
namespace CFMPA.HalfPlane
open Real Set MeasureTheory

structure Arc where
  center : ℝ
  radius : ℝ
  pos : 0 < radius

namespace Arc
variable (g : Arc) {a b x : ℝ}

def height (x : ℝ) := √(g.radius^2 - (g.center - x)^2)
def incl (x : ℝ) := arcsin ((g.center-x)/g.radius)
def Covers (a b : ℝ) := ∀ x ∈ Icc a b, 0 < g.height x

theorem height_cont : Continuous g.height := by unfold height; fun_prop

theorem hsq (h : 0 < g.height x) :
    g.height x ^ 2 = g.radius^2 - (g.center - x)^2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp h).le

theorem ratio (h : 0 < g.height x) :
    (g.center-x)/g.radius ∈ Ioo (-1:ℝ) 1 := by
  have hh := Real.sqrt_pos.mp h
  rw [mem_Ioo,lt_div_iff₀ g.pos,div_lt_iff₀ g.pos]
  constructor <;> nlinarith [g.pos]

theorem incl_range (h : 0 < g.height x) :
    -(π / 2) < g.incl x ∧ g.incl x < π / 2 :=
  ⟨neg_pi_div_two_lt_arcsin.mpr (g.ratio h).1,arcsin_lt_pi_div_two.mpr (g.ratio h).2⟩

theorem incl_cos (h : 0 < g.height x) : cos (g.incl x) = g.height x / g.radius := by
  have hp := g.pos
  rw [incl,cos_arcsin,show 1-((g.center-x)/g.radius)^2 = (g.height x / g.radius)^2 by
    rw [div_pow,div_pow,g.hsq h]; field_simp,sqrt_sq (by positivity)]

theorem incl_sin (h : 0 < g.height x) :
    sin (g.incl x) = (g.center - x) / g.radius :=
  sin_arcsin (g.ratio h).1.le (g.ratio h).2.le

theorem tangent (h : 0 < g.height x) : HasDerivAt g.height (tan (g.incl x)) x := by
  have hp := g.pos
  rw [tan_eq_sin_div_cos,g.incl_sin h,g.incl_cos h]
  have hh := Real.sqrt_pos.mp h
  convert (hasDerivAt_sqrt hh.ne').comp x
    ((((hasDerivAt_id' x).const_sub g.center).pow 2).const_sub (g.radius^2)) using 1
  norm_num [height]
  have hu := Real.sqrt_pos.mpr hh
  field_simp

theorem deriv_incl (h : 0 < g.height x) :
    HasDerivAt g.incl (-(1/g.height x)) x := by
  obtain ⟨hl,hu⟩ := g.ratio h
  have hp := g.pos
  have he := (hasDerivAt_arcsin hl.ne' hu.ne).comp x
    (((hasDerivAt_id' x).const_sub g.center).div_const g.radius)
  rw [show √(1-((g.center-x)/g.radius)^2) = g.height x / g.radius by
    rw [← cos_arcsin]; exact g.incl_cos h] at he
  convert he using 1
  field_simp

theorem integral_reciprocal (hab : a ≤ b) (h : g.Covers a b) :
    (∫ x in a..b, 1/g.height x) = g.incl a - g.incl b := by
  have hd (x) (hx : x ∈ uIcc a b) : HasDerivAt (fun x => -g.incl x) (1/g.height x) x := by
    rw [uIcc_of_le hab] at hx
    simpa using (g.deriv_incl (h x hx)).neg
  have hc : ContinuousOn (fun x => 1/g.height x) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.div g.height_cont.continuousOn (fun x hx => (h x hx).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

end Arc
end CFMPA.HalfPlane
