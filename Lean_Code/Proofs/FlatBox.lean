import Lean_Code.Proofs.Global.Angle
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! A rational interval test for a flat block in a neighbourhood of a given
positive centre. The estimates use the extended (clipped) angle itself. -/
namespace CFMPA.FlatBox
open CFMP7 CFMP7.Gram Real Set

theorem cosh_step {x y r : ℝ} (h : |x-y| ≤ r) : cosh x * (1-r) ≤ cosh y := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have he : exp x * (1-r) ≤ exp y := by
    have hh := mul_le_mul_of_nonneg_left (show 1-r ≤ exp (y-x) by
      linarith [Real.add_one_le_exp (y-x)]) (exp_pos x).le
    rwa [← exp_add,add_sub_cancel] at hh
  have hn : exp (-x) * (1-r) ≤ exp (-y) := by
    have hh := mul_le_mul_of_nonneg_left (show 1-r ≤ exp (x-y) by
      linarith [Real.add_one_le_exp (x-y)]) (exp_pos (-x)).le
    rw [← exp_add,show -x+(x-y) = -y by ring] at hh
    exact hh
  rw [cosh_eq,cosh_eq]
  linarith

theorem cosh_box {x y : ℝ} (hy : cosh y ∈ Icc 1.01 27.99)
    (h : |x-y| ≤ 1/10^8) :
    1 < cosh x ∧ cosh x ≤ 28 ∧ |cosh x - cosh y| ≤ 1/10^6 := by
  have h1 := cosh_step h
  rw [abs_sub_comm] at h
  have h2 := cosh_step h
  obtain ⟨l,u⟩ := hy
  rw [abs_le]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end CFMPA.FlatBox
