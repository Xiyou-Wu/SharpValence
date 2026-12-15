import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

noncomputable section
namespace CFMP7.Regular
open Real

def t : ℝ := cos (2 * π / 7)
def c : ℝ := t / (2*t - 1)

theorem basic (x : ℝ) (hx : 0 < x) (h : x < π/3) : 1/2 < cos x ∧ cos x < 1 := by
  constructor
  · rw [← cos_pi_div_three]
    exact strictAntiOn_cos (by constructor <;> linarith [pi_pos])
      (by constructor <;> linarith [pi_pos]) h
  · simpa using strictAntiOn_cos (show (0 : ℝ) ∈ Set.Icc 0 π by simp [pi_pos.le])
      (show x ∈ Set.Icc 0 π by constructor <;> linarith [pi_pos]) hx

theorem basic7 : 1/2 < t ∧ t < 1 :=
  basic _ (by positivity) (by linarith [pi_pos])

theorem cubic : 8*t^3 + 4*t^2 - 4*t - 1 = 0 := by
  let x := 2 * π / 7
  have e : cos (2*(2*x)) = cos (3*x) := by
    rw [show 2*(2*x) = -(3*x) + 2*π by dsimp [x]; ring, cos_add_two_pi, cos_neg]
  rw [cos_two_mul, cos_two_mul, cos_three_mul] at e
  apply (mul_eq_zero.mp (show (t-1)*(8*t^3+4*t^2-4*t-1) = 0 from by
    change (cos x-1)*(8*cos x^3+4*cos x^2-4*cos x-1) = 0
    linarith only [e])).resolve_left
  linarith [basic7.2]

theorem test7 : 1/2 < t ∧ t < 5/8 ∧ 5/2 < c := by
  have lo := basic7.1
  have hi : t < 5/8 := by
    by_contra! h
    have hh : 0 ≤ (t-5/8)*(8*t^2+9*t+13/8) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith only [hh, cubic]
  refine ⟨lo, hi, ?_⟩
  unfold c
  rw [lt_div_iff₀ (by linarith : 0 < 2*t-1)]
  linarith

end CFMP7.Regular
