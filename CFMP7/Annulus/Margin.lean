import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! R1 §4. All decimals below are exact real rationals. -/
namespace CFMP7.Annulus
open Real
noncomputable section

def cost : ℝ := 9.780 * ((3/4)^2 + (3/5)^2) + 4 * 3.089 * (1/8)^2
def margin (ε a b p q : ℝ) : ℝ := 6 * (π - ε) + a + b - 5*p - 5*q - 1.003 * cost

theorem cost_eq : 1.003 * cost = 9.2427578375 := by norm_num [cost]

theorem margin_gt {a b p q : ℝ} (hπ : 3.141592 < π)
    (hφ : -2.438263 < min a b) (hΨ : p < 0.576487) (hΞ : q < 0.354786)
    (ε : ℝ) : 0.0739031625 - 6 * ε < margin ε a b p q := by
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hφ
  unfold margin
  rw [cost_eq]
  linarith

theorem margin_relaxed {a b p q : ℝ} (hπ : 3.141592 < π)
    (hφ : -2.438263 < min a b) (hΨ : p < 0.576487) (hΞ : q < 0.354786) :
    0.0439 < margin (1/200) a b p q :=
  lt_trans (by norm_num) (margin_gt hπ hφ hΨ hΞ (1/200))

theorem margin_zero {a b p q : ℝ} (hπ : 3.141592 < π)
    (hφ : -2.438263 < min a b) (hΨ : p < 0.576487) (hΞ : q < 0.354786) :
    0.0739 < margin 0 a b p q :=
  lt_trans (by norm_num) (margin_gt hπ hφ hΨ hΞ 0)

/-- If the multiplicative charge is changed to 1.008, the four rounded
    envelopes no longer imply positivity by this comparison. -/
theorem reject_overcharge :
    6 * ((3.141592 : ℝ) - 1/200) - 2*2.438263 - 5*(0.576487+0.354786) -
      1.008 * cost < 0 := by norm_num [cost]

end
end CFMP7.Annulus
