import Lean_Code.Proofs.AnnulusGroup
import Lean_Code.Proofs.Local.LogDisk

/-! R2 L1331–1384. Use absolute shortest angular distances. The sign
of the cross term changes between the two ends of the cylinder. -/
noncomputable section
namespace CFMPA.Annulus
open CFMPA.Quant Real

def norm (x y : ℝ) := √(x^2+y^2)
def slope (x y : ℝ) := x / norm x y
def weight (γ r : ℝ) := √(1+γ^2+2*γ*r)

theorem cauchy (x y s t : ℝ) : x*s+y*t ≤ norm x y * norm s t := by
  apply le_of_sq_le_sq _ (by unfold norm; positivity)
  rw [mul_pow,norm,norm,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  nlinarith only [sq_nonneg (x*t-y*s)]

theorem pair_slope (x y : ℝ) (hp : 0 < norm x y) :
    (slope x y)^2+(slope y x)^2 = 1 ∧ slope x y*x+slope y x*y = norm x y := by
  have hn : norm y x = norm x y := by simp [norm,add_comm]
  have h : norm x y ^ 2 = x^2+y^2 := sq_sqrt (by positivity)
  unfold slope
  rw [hn]
  constructor <;> field_simp <;> nlinarith only [h]

theorem chord {γ r s : ℝ} (h : r^2+s^2 = 1) (x y : ℝ) :
    (1+γ*r)*x + γ*s*y ≤ weight γ r*norm x y := by
  convert cauchy (1+γ*r) (γ*s) x y using 2
  unfold weight norm
  congr 1
  linear_combination -γ^2 * h

theorem pair_projection {x y u v z g γ : ℝ}
    (hg : 0 ≤ γ) (hz : 0 ≤ z) (ht : z ≤ u+v)
    (hp : 0 < g) (hs : g^2 ≤ (x-y)^2+z^2) :
    let r := slope (x-y) z
    x+y+γ*g ≤ weight γ r * norm x u + weight γ (-r) * norm y v := by
  let r := slope (x-y) z
  let s := slope z (x-y)
  have he : g ≤ norm (x-y) z := by
    apply le_of_sq_le_sq _ (by unfold norm; positivity)
    rw [norm,sq_sqrt (by positivity)]; exact hs
  obtain ⟨eq,h⟩ := pair_slope (x-y) z (hp.trans_le he)
  have h0 : 0 ≤ s := div_nonneg hz (sqrt_nonneg _)
  have hl := chord (γ := γ) eq x u
  have hr := chord (γ := γ) (r := -r) (s := s) (by rw [neg_sq]; exact eq) y v
  have ht' : g ≤ r*(x-y)+s*(u+v) := by
    apply he.trans
    rw [← h]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht h0)
  change (1+γ*r)*x+γ*s*u ≤ weight γ r * _ at hl
  change _ ≤ weight γ r * _ + weight γ (-r) * _
  linarith only [hl,hr,mul_le_mul_of_nonneg_left ht' hg]

theorem slope_bound (x y : ℝ) : |slope x y| ≤ 1 := by
  by_cases h : norm x y = 0
  · simp [slope,h]
  have hp := (show 0 ≤ norm x y from sqrt_nonneg _).lt_of_ne (Ne.symm h)
  have e := (pair_slope x y hp).1
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (slope y x)],by nlinarith [sq_nonneg (slope y x)]⟩

theorem weights {γ r : ℝ} (hg : 0 ≤ γ) (hr : |r| ≤ 1) :
    weight γ r ^ 2 + weight γ (-r) ^ 2 = 2*(1+γ^2) ∧
    weight γ r ≤ 1+γ ∧ weight γ (-r) ≤ 1+γ ∧
    weight γ r + weight γ (-r) ≤ 2*√(1+γ^2) := by
  simpa only [weight,mul_neg,← sub_eq_add_neg] using lambda_pair hr hg

end CFMPA.Annulus
