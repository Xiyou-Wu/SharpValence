import Lean_Code.Foundations.Annulus.Margin

/-! Integral remainders for odd log and arctangent polynomials.
The two cases differ only by a sign in the denominator of the derivative. -/
namespace CFMP7.Annulus
open Real Set
noncomputable section

theorem increase {u v : ℝ} (hu : u ≤ v) {f : ℝ → ℝ}
    (h : ∀ x ∈ Icc u v, ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) : f u ≤ f v := by
  have hd : DifferentiableOn ℝ f (Icc u v) :=
    fun x hx => (h x hx).choose_spec.1.differentiableAt.differentiableWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc u v) hd.continuousOn
    (hd.mono interior_subset) (fun x hx => by
      obtain ⟨d,hd',hd₀⟩ := h x (interior_subset hx)
      exact hd'.deriv.symm ▸ hd₀)
  exact hm (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu

/-- Sums `s^i x^(2i+1)/(2i+1)` from i=0 through i=n-1. -/
def oddSum (s x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => oddSum s x n + s^n * x^(2*n+1) / (2*(n:ℝ)+1)

@[simp] theorem oddSum_zero (s : ℝ) (n : ℕ) : oddSum s 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [oddSum, ih]

theorem oddSum_deriv {s x : ℝ} (n : ℕ) (hx : 1 - s*x^2 ≠ 0) :
    HasDerivAt (fun y => oddSum s y n) ((1 - (s*x^2)^n)/(1 - s*x^2)) x := by
  induction n with
  | zero => simpa [oddSum] using (hasDerivAt_const x (0:ℝ))
  | succ n ih =>
    have hp := ((hasDerivAt_pow (2*n+1) x).const_mul (s^n)).div_const (2*(n:ℝ)+1)
    convert ih.add hp using 1
    push_cast
    rw [pow_succ (s*x^2), mul_pow s (x^2), pow_mul x 2]
    have hn : (2*(n:ℝ)+1) ≠ 0 := by positivity
    rw [div_eq_iff hx, add_mul, div_mul_cancel₀ _ hx]
    field_simp
    ring

theorem atan_above {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : Odd n) :
    arctan x ≤ oddSum (-1) x n := by
  have h := increase hx (f := fun y => oddSum (-1) y n - arctan y) (by
    intro y _
    have hp : 0 < 1 + y^2 := by positivity
    refine ⟨_, (oddSum_deriv (s := -1) n (by linarith)).sub (hasDerivAt_arctan y), ?_⟩
    rw [neg_one_mul, hn.neg_pow, sub_neg_eq_add, sub_neg_eq_add]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp.le))
  simpa using h

theorem atan_below {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : Even n) :
    oddSum (-1) x n ≤ arctan x := by
  have h := increase hx (f := fun y => arctan y - oddSum (-1) y n) (by
    intro y _
    have hp : 0 < 1 + y^2 := by positivity
    refine ⟨_, (hasDerivAt_arctan y).sub (oddSum_deriv (s := -1) n (by linarith)), ?_⟩
    rw [neg_one_mul, hn.neg_pow, sub_neg_eq_add]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hp.le))
  simpa using h

def logRatio (x : ℝ) : ℝ := (log (1+x) - log (1-x)) / 2

theorem logRatio_deriv {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt logRatio (1/(1-x^2)) x := by
  have hp : 0 < 1 + x := by linarith
  have hm : 0 < 1 - x := by linarith
  have hd := ((((hasDerivAt_id' x).const_add 1).log hp.ne').sub
    (((hasDerivAt_id' x).const_sub 1).log hm.ne')).div_const 2
  convert hd using 1
  rw [show 1-x^2 = (1-x)*(1+x) by ring]
  field_simp
  ring

theorem logRatio_bounds {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) (n : ℕ) :
    oddSum 1 z n ≤ logRatio z ∧
    logRatio z ≤ oddSum 1 z n + z^(2*n+1)/((2*(n:ℝ)+1)*(1-z^2)) := by
  have hR : ∀ y ∈ Icc 0 z, HasDerivAt (fun x => logRatio x - oddSum 1 x n)
      (y^(2*n) / (1-y^2)) y := by
    intro y hy
    have yl := hy.1
    have yu := lt_of_le_of_lt hy.2 hz'
    have hp : 0 < 1-y^2 := by nlinarith
    convert (logRatio_deriv yl yu).sub (oddSum_deriv (s := 1) n (by simpa using hp.ne')) using 1
    rw [one_mul, pow_mul y 2, ← sub_div]
    ring
  constructor
  · have h := increase hz (f := fun y => logRatio y - oddSum 1 y n) (by
      intro y hy
      have := hy.1
      have := hy.2
      have hp : 0 < 1-y^2 := by nlinarith [hy.1, hy.2]
      exact ⟨_, hR y hy, by positivity⟩)
    simpa [logRatio] using h
  · let c := (2*(n:ℝ)+1)*(1-z^2)
    have h := increase hz (f := fun y => y^(2*n+1) / c - (logRatio y - oddSum 1 y n)) (by
      intro y hy
      have hz2 : 0 < 1-z^2 := by nlinarith
      have hzy : 1-z^2 ≤ 1-y^2 := by nlinarith [hy.1, hy.2]
      have hp : 0 < 1-y^2 := by linarith
      refine ⟨_, ((hasDerivAt_pow (2*n+1) y).div_const c).sub (hR y hy), sub_nonneg.mpr ?_⟩
      simp only [Nat.succ_sub_one]
      push_cast
      unfold c
      rw [mul_div_mul_left _ _ (by positivity : 2*(n:ℝ)+1 ≠ 0)]
      exact div_le_div_of_nonneg_left (pow_nonneg hy.1 _) hz2 hzy)
    simp only [oddSum_zero, show logRatio 0 = 0 by simp [logRatio], pow_succ _ (2*n), mul_zero, zero_div, sub_zero, c] at h
    rw [pow_succ]
    linarith

theorem log_bounds (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    let z := (x-1)/(x+1)
    2 * oddSum 1 z n ≤ log x ∧
    log x ≤ 2 * (oddSum 1 z n + z^(2*n+1)/((2*(n:ℝ)+1)*(1-z^2))) := by
  let z := (x-1)/(x+1)
  have hp : 0 < x+1 := by linarith
  have hz : 0 ≤ z := div_nonneg (by linarith) hp.le
  have hz' : z < 1 := (div_lt_one hp).mpr (by linarith)
  have heq : logRatio z = log x / 2 := by
    unfold logRatio
    rw [← log_div (by linarith) (by linarith)]
    have hu : (1+z)/(1-z) = x := by
      rw [div_eq_iff (by linarith)]
      unfold z
      field_simp
      ring
    rw [hu]
  obtain ⟨hl,hu⟩ := logRatio_bounds hz hz' n
  change 2 * oddSum 1 z n ≤ log x ∧ log x ≤ 2 * (oddSum 1 z n + z^(2*n+1)/((2*(n:ℝ)+1)*(1-z^2)))
  constructor <;> linarith

end
end CFMP7.Annulus
