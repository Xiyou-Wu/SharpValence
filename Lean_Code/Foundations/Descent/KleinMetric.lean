import Lean_Code.Foundations.Descent.IdealRay

/-! Elementary comparison estimates in the Klein compactification.
Distances on Space are the product sup metric. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

def sqNorm (u : Space) := ∑ i, u i^2

theorem ht_one (x : H) : 1 ≤ x.val 0 := by
  have h := x.property.1
  unfold lorentz at h
  nlinarith [x.property.2,sq_nonneg (x.val 1),sq_nonneg (x.val 2),sq_nonneg (x.val 3)]

theorem norm_klein (x : H) : sqNorm (klein x) = 1 - 1/(x.val 0)^2 := by
  have h := x.property.1
  have hp := x.property.2
  unfold lorentz at h
  rw [sqNorm,Fin.sum_univ_three]
  change (x.val 1/x.val 0)^2 + (x.val 2/x.val 0)^2 + (x.val 3/x.val 0)^2 = _
  field_simp
  linarith

theorem norm_less (x : H) : sqNorm (klein x) < 1 := by
  have hp := x.property.2
  rw [norm_klein]
  exact sub_lt_self _ (by positivity)

theorem klein_coord (x : H) (i : Fin 3) : |klein x i| ≤ 1 := by
  have h := Finset.single_le_sum (f := fun j => klein x j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have he : klein x i ^ 2 < 1 := h.trans_lt (norm_less x)
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem klein_times (x : H) (i : Fin 3) :
    klein x i * x.val 0 = x.val i.succ := div_mul_cancel₀ _ x.property.2.ne'

variable {d : H → H → ℝ}

theorem klein_cosh (hd : Distance d) (x y : H) :
    Real.cosh (d x y) = (1-∑ i, klein x i*klein y i) * (x.val 0*y.val 0) := by
  rw [(hd x y).2,sub_mul,Finset.sum_mul]
  have h (i) : klein x i * klein y i * (x.val 0*y.val 0) = x.val i.succ * y.val i.succ := by
    rw [mul_mul_mul_comm,klein_times,klein_times]
  simp only [h,Fin.sum_univ_three]
  change -lorentz x.val y.val = 1 * _ - (x.val 1*y.val 1 + x.val 2*y.val 2 + x.val 3*y.val 3)
  unfold lorentz
  ring

theorem klein_lower (hd : Distance d) (x y : H) :
    dist (klein x) (klein y)^2 * (x.val 0*y.val 0) ≤ 2*(Real.cosh (d x y)-1) := by
  have hx := x.property.2
  have hy := y.property.2
  have low : dist (klein x) (klein y)^2 ≤ chordSq (klein x) (klein y) := by
    have pos : 0 ≤ chordSq (klein x) (klein y) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply (Real.le_sqrt dist_nonneg pos).mp
    rw [dist_pi_le_iff (Real.sqrt_nonneg _)]
    intro i
    rw [Real.dist_eq]
    apply (Real.le_sqrt (abs_nonneg _) pos).mpr
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun j => (klein x j-klein y j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have eq : chordSq (klein x) (klein y) = sqNorm (klein x) + sqNorm (klein y) -
      2 * ∑ i, klein x i * klein y i := by
    simp only [chordSq,sqNorm,Fin.sum_univ_three]
    ring
  apply (mul_le_mul_of_nonneg_right low (mul_pos hx hy).le).trans
  rw [eq,norm_klein,norm_klein,klein_cosh hd]
  field_simp
  nlinarith [sq_nonneg (x.val 0-y.val 0)]

private theorem upper_step (x y : H) :
    1 - ∑ i, klein x i * klein y i ≤ 1/(x.val 0)^2 + 3*dist (klein x) (klein y) := by
  have h (i) : klein x i^2 - klein x i*klein y i ≤ dist (klein x) (klein y) := by
    rw [pow_two,← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul]
    have hi := dist_le_pi_dist (klein x) (klein y) i
    rw [Real.dist_eq] at hi
    exact (mul_le_mul_of_nonneg_right (klein_coord x i) (abs_nonneg _)).trans (by simpa using hi)
  have he := norm_klein x
  simp only [sqNorm,Fin.sum_univ_three] at he ⊢
  linarith [h 0,h 1,h 2]

theorem klein_upper (hd : Distance d) (x y : H) :
    Real.cosh (d x y)-1 ≤ 3 * dist (klein x) (klein y) * (x.val 0*y.val 0) := by
  have hx := x.property.2
  have hy := y.property.2
  rw [klein_cosh hd]
  rcases le_total (y.val 0) (x.val 0) with h|h
  · have h' := mul_le_mul_of_nonneg_right (upper_step x y) (mul_pos hx hy).le
    have hi : 1/(x.val 0)^2 * (x.val 0*y.val 0) ≤ 1 := by field_simp; exact h
    linarith
  · have hh := upper_step y x
    simp only [mul_comm (klein y _),dist_comm (klein y)] at hh
    have h' := mul_le_mul_of_nonneg_right hh (mul_pos hx hy).le
    have hi : 1/(y.val 0)^2 * (x.val 0*y.val 0) ≤ 1 := by field_simp; exact h
    linarith

theorem height_cosh (hd : Distance d) (x y : H) :
    x.val 0 ≤ 2*y.val 0*Real.cosh (d x y) ∧ Real.cosh (d x y) ≤ 4*x.val 0*y.val 0 := by
  have hx := x.property.2
  have hy := y.property.2
  have eq : 2*Real.cosh (d x y) * (x.val 0*y.val 0) =
      (x.val 0)^2 + (y.val 0)^2 +
      (x.val 0*y.val 1-y.val 0*x.val 1)^2 +
      (x.val 0*y.val 2-y.val 0*x.val 2)^2 +
      (x.val 0*y.val 3-y.val 0*x.val 3)^2 := by
    rw [(hd x y).2]
    have h := x.property.1
    have g := y.property.1
    unfold lorentz at *
    linear_combination -(x.val 0)^2*g - (y.val 0)^2*h
  constructor
  · apply le_of_mul_le_mul_left _ hx
    nlinarith [sq_nonneg (y.val 0),sq_nonneg (x.val 0*y.val 1-y.val 0*x.val 1),
      sq_nonneg (x.val 0*y.val 2-y.val 0*x.val 2),sq_nonneg (x.val 0*y.val 3-y.val 0*x.val 3)]
  · have he (i) : -1 ≤ klein x i * klein y i := by
      have hh := mul_le_mul (klein_coord x i) (klein_coord y i) (abs_nonneg _) zero_le_one
      rw [← abs_mul,one_mul] at hh
      exact (abs_le.mp hh).1
    rw [klein_cosh hd,Fin.sum_univ_three,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [he 0,he 1,he 2]) (mul_pos hx hy).le

end
end CFMP7.Descent.Rigidity
