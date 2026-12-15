import Lean_Code.Foundations.Winding.Bridge
import Lean_Code.Foundations.Shared.Ball
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! R1 194–218. Real algebra of the shrinking argument. Row vectors, as in Ball.det4. -/
namespace CFMP7.Winding
open Real Matrix
open scoped ComplexConjugate
noncomputable section

/-- Adding t*r_i times the sum of all rows to row i. No invertibility is used. -/
theorem rank_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (r : ι → ℝ) (t : ℝ) :
    (Matrix.of fun i j => A i j + t * r i * ∑ k, A k j).det =
      (1 + t * ∑ i, r i) * A.det := by
  let U := Matrix.replicateCol Unit (fun i => t * r i)
  let V := Matrix.replicateRow Unit (fun _ : ι => (1 : ℝ))
  have he : (Matrix.of fun i j => A i j + t * r i * ∑ k, A k j) = (1 + U * V) * A := by
    rw [add_mul, one_mul]
    ext i j
    simp [U, V, Matrix.mul_apply, Finset.mul_sum]
  rw [he, Matrix.det_mul]
  unfold U V
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, Finset.mul_sum]

theorem rank_one_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {r : ι → ℝ} {t : ℝ}
    (hA : A.det ≤ 0) (hr : ∀ i, 0 ≤ r i) (ht : 0 ≤ t) :
    (Matrix.of fun i j => A i j + t * r i * ∑ k, A k j).det ≤ 0 := by
  rw [rank_one]
  exact mul_nonpos_of_nonneg_of_nonpos
    (add_nonneg zero_le_one (mul_nonneg ht (Finset.sum_nonneg fun i _ => hr i))) hA

def idealPoint (z : ℂ) : Spec.V4 :=
  ![1 + Complex.normSq z, 2 * z.re, 2 * z.im, 1 - Complex.normSq z]

set_option maxHeartbeats 600000 in
theorem ideal_det (u v a b : ℂ) :
    Ball.det4 (idealPoint u) (idealPoint v) (idealPoint a) (idealPoint b) =
      -8 * (((b-u)*(a-v)).im * ((b-v)*(a-u)).re - ((b-u)*(a-v)).re * ((b-v)*(a-u)).im) := by
  unfold Ball.det4
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, idealPoint, Matrix.submatrix_apply,
    Fin.succAbove, Complex.normSq_apply]
  ring

theorem cross_upper {u v a b : ℂ}
    (h : Ball.det4 (idealPoint u) (idealPoint v) (idealPoint a) (idealPoint b) ≤ 0) :
    0 ≤ (cross u v a b).im := by
  rw [ideal_det] at h
  rw [cross, Complex.div_im, ← sub_div]
  exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

/-- The two axes in the concentric frame. Zero determinant is included. -/
theorem axis_det {s c : ℝ} (p q : Spec.V4) :
    Ball.det4 ![s,0,0,c] ![s,0,0,-c] p q =
      -2 * s * c * (p 1 * q 2 - p 2 * q 1) := by
  unfold Ball.det4
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

theorem axis_orientation {s c : ℝ} {p q : Spec.V4} (hs : 0 < s) (hc : 0 < c)
    (h : Ball.det4 ![s,0,0,c] ![s,0,0,-c] p q ≤ 0) :
    0 ≤ p 1 * q 2 - p 2 * q 1 := by
  rw [axis_det] at h
  by_contra! hneg
  exact h.not_gt (mul_pos_of_neg_of_neg (by have hsc := mul_pos hs hc; linarith) hneg)

end
end CFMP7.Winding
