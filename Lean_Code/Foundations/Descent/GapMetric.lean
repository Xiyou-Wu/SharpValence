import Lean_Code.Foundations.Descent.GapBound

namespace CFMP7.Descent.Rigidity
open CFMP7.Realization CFMP7.Kernel CFMP7.Frame CFMP7.Hyperbolic Real
noncomputable section

theorem bounded_of_shape {A : Realization.Gram} {b : ℝ} (h : slots A ∈ shapeSet b) :
    BoundedShape A (b-1) := by
  have increasing (i j : Idx) (hab : i < j) : slots A (Glue.index i j) = edge A i j := by
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso; revert hab; decide
  intro i j ne
  have eq : slots A (Glue.index i j) = edge A i j := by
    rcases lt_or_gt_of_ne ne with ne|ne
    · exact increasing i j ne
    · rw [edge_swap A j i,Glue.index_symm]
      exact increasing j i ne
  unfold edge at eq
  have lo : b ≤ slots A (Glue.index i j) := h.1.1 _
  have hi : slots A (Glue.index i j) ≤ 32 := h.1.2 _
  constructor <;> linarith

theorem ordinary_of_shape {A : Realization.Gram} {b : ℝ} (h : slots A ∈ shapeSet b) :
    Ordinary A := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3000) h.2

private theorem estimates {d : ℝ} (hd : 0 ≤ d) :
    d ≤ 2*sinh d ∧ sinh d ≤ 2*d*cosh d := by
  rw [sinh_eq,cosh_eq]
  constructor
  · linarith [add_one_le_exp d,exp_le_one_iff.mpr (neg_nonpos.mpr hd)]
  · have le := mul_le_mul_of_nonneg_left (add_one_le_exp (-2*d)) (exp_pos d).le
    rw [← exp_add,show d + -2*d = -d by ring] at le
    nlinarith [exp_pos (-d)]

variable {A : Realization.Gram} {x y : Vec}

theorem gap_sinh (h : Ordinary A) (hx : Block A x) (hy : Block A y) :
    let s := √(-form A x x) * √(-form A y y)
    cosh (distance A x y) * s = -form A x y ∧
      (sinh (distance A x y) * s)^2 = formGap A x y := by
  intro s
  have px := neg_pos.mpr (timelike hx)
  have py := neg_pos.mpr (timelike hy)
  have eq : cosh (distance A x y) * s = -form A x y := by
    rw [distance,(invCosh_hyp (one_le_distCosh h hx hy)).1,distCosh]
    unfold Realization.normalize s
    rw [form_scale]
    field_simp
  refine ⟨eq,?_⟩
  have hs : s^2 = form A x x * form A y y := by
    unfold s
    rw [mul_pow,Real.sq_sqrt px.le,Real.sq_sqrt py.le]
    ring
  rw [mul_pow,sinh_sq,sub_mul,← mul_pow,eq,one_mul,hs,neg_sq]
  rfl

theorem formGap_metric {c : ℝ} (hc : 0 < c) (h : BoundedShape A c) (ha : Ordinary A)
    (hx : Block A x) (hy : Block A y) :
    (c/132 * distance A x y)^2 ≤ formGap A x y ∧
      formGap A x y ≤ (64 * distance A x y)^2 := by
  let d := distance A x y
  let s := √(-form A x x) * √(-form A y y)
  have hd : 0 ≤ d := invCosh_nonneg (one_le_distCosh ha hx hy)
  have sl : c/66 ≤ s := by
    calc
      _ = √(c/66)*√(c/66) := (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (form_bound hc h hx))
        (Real.sqrt_le_sqrt (form_bound hc h hy)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have sp : 0 ≤ s := le_trans (by positivity) sl
  have hi : -form A x y ≤ 32 := by
    have low : -32 ≤ form A x y := by
      calc
        _ = ∑ i, x i * (-32) := by rw [← Finset.sum_mul,hx.total,one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (by linarith [(row_bounds h hy i).1,hy.nonneg i]) (hx.nonneg i))
    linarith
  obtain ⟨he,hg⟩ := gap_sinh ha hx hy
  have cmp : c/132 * d ≤ sinh d * s := by
    nlinarith only [mul_le_mul_of_nonneg_right (estimates hd).1 sp,
      mul_le_mul_of_nonneg_left sl hd]
  have up : sinh d * s ≤ 64 * d := by
    have a := mul_le_mul_of_nonneg_right (estimates hd).2 sp
    have b : cosh d * s ≤ 32 := he.trans_le hi
    nlinarith only [a,mul_le_mul_of_nonneg_left b hd]
  rw [← hg]
  exact ⟨pow_le_pow_left₀ (by change 0 ≤ c/132*d; positivity) cmp _,
    pow_le_pow_left₀ ((show 0 ≤ c/132*d by positivity).trans cmp) up _⟩

end
end CFMP7.Descent.Rigidity
