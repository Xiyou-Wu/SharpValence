import Lean_Code.Foundations.Flow.ThreeControl

/-! A rational separation bound for seven planar rays.  Use the polynomial
    16(50t−31)(10t+9)²(9t+2)² with nonnegative Fourier coefficients. -/
namespace CFMP7.Flow.SevenCode
open Ball Annulus Real Finset Winding
noncomputable section

private def P (t : ℝ) := 16*(50*t-31)*(10*t+9)^2*(9*t+2)^2

private theorem recursion (x a b c : ℝ) (hu : a+x=b) (hv : a-x=c) :
    cos b = 2*cos x*cos a - cos c := by
  rw [← hu,← hv,cos_add,cos_sub]
  ring

private theorem expansion (x : ℝ) :
    P (cos x) = 1907728 + 3807384*cos (1*x) + 3384232*cos (2*x) +
      2458880*cos (3*x) + 1315800*cos (4*x) + 405000*cos (5*x) := by
  rw [recursion x (4*x) (5*x) (3*x) (by ring) (by ring),
      recursion x (3*x) (4*x) (2*x) (by ring) (by ring),
      recursion x (2*x) (3*x) x (by ring) (by ring),cos_two_mul,one_mul]
  unfold P
  ring

private theorem outer_nonneg (x : Fin 7 → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j := by
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  exact mul_self_nonneg _

private theorem bd (a : Fin 7 → ℝ) (b c : ℝ) (hb : 0 ≤ b) :
    0 ≤ ∑ i, ∑ j, b*cos (c*(a i-a j)) := by
  simp_rw [← Finset.mul_sum,mul_sub,cos_sub,Finset.sum_add_distrib]
  exact mul_nonneg hb (add_nonneg (outer_nonneg _) (outer_nonneg _))

theorem close (a : Fin 7 → ℝ) :
    ∃ i j, i ≠ j ∧ 31/50 < cos (a i-a j) := by
  by_contra! h
  have hh (i j : Fin 7) :
      P (cos (a i-a j)) ≤ if j = i then P 1 else 0 := by
    by_cases hn : j = i
    · simp [hn]
    rw [if_neg hn]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h i j (Ne.symm hn)])
        (sq_nonneg _)) (sq_nonneg _)
  have he := sum_le_sum (s := Finset.univ)
    (fun i _ => sum_le_sum (s := Finset.univ) (fun j _ => hh i j))
  simp only [expansion,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  norm_num only [P,Nat.cast_ofNat] at he
  linarith only [he,bd a 3807384 1 (by norm_num),bd a 3384232 2 (by norm_num),
    bd a 2458880 3 (by norm_num),bd a 1315800 4 (by norm_num),bd a 405000 5 (by norm_num)]

end
end CFMP7.Flow.SevenCode
