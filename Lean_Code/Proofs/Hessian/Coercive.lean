import Lean_Code.Proofs.Hessian.Response
import Lean_Code.Proofs.Global.Line

/-! Quantitative coercivity on boxes in the ordinary locus. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real Topology CFMP7 CFMP7.Cell CFMPA.Global

private theorem product_bound (A B : M4) (a b : ℝ)
    (ha : ∀ i j, |A i j| ≤ a) (hb : ∀ i j, |B i j| ≤ b) (i j : Fin 4) :
    |(A * B) i j| ≤ 4 * (a * b) := by
  rw [Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ _k : Fin 4, a * b := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ((abs_nonneg _).trans (ha i k))
       _ = _ := by simp

private theorem response_bound (x : Six) (hx : x ∈ domain) (hu : ∀ i, cosh (x i) ≤ 28)
    (hd : 1 ≤ discr x) (w : Six) (k : Fin 6)
    (hw : fderiv ℝ angle x w = Pi.single k 1) : w k ≤ 10^6 := by
  let G := lengthGram x
  let M := G * residual x w * G
  let p := diagRate x w
  let c := sinh (x k)
  have hc : 0 < c := Real.sinh_pos_iff.mpr (hx.1 _)
  have hg (i j : Fin 4) : |G i j| ≤ 28 := by
    by_cases h : i = j
    · simp [G,h,gram_diag]
    · rw [show G i j = _ from gram_entry x i j h,abs_neg,abs_of_pos (cosh_pos _)]
      exact hu _
  have hm (i j : Fin 4) : |M i j| ≤ 12544 * c := by
    exact (product_bound _ _ _ _ (product_bound _ _ _ _ hg
      (residual_bound x hx hd w k hw)) hg i j).trans (by unfold c; linarith)
  have he (i j : Fin 4) : gramD x w i j + M i j + G i j * p j + p i * G i j = 0 := by
    have h := congrArg (fun A : M4 => A i j) (gram_response x hx w)
    simpa only [Matrix.add_apply,Matrix.zero_apply,Matrix.mul_diagonal,Matrix.diagonal_mul] using h
  have hp (i : Fin 4) : |p i| ≤ 6272 * c := by
    have h := he i i
    rw [show G i i = 1 from gram_diag _ _,show gramD x w i i = 0 by simp [gramD]] at h
    obtain ⟨hl,hu'⟩ := abs_le.mp (hm i i)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨i,j,hij,heq⟩ := (show ∀ k : Fin 6, ∃ i j : Fin 4, i ≠ j ∧ Glue.index i j = k by decide) k
  have h := he i j
  simp only [gramD,Matrix.of_apply,if_neg hij,heq,neg_mul] at h
  have h1 : G i j * p j ≤ 28 * (6272 * c) := (le_abs_self (G i j * p j)).trans (by
    rw [abs_mul]
    exact mul_le_mul (hg i j) (hp j) (abs_nonneg _) (by norm_num))
  have h2 : p i * G i j ≤ 6272 * c * 28 := (le_abs_self (p i * G i j)).trans (by
    rw [abs_mul]
    exact mul_le_mul (hp i) (hg i j) (abs_nonneg _) (by positivity))
  apply le_of_mul_le_mul_left _ hc
  change -(c * w k) + _ + _ + _ = 0 at h
  linarith only [h,h1,h2,(le_abs_self _).trans (hm i j),hc]

private theorem coordinate_bound (x : Six) (hx : x ∈ domain) (v w : Six) (i : Fin 6)
    (hw : fderiv ℝ angle x w = Pi.single i 1) (hu : w i ≤ 10^6) :
    (1 / 10^6 : ℝ) * (v i)^2 ≤ J x v v := by
  let t := v i / 10^6
  have h0 := J_nonneg x (v - t • w)
  have sub (a : Six) : J x (v - t • w) a = J x v a - t * J x w a := by
    simp only [J,if_pos hx,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc,
      Finset.sum_sub_distrib,Finset.mul_sum]
  have hw' (a : Six) : J x a w = a i := by
    simp [J,hx,hw,Pi.single_apply]
  rw [sub,J_symm x v,sub,J_symm x w (v - t • w),sub,hw',hw',J_symm x w,hw'] at h0
  have h1 := mul_le_mul_of_nonneg_left hu (sq_nonneg t)
  unfold t at h0 h1
  linarith only [h0,h1]

theorem coercive (x : Six) (hx : x ∈ domain) (hu : ∀ i, cosh (x i) ≤ 28)
    (hd : 1 ≤ CFMPA.Local.disc (cosh ∘ x)) (v : Six) (i : Fin 6) :
    (1 / 10^6 : ℝ) * (v i)^2 ≤ CFMPA.Global.J x v v := by
  have hs : Function.Surjective (fderiv ℝ angle x).toLinearMap :=
    LinearMap.injective_iff_surjective.mp (jacobian_injective x hx)
  obtain ⟨w,hw⟩ := hs (Pi.single i 1)
  exact coordinate_bound x hx v w i hw (response_bound x hx hu hd w i hw)

end CFMPA.Hessian
