import Lean_Code.Proofs.Hessian.Normal
import Lean_Code.Proofs.Volume.Minor

/-! Recovering the linear response of lengths from that of the angles. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real Topology CFMP7 CFMP7.Cell CFMPA.Global

def gramD (x v : Six) : M4 := Matrix.of fun i j =>
  if i = j then 0 else -sinh (x (Glue.index i j)) * v (Glue.index i j)

theorem gram_deriv (x v : Six) (i j : Fin 4) :
    HasDerivAt (fun t : ℝ => lengthGram (x + t • v) i j) (gramD x v i j) 0 := by
  by_cases e : i = j
  · subst j
    simp only [gram_diag, gramD, Matrix.of_apply, if_true]
    exact hasDerivAt_const _ _
  · simp only [gram_entry _ i j e, gramD, Matrix.of_apply, if_neg e]
    simpa [neg_mul] using ((Gram.cosh_deriv ((x + (0 : ℝ) • v) (Glue.index i j))).comp 0
      (hasDerivAt_pi.mp (line_deriv x v) (Glue.index i j))).neg

theorem gram_product (x : Six) (hx : x ∈ domain) (v : Six) :
    gramD x v * dualGram x + lengthGram x * dualD x v = 0 := by
  ext i j
  have hh := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (gram_deriv x v i k).mul (dual_deriv x hx v k j)
  have ht : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ domain :=
    (line_deriv x v).continuousAt.eventually (open_domain.eventually_mem (by simpa using hx))
  have hs : HasDerivAt (fun t : ℝ =>
      ∑ k, lengthGram (x + t • v) i k * dualGram (x + t • v) k j) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) ((1 : M4) i j)).congr_of_eventuallyEq
    filter_upwards [ht] with t h
    exact congrArg (fun A : M4 => A i j) (Matrix.mul_nonsing_inv _ (gram_unit _ h))
  simpa only [zero_smul,add_zero,Finset.sum_add_distrib,Matrix.add_apply,Matrix.mul_apply,
    Matrix.zero_apply] using hh.unique hs

def diagRate (x v : Six) (i : Fin 4) := dualD x v i i / (2 * dualGram x i i)
def residual (x v : Six) :=
  dualD x v - Matrix.diagonal (diagRate x v) * dualGram x -
    dualGram x * Matrix.diagonal (diagRate x v)

theorem gram_response (x : Six) (hx : x ∈ domain) (v : Six) :
    let G := lengthGram x
    let P := Matrix.diagonal (diagRate x v)
    gramD x v + G * residual x v * G + G * P + P * G = 0 := by
  dsimp only
  have gh : lengthGram x * dualGram x = 1 := Matrix.mul_nonsing_inv _ (gram_unit x hx)
  have hg : dualGram x * lengthGram x = 1 := Matrix.nonsing_inv_mul _ (gram_unit x hx)
  have t := congrArg (fun A : M4 => A * lengthGram x) (gram_product x hx v)
  simp only [add_mul,mul_assoc,hg,mul_one,zero_mul] at t
  rw [residual,mul_sub,mul_sub,sub_mul,sub_mul,← mul_assoc _ (dualGram x),gh,one_mul,
      ← mul_assoc _ (Matrix.diagonal (diagRate x v)),mul_assoc _ (dualGram x),hg,mul_one]
  rw [mul_assoc (lengthGram x) (dualD x v),← t]
  abel

theorem residual_bound (x : Six) (hx : x ∈ domain) (hd : 1 ≤ discr x) (v : Six)
    (k : Fin 6) (hv : fderiv ℝ angle x v = Pi.single k 1) (i j : Fin 4) :
    |residual x v i j| ≤ sinh (x k) := by
  have hp := Real.sinh_pos_iff.mpr (hx.1 k)
  simp only [residual, Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,diagRate]
  by_cases e : i = j
  · subst j
    have hh := dualGram_diag_pos x hx i
    suffices dualD x v i i - dualD x v i i / (2 * dualGram x i i) * dualGram x i i -
        dualGram x i i * (dualD x v i i / (2 * dualGram x i i)) = 0 by
      rw [this,abs_zero]; exact hp.le
    field_simp
    ring
  have h := deriv_dualGram x hx v i j e
  dsimp only at h
  rw [hv] at h
  rw [show dualD x v i j - dualD x v i i / (2 * dualGram x i i) * dualGram x i j -
        dualGram x i j * (dualD x v j j / (2 * dualGram x j j)) =
      dualD x v i j - dualGram x i j / 2 *
        (dualD x v i i / dualGram x i i + dualD x v j j / dualGram x j j) by ring,h]
  by_cases q : oppSlot i j = k
  · rw [q,Pi.single_eq_same,mul_one,abs_of_nonneg (sqrt_nonneg _)]
    have he := Volume.edge_factor_cancel x hx i j e
    dsimp only at he
    rw [q] at he
    rw [← he]
    exact le_mul_of_one_le_left (sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt hd)
  · rw [Pi.single_eq_of_ne q,mul_zero,abs_zero]
    exact hp.le

end CFMPA.Hessian
