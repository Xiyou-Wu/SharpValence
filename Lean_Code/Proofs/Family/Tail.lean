import Lean_Code.Proofs.Volume.Expansion
import Mathlib.Analysis.SpecificLimits.Normed

/-! R2 §9. Absolute geometric majorant and uniform tail estimate.
The constant is explicit and independent of the triangulation. -/
noncomputable section
namespace CFMPA.Volume
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global Finset
variable {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)]

private theorem moment (j : ℕ) :
    (∑ e, (degree P e : ℝ) * ((ell P e)^2)^(j+2)) =
      (2*π)^(2*j+4) * ∑ e, 1/(degree P e : ℝ)^(2*j+3) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have h := deg_pos P e
  rw [ell,← pow_mul,show 2*(j+2) = 2*j+3+1 by omega,div_pow,
    pow_succ (degree P e : ℝ)]
  field_simp

variable (w : ℕ → Edge P → ℝ) (C : ℝ)

theorem tail_majorant
    (hw : ∀ k, (∑ e, (degree P e : ℝ) * (ell P e)^2 * |w k e|) ≤
      C^k * ∑ e, (degree P e : ℝ) * ((ell P e)^2)^(k+1))
    (hC : 0 < C) (hsmall : ∀ e, C*(ell P e)^2 ≤ 1/4) (q k : ℕ) :
    ‖(∑ e, (degree P e : ℝ) * (ell P e)^2 * w (k+q) e) / (((k+q:ℕ):ℝ)+1)‖ ≤
      (1/4:ℝ)^k * (C^q * ∑ e, (degree P e : ℝ) * ((ell P e)^2)^(q+1)) := by
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < ((k+q:ℕ):ℝ)+1)]
  refine (div_le_self (abs_nonneg _) (by simp; positivity)).trans ?_
  have h := abs_sum_le_sum_abs
    (fun e => (degree P e : ℝ) * (ell P e)^2 * w (k+q) e) univ
  simp only [abs_mul,Nat.abs_cast,abs_of_nonneg (sq_nonneg (_:ℝ))] at h
  refine (h.trans (hw (k+q))).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [add_assoc,pow_add,pow_add]
  calc
    _ = (C*(ell P e)^2)^k * (C^q * ((degree P e : ℝ) * ((ell P e)^2)^(q+1))) := by
          rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (hsmall e) k) (by positivity)

theorem tail_estimate (v : ℝ) (L : Edge P → ℝ)
    (hs : HasSum (fun k : ℕ =>
      (∑ e, (degree P e : ℝ) * (ell P e)^2 * w k e) / ((k:ℝ)+1))
      (4 * (Fintype.card T * v - energy P (cov (2*v)) L / 2)))
    (hw : ∀ k, (∑ e, (degree P e : ℝ) * (ell P e)^2 * |w k e|) ≤
      C^k * ∑ e, (degree P e : ℝ) * ((ell P e)^2)^(k+1))
    (hC : 0 < C) (hsmall : ∀ e, C*(ell P e)^2 ≤ 1/4) (j : ℕ) :
    |energy P (cov (2*v)) L / 2 - (Fintype.card T * v - (1/4:ℝ) *
      ∑ k ∈ range (j+1), (∑ e, (degree P e : ℝ) * (ell P e)^2 * w k e) / ((k:ℝ)+1))| ≤
      C^(j+1) * (2*π)^(2*j+4) / 3 * ∑ e, 1/(degree P e : ℝ)^(2*j+3) := by
  have H := ((hasSum_nat_add_iff' (j+1)).mpr hs).norm_le_of_bounded
    ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_right _)
    (tail_majorant P w C hw hC hsmall (j+1))
  rw [Real.norm_eq_abs,moment P j,abs_le] at H
  rw [abs_le]
  constructor <;> linarith only [H.1,H.2]

end CFMPA.Volume
