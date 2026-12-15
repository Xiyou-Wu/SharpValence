import Lean_Code.Proofs.Volume.TermBound
import Lean_Code.Proofs.Hessian.Majorant

/-! R2 2183–2201: both uniform estimates, with an absolute geometric
factor and no bound on the number of tetrahedra or on the largest degree. -/
noncomputable section
namespace CFMPA.Volume.Series
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global
open scoped Classical

variable {T : Type} [Fintype T] {P : Pairing T} [Fintype (Edge P)] {Y : Edge P → ℝ}
  {ψ : Fin 6 → FormalMultilinearSeries ℝ Six ℝ}

theorem w_dom {D : ℝ} (hD : 0 < D) (hψ : ∀ i j, ‖ψ i j‖ ≤ D^j)
    (hY : ∀ e, 0 ≤ Y e) (k : ℕ) :
    EB P Y k (b (96*D) k) (w P ψ Y k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [b_zero]
      exact (show w P ψ Y 0 = (fun _ => 1) from funext (w_zero P ψ Y)) ▸ Dom.one
    | succ k =>
      rw [b_succ,funext (w_succ P ψ Y k)]
      exact Dom.sum _ _ _ (fun i hi => term_bound hD hψ hY ih hi)

def Bounds (ψ : Fin 6 → FormalMultilinearSeries ℝ Six ℝ) (C : ℝ) : Prop :=
  ∀ {U : Type} [Fintype U] (R : Pairing U) [Fintype (Edge R)] (Z : Edge R → ℝ),
    (∀ e, 0 ≤ Z e) → ∀ k : ℕ,
    (∀ e, |w R ψ Z k e| ≤ (C * ‖Z‖)^k) ∧
    (∑ e, (degree R e : ℝ) * Z e * |w R ψ Z k e|) ≤
      C^k * ∑ e, (degree R e : ℝ) * Z e ^ (k+1)

theorem coefficient {D : ℝ} (hD : 0 < D) (hψ : ∀ i j, ‖ψ i j‖ ≤ D^j) :
    ∃ C : ℝ, 0 < C ∧ Bounds ψ C := by
  obtain ⟨B,hB,hb⟩ := b_growth (K:=96*D) (by positivity)
  refine ⟨2*B,by positivity,?_⟩
  intro U inst R inst' Z hZ k
  have H := w_dom (P:=R) hD hψ hZ k
  constructor
  · intro e
    have hh (t) : Z t ≤ ‖Z‖ := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hZ t)] using norm_le_pi_norm Z t
    rw [mul_pow (2*B)]
    refine (Dom.sup H hZ (norm_nonneg _) hh e).trans
      (mul_le_mul_of_nonneg_right ((hb k).2.trans ?_) (by positivity))
    exact pow_le_pow_left₀ hB.le (by linarith) _
  · by_cases hk : k = 0
    · simp [hk]
    refine (Dom.mass H (fun e => (deg_pos R e).le) hZ).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul (le_self_pow₀ (by norm_num) hk) (hb k).2 (hb k).1 (by positivity)) ?_
    exact Finset.sum_nonneg fun e _ => mul_nonneg (deg_pos R e).le (pow_nonneg (hZ e) _)

end CFMPA.Volume.Series
