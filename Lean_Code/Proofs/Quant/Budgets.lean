import Lean_Code.Proofs.Quant.Potential

/-! R2 Proposition 5.1. Exact angular and radial budgets on the actual
ticket groups. No geometric or combinatorial conditions remain. -/
noncomputable section
namespace CFMPA.Quant.Physical
open Style Finset
open scoped Classical

theorem top_angle : bound 0 (weight none 0) (weight none 0) ≤ Astar := by
  let f (x y : Root) := weight none 0 x * weight none 0 y *
    cost (style 0 x) (style 0 y) (charge 0 x y)
  have he (b : Bool) (i : Fin 7) : weight none 0 (some (b,i)) = 0 := by simp [weight,root]
  change (∑ x : Root, ∑ y : Root, f x y) ≤ _
  simp only [f,Fintype.sum_option,he,zero_mul,mul_zero,
    sum_const_zero,add_zero,cost_charge]
  have hw : weight none 0 none = 1 := by simp [weight,root,initial]
  rw [hw]
  simpa [p,schedule,root,style] using angle_initial

theorem top_radial (s : Bool) :
    bound 0 (weight (some s.toNat) 0) (weight (some s.toNat) 0) ≤ Rstar := by
  let w := weight (some s.toNat) 0
  let f (x y : Root) := w x * w y * cost (style 0 x) (style 0 y) (charge 0 x y)
  have he (b : Bool) (i : Fin 7) :
      w (some (b,i)) = if b = s then initial (some (false,i)) else 0 := by
    change (if root.flow (some (b,i)) = some s.toNat then initial (some (b,i)) else 0) = _
    cases b <;> cases s <;> simp [root,initial]
  have hz : w none = 0 := by simp [w,weight,root]
  change (∑ x : Root, ∑ y : Root, f x y) ≤ _
  cases s <;> simp only [f,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,hz,zero_mul,mul_zero,
    zero_add,add_zero,he,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,cost_charge,sum_const_zero] <;>
    exact le_trans (le_of_eq (by simp [p,schedule,root,style])) radial_initial

theorem prefix_bound (k : Option ℕ) {S : ℝ} (h : bound 0 (weight k 0) (weight k 0) ≤ S)
    (N : ℕ) :
    (∑ n ∈ range N, ∑ c, (group n (weight k (n+1)) c)^2) ≤ S := by
  have he : (∑ n ∈ range N, amount n (weight k (n+1)) (weight k (n+1))) +
      E N (weight k N) (weight k N) ≤ S ∨ N = 0 := by
    induction N with
    | zero => exact Or.inr rfl
    | succ n ih =>
      left
      rw [sum_range_succ]
      rcases ih with ih|rfl
      · by_cases hn : 0 < n
        · have hs := physical_step (a := weight k (n+1)) (b := weight k (n+1)) hn
            (weight_nonneg k n) (weight_nonneg k n) (fun _ => rfl) (fun _ => rfl)
          linarith
        have en : n = 0 := by omega
        subst n
        rw [sum_range_zero,zero_add,add_comm]
        exact (first_estimate (a := weight k 1) (b := weight k 1) (weight_nonneg k 0)
          (weight_nonneg k 0) (fun _ => rfl) (fun _ => rfl)).trans h
      rw [sum_range_zero,zero_add,add_comm]
      exact (first_estimate (a := weight k 1) (b := weight k 1) (weight_nonneg k 0)
        (weight_nonneg k 0) (fun _ => rfl) (fun _ => rfl)).trans h
  rcases he with he|rfl
  · simp only [pow_two]
    exact (le_add_of_nonneg_right (E_nonneg _ (weight_nonneg k N) (weight_nonneg k N))).trans he
  rw [sum_range_zero]
  have hh : 0 ≤ bound 0 (weight k 0) (weight k 0) := by
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
      (mul_nonneg (weight_nonneg _ _ _) (weight_nonneg _ _ _)) (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (rate_nonneg _ _) (rate_nonneg _ _)) (charges_nonneg _ _ _ _ _ _ _))
  exact hh.trans h

theorem angular_budget (N : ℕ) :
    (∑ n ∈ range N, ∑ c, (group n (weight none (n+1)) c)^2) ≤ Astar :=
  prefix_bound none top_angle N

theorem radial_budget (s : Bool) (N : ℕ) :
    (∑ n ∈ range N, ∑ c, (group n (weight (some s.toNat) (n+1)) c)^2) ≤ Rstar :=
  prefix_bound _ (top_radial s) N

end CFMPA.Quant.Physical
