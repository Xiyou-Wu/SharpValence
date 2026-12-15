import Lean_Code.Proofs.Quant.Mixed

/-! R2 split:color. Partial sums on physical ticket classes at all depths.
At depth one the tinted leaf tickets never contribute to a center group. -/
noncomputable section
namespace CFMPA.Quant.Physical
open Finset
open scoped Classical

theorem first_mix (s : Bool) :
    4 * (E 1 (weight (some s.toNat) 1) (tint s 1) +
      amount 0 (weight (some s.toNat) 1) (tint s 1)) ≤ Mstar := by
  letI : Fintype (p 0).Ticket := finiteX 1
  letI : Fintype root.Ticket := finiteX 1
  rw [energy_group]
  apply le_trans _ mixed_initial
  rw [← mixed_sum s]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (due_le_charge _ _)
      (mul_nonneg (weight_nonneg _ _ _) (tint_nonneg _ _ _))

theorem mixed_budget (s : Bool) (N : ℕ) :
    4 * (∑ n ∈ range N, ∑ c, group n (weight (some s.toNat) (n+1)) c *
      group n (tint s (n+1)) c) ≤ Mstar := by
  let f := weight (some s.toNat)
  let g := tint s
  have hh (n : ℕ) :
      4 * ((∑ m ∈ range (n+1), amount m (f (m+1)) (g (m+1))) +
        E (n+1) (f (n+1)) (g (n+1))) ≤ Mstar := by
    induction n with
    | zero =>
      rw [sum_range_one,add_comm]
      exact first_mix s
    | succ n ih =>
      rw [sum_range_succ]
      have h := physical_step (a := f (n+2)) (b := g (n+2)) (Nat.succ_pos n)
        (weight_nonneg (some s.toNat) (n+1)) (tint_nonneg s (n+1)) (fun _ => rfl) (fun _ => rfl)
      change E (n+2) (f _) (g _) + amount _ (f _) (g _) ≤ E (n+1) (f _) (g _) at h
      linarith
  cases N with
  | zero => norm_num [Mstar]
  | succ n =>
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (E_nonneg _ (weight_nonneg _ _) (tint_nonneg _ _))) (by norm_num : (0:ℝ) ≤ 4)).trans (hh n)

theorem tint_zero (s : Bool) (c : Position 0) : group 0 (tint s 1) c = 0 := by
  letI : Fintype (p 0).Ticket := finiteX 1
  unfold group
  apply sum_eq_zero
  intro x _
  split
  next h =>
    change root.Ticket at x
    change tintStart s x = 0
    unfold tintStart
    split <;> simp [h.1]
  rfl

end CFMPA.Quant.Physical
