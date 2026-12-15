import Lean_Code.Proofs.Quant.CyclePotential

/-! R2 §8, exact initial potential including the two cyclic corner entries. -/
noncomputable section
namespace CFMPA.Quant.Physical.Cycle
open scoped Classical
open Finset Style
variable (D : Size)

abbrev mass (s : Bool) := weight D (some s.toNat)

theorem mass_start (s : Bool) (x : Root D) :
    mass D s 0 x = if x.1 = s then 1/(D.val:ℝ) else 0 := by
  obtain ⟨b,i⟩ := x
  cases b <;> cases s <;> simp [mass,weight,root]

theorem unit_mass (s : Bool) : ∑ x, mass D s 0 x = 1 := by
  have hp : (D.val : ℝ) ≠ 0 := by exact_mod_cast (show D.val ≠ 0 by have := D.property;omega)
  change ∑ x : Root D, mass D s 0 x = 1
  rw [Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [mass_start,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem charge_start (x y : Root D) :
    coeff D 0 x y = (if x = y then 0.8916 else 0) +
      ∑ u, if y = (x.1,next D x.2 u) then 0.0682 else 0 := by
  have hd : (middle false).diag = 0.8916 := by norm_num [Style.diag,kind,CFMPA.Quant.D]
  have hc : off (middle false) (middle false) = 0.0682 := by norm_num [off,kind,C]
  unfold coeff
  simp only [show ∀ x : Root D, style D 0 x = middle false from fun _ => rfl,hd,hc]
  apply congrArg₂ (· + ·)
  · exact if_congr Iff.rfl rfl rfl
  exact sum_congr rfl fun u _ => if_congr Iff.rfl rfl rfl

theorem cost_start (s : Bool) (x : Root D) :
    (∑ y : Root D, mass D s 0 x * mass D s 0 y * coeff D 0 x y) =
      mass D s 0 x * (1.028 / (D.val:ℝ)) := by
  simp only [charge_start,Fintype.sum_bool,mul_add,mul_ite,mul_zero,sum_add_distrib,
    sum_ite_eq,sum_ite_eq',mem_univ,if_true,mass_start]
  split <;> ring

theorem energy_start (s : Bool) : E D 0 (mass D s 0) (mass D s 0) = 1.028 / (D.val:ℝ) := by
  unfold E
  change (∑ x : Root D, ∑ y : Root D, mass D s 0 x * mass D s 0 y * coeff D 0 x y) = _
  simp only [cost_start,← sum_mul]
  exact congrArg (· * (1.028 / (D.val:ℝ))) (unit_mass D s) |>.trans (one_mul _)

theorem budget (s : Bool) (N : ℕ) :
    (∑ n ∈ range N, ∑ c, (group D n (mass D s (n+1)) c)^2) ≤ 1.028/(D.val:ℝ) := by
  let m := mass D s
  have h (n : ℕ) : E D n (m n) (m n) +
      ∑ j ∈ range n, amount D j (m (j+1)) (m (j+1)) ≤ 1.028/(D.val:ℝ) := by
    induction n with
    | zero => rw [sum_range_zero,add_zero,energy_start]
    | succ n ih =>
      rw [sum_range_succ,← add_assoc,add_right_comm]
      exact le_trans (add_le_add_left (physical_step (f := m n) (g := m n)
        (a := m (n+1)) (b := m (n+1)) (weight_nonneg _ _ _) (weight_nonneg _ _ _)
        (fun _ => rfl) (fun _ => rfl)) _) ih
  simp only [pow_two]
  exact le_trans (le_add_of_nonneg_left (E_nonneg N (weight_nonneg _ _ _) (weight_nonneg _ _ _))) (h N)

end CFMPA.Quant.Physical.Cycle
