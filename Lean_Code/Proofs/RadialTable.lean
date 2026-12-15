import Lean_Code.Proofs.Quant.Share
import Lean_Code.Proofs.AnnulusFlow

/-! R2 L600–613. Real path masses use the integer rows of ch:first. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant.Physical Finset

abbrev U := (Fin 7 × Bool) ⊕ Fin 6
def endpt (i : Fin 4) (k : Bool) : Fin 7 := ⟨i.val + 1 + k.toNat,by cases k <;> simp <;> omega⟩
def apex (i : Fin 4) : U := .inr ⟨i.val+1,by omega⟩
def entry (j : Fin 7) (n : ℕ) := ((Style.radial j).value[n]?).getD 0
def units (u : U) (j : Fin 7) : ℕ :=
  match u with
  | .inl (l,k) => if j = l then entry j (1+k.toNat) else 0
  | .inr i => if j.val = i.val then entry j 3 else
              if j.val = i.val+1 then entry j 0 else 0

def part (u : U) (j : Fin 7) : ℕ :=
  ∑ i, ∑ k, if apex i = u ∧ endpt i k = j then 280 else 0

def coeff (u : U) (j : Fin 7) : ℝ := units u j / (10000:ℝ)
def plain (u : U) (j : Fin 7) : ℝ := ((units u j - part u j : ℕ) : ℝ)/10000

theorem plain_nonneg (u : U) (j : Fin 7) : 0 ≤ plain u j := by unfold plain; positivity
theorem coeff_nonneg (u : U) (j : Fin 7) : 0 ≤ coeff u j := by unfold coeff; positivity

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem part_le : ∀ u j, part u j ≤ units u j := by decide +kernel

theorem all_live : ∀ u, 0 < ∑ j, units u j := by decide +kernel

theorem sum_units : ∀ j, (∑ u, units u j) =
    if j = 0 ∨ j = 6 then 500 else 1800 := by decide +kernel

theorem coeff_live (u : U) : 0 < ∑ j, coeff u j := by
  simp only [coeff,← sum_div,← Nat.cast_sum]
  exact div_pos (by exact_mod_cast all_live u) (by norm_num)

theorem coeff_eq (u : U) (j : Fin 7) :
    coeff u j = plain u j + ∑ i, ∑ k, if apex i = u ∧ endpt i k = j then (0.028 : ℝ) else 0 := by
  rw [coeff,plain,Nat.cast_sub (part_le _ _),sub_div,eq_comm,sub_add_eq_add_sub,sub_eq_iff_eq_add]
  congr 1
  simp only [part,Nat.cast_sum,Finset.sum_div]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro k _
  split <;> norm_num

theorem total (j : Fin 7) :
    (∑ u, coeff u j) = if j = 0 ∨ j = 6 then (0.05:ℝ) else 0.18 := by
  simp only [coeff,← sum_div,← Nat.cast_sum,sum_units]
  split <;> norm_num

end CFMPA.Radial
