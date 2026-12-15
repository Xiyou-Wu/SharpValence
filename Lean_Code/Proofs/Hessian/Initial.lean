import Lean_Code.Proofs.Hessian.Tickets
import Lean_Code.Proofs.Quant.Color

/-! R2 §5 exact checks at the initial split. The common integer unit
of all three cost expressions is 10⁻¹². -/
noncomputable section
namespace CFMPA.Quant.Physical
open Style Finset
open scoped Classical

private theorem mass (i : Fin 7) :
    initial (some (false,i)) = ((radial i).value.sum:ℝ)/10000 := by
  fin_cases i <;> norm_num [initial,value] <;> decide

theorem angle_initial : cost angle angle (onRow angle) ≤ Astar := by
  have he := scaledN angle angle _ _ (on_scale angle)
  have hc : totalN angle angle (onN angle) ≤ 652127083600 := by decide +kernel
  have hh : (totalN angle angle (onN angle) : ℝ) ≤ 652127083600 := by exact_mod_cast hc
  rw [← he,show angle.value.sum = 10000 by decide] at hh
  norm_num [Astar] at hh ⊢
  linarith

private def radN (i j : Fin 7) :=
  (if i = j then totalN (radial i) (radial i) (onN (radial i)) else 0) +
  ∑ u : Bool, if (if u then i.val+1 = j.val else j.val+1 = i.val)
    then totalN (radial i) (radial j) (crossN (radial i) (radial j) u) else 0

private theorem rad_scale (i j : Fin 7) :
    initial (some (false,i)) * initial (some (false,j)) *
      ((if i=j then cost (radial i) (radial i) (onRow (radial i)) else 0) +
      ∑ u : Bool, if StepTo i.val j.val u then cost (radial i) (radial j)
        (across (radial i) (radial j) u) else 0) * 1000000000000 = (radN i j : ℝ) := by
  rw [mass,mass,mul_add,add_mul,radN,Nat.cast_add,Nat.cast_sum]
  congr 1
  · rw [Nat.cast_ite]
    split
    · next he =>
        subst j
        rw [← scaledN _ _ _ _ (on_scale (radial i))]
        ring
    simp
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro u _
  rw [Nat.cast_ite]
  unfold StepTo
  split_ifs
  · rw [← scaledN _ _ _ _ (cross_scale (radial i) (radial j) u)]; ring
  all_goals first | rw [← scaledN _ _ _ _ (cross_scale (radial i) (radial j) u)]; ring | simp

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem radial_initial :
    (∑ i : Fin 7, ∑ j : Fin 7,
      initial (some (false,i)) * initial (some (false,j)) *
      ((if i=j then cost (radial i) (radial i) (onRow (radial i)) else 0) +
      ∑ u : Bool, if StepTo i.val j.val u then cost (radial i) (radial j)
        (across (radial i) (radial j) u) else 0)) ≤ Rstar := by
  have h : (∑ i, ∑ j, radN i j) ≤ 167618424600 := by decide +kernel
  have hh : ((∑ i, ∑ j, radN i j : ℕ) : ℝ) ≤ 167618424600 := by exact_mod_cast h
  simp only [Nat.cast_sum,← rad_scale,← sum_mul] at hh
  rw [Rstar]
  linarith only [hh]

private def colorN (i : Fin 7) (k : ℕ) :=
  if (1 ≤ i.val ∧ i.val ≤ 4 ∧ k = 3) ∨ (2 ≤ i.val ∧ i.val ≤ 5 ∧ k = 0) then 280 else 0

private def mixedN (i : Fin 7) :=
  ∑ j ∈ range 4, ∑ k ∈ range 4,
    (radial i).value[j]?.getD 0 * colorN i k * onN (radial i) true true j k

private theorem mixed_scale (i : Fin 7) : mixedCost i * 1000000000000 = (mixedN i : ℝ) := by
  have hp : 0 < ((radial i).value.sum:ℝ) := by exact_mod_cast (total (radial i)).1
  simp only [mixedCost,mixedN,sum_mul,Nat.cast_sum,Nat.cast_mul]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  have he : colored i k = (colorN i k : ℝ)/10000 := by
    unfold colored colorN
    rw [Nat.cast_ite]
    split <;> norm_num
  rw [mass,he,← on_scale,rate]
  field_simp
  ring

theorem mixed_initial : 4 * (∑ i : Fin 7, mixedCost i) ≤ Mstar := by
  have h : 4 * (∑ i, mixedN i) ≤ 36306200000 := by decide +kernel
  have hh : ((4 * (∑ i, mixedN i) : ℕ) : ℝ) ≤ 36306200000 := by exact_mod_cast h
  simp only [Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat,← mixed_scale,← sum_mul] at hh
  rw [Mstar]
  linarith only [hh]

end CFMPA.Quant.Physical
