import Lean_Code.Proofs.Cover.FlowBudget
import Lean_Code.Proofs.Quant.ColoredBudget
import Lean_Code.Proofs.Quant.Colored
import Lean_Code.Proofs.Quant.Budgets
import Lean_Code.Proofs.Volume.Swap
import Lean_Code.Proofs.Volume.GroupCap

/-! R2 Proposition 5.1. Remove all zero-volume entries from each
partition and match the surviving groups by the cone involution. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q}

namespace Address
variable (a : Address w V)

abbrev radial (s : Bool) := weight (some s.toNat)

def bucket (s : Bool) (n) (c : Position n) :=
  (a.pieces n c).filter fun v => a.flow.b (radial s) v ≠ 0

theorem bucket_cover (s : Bool) (n : ℕ) {v} :
    (∃! c, v ∈ a.bucket s n c) ↔ v ∈ a.G n ∧ a.flow.b (radial s) v ≠ 0 := by
  constructor
  · rintro ⟨c,hc,_⟩
    obtain ⟨he,hp⟩ := mem_filter.mp hc
    exact ⟨a.pieces_sub n c he,hp⟩
  rintro ⟨hv,he⟩
  obtain ⟨c,hc,hu⟩ := a.complete (a.good _) (Nat.zero_le _) hv he
  exact ⟨c,mem_filter.mpr ⟨hc,he⟩,fun d hd => hu _ (mem_filter.mp hd).1⟩

theorem bucket_sum (s n c) :
    ∑ v ∈ a.bucket s n c, a.flow.b (radial s) v = group n (radial s (n+1)) c := by
  rw [←a.group_sum]
  exact sum_subset (filter_subset _ _) fun v hv h =>
    by_contra (fun he => h (mem_filter.mpr ⟨hv,he⟩))

theorem bucket_color (s i k n c) :
    ∑ v ∈ a.bucket s (n+1) c, a.flow.after 1 (dye s i k) v =
      group (n+1) (dye s i k (n+2)) c := by
  rw [←a.partition (a.good_dye s i k) (Nat.succ_pos n)]
  let d := dye s i k
  calc
    _ = ∑ v ∈ a.bucket s (n+1) c, a.flow.b d v := by
      exact sum_congr rfl fun v hv =>
        Flow.after_eq (Nat.succ_pos n) (a.pieces_sub _ _ (mem_filter.mp hv).1)
    _ = _ := by
      refine sum_subset (filter_subset _ _) fun v hv he => ?_
      have zero : a.flow.b (radial s) v = 0 := by_contra fun h => he (mem_filter.mpr ⟨hv,h⟩)
      have bound : a.flow.b d v ≤ a.flow.b (radial s) v := by
        unfold Flow.b Flow.atLayer
        split
        · exact sum_le_sum fun y _ => by split; exact dye_le _ _ _ _ _;exact le_rfl
        exact le_rfl
      exact le_antisymm (bound.trans_eq zero) ((a.good_dye s i k).nonneg v)

theorem bucket_pos (s n c) : (a.bucket s n c).Nonempty ↔ 0 < group n (radial s (n+1)) c := by
  rw [← a.bucket_sum]
  constructor
  · rintro ⟨v,hv⟩
    exact lt_of_lt_of_le (lt_of_le_of_ne ((a.good _).nonneg v) (Ne.symm (mem_filter.mp hv).2))
      (single_le_sum (fun x _ => (a.good _).nonneg x) hv)
  intro h
  by_contra! e
  simp [e] at h

theorem bucket_iff (n c) :
    (a.bucket false n c).Nonempty ↔ (a.bucket true n (swapPos n c)).Nonempty := by
  rw [a.bucket_pos,a.bucket_pos]
  exact iff_of_eq (congrArg (fun x : ℝ => 0 < x) (group_weight_swap n c))

theorem physical_cap (k : Option ℕ) (n) (v) (hv : v ∈ a.G n) :
    a.flow.b (weight k) v ≤ (if k = none then 0.212 else 0.060)*0.46^n := by
  by_cases h : a.flow.b (weight k) v = 0
  · rw [h];split <;> positivity
  obtain ⟨c,hc,_⟩ := a.complete (a.good _) (Nat.zero_le _) hv h
  apply le_trans (single_le_sum (f := a.flow.b (weight k)) (fun x _ => (a.good _).nonneg x) hc)
  rw [a.group_sum]
  exact group_cap _ _ _

theorem color_budget (s) (S : Finset V) :
    4 * (∑ v ∈ S, a.flow.b (radial s) v * a.flow.after 1 (tint s) v) ≤ Mstar := by
  have H := a.budget (a.good (some s.toNat)) (a.good_tint s)
    (show 0 ≤ 1 by decide) le_rfl (S := Mstar/4)
  have he (v) : a.flow.b (radial s) v * a.flow.after 1 (tint s) v =
      a.flow.after 1 (radial s) v * a.flow.after 1 (tint s) v := by
    unfold Flow.after; split <;> simp
  simp_rw [he]
  rw [mul_comm,←le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  apply H _ S
  intro N
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm]
  apply le_trans _ (mixed_budget s N)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => ?_) (by norm_num)
  split
  · exact le_rfl
  exact sum_nonneg fun c _ => mul_nonneg (group_nonneg _ (weight_nonneg _ _) _)
    (group_nonneg _ (tint_nonneg _ _) _)

end Address
end CFMPA.Quant.Physical.Tower
