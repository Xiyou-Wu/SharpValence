import Lean_Code.Proofs.Quant.Dye
import Lean_Code.Proofs.Cover.Positions

/-! R2 Lemma ch:real. The eight explicit colors and the uncolored remainder. -/
noncomputable section
namespace CFMPA.Quant.Physical
open CFMP7 CFMP7.Combinatorics Finset
open scoped Classical

theorem tintStart_eq (s : Bool) (x : root.Ticket) :
    tintStart s x = ∑ i, ∑ k, dyeStart s i k x := by
  obtain ⟨i,b,j,h,_⟩ := x
  rcases i with _|⟨c,i⟩
  · simp [tintStart,dyeStart]
  by_cases hc : c = s
  · subst c
    cases b
    · simp [tintStart,dyeStart]
    change j ≤ 3 at h
    fin_cases i <;> interval_cases j <;> norm_num [tintStart,dyeStart,endpoint,colored,Fin.sum_univ_succ]
  simp [tintStart,dyeStart,hc]

theorem tintStart_le (s : Bool) (x : root.Ticket) :
    tintStart s x ≤ weight (some s.toNat) 1 x := by
  change _ ≤ (if root.flow x.parent = some s.toNat then initial x.parent else 0) *
    (style 0 x.parent).rate x.slot
  obtain ⟨i,b,j,h,_⟩ := x
  rcases i with _|⟨c,i⟩
  · simp [root,tintStart]
  by_cases hc : c = s
  · subst c
    change j ≤ 3 at h
    change _ ≤ (if root.flow (some (s,i)) = some s.toNat then initial (some (s,i)) else 0) *
      (Style.radial i).rate j
    fin_cases i <;> interval_cases j <;> cases b <;>
      norm_num [tintStart,root,initial,colored,Style.rate,Style.value,Fin.ext_iff]
  cases c <;> cases s <;> simp [root,tintStart] at *

theorem tint_eq (s : Bool) (n) (x : X n) :
    tint s n x = ∑ i, ∑ k, dye s i k n x := by
  induction n with
  | zero => simp [tint,dye,afterOne]
  | succ n ih =>
    cases n with
    | zero => exact tintStart_eq s x
    | succ n =>
      change (p (n+1)).Ticket at x
      have hh := ih x.parent
      simp only [tint,dye] at hh ⊢
      simp only [afterOne_step _ (Nat.succ_pos n),hh,sum_mul]

theorem tint_le (s : Bool) (n) (x : X n) :
    tint s n x ≤ weight (some s.toNat) n x := by
  induction n with
  | zero => exact weight_nonneg _ _ _
  | succ n ih =>
    cases n with
    | zero => exact tintStart_le _ _
    | succ n =>
      change (p (n+1)).Ticket at x
      exact mul_le_mul_of_nonneg_right (ih x.parent) (share_nonneg _ x)

theorem dye_le (s : Bool) (i k) (n) (x : X n) :
    dye s i k n x ≤ weight (some s.toNat) n x := by
  apply le_trans _ (tint_le s n x)
  rw [tint_eq]
  exact (single_le_sum (f := fun b => dye s i b n x) (fun _ _ => dye_nonneg _ _ _ _ _) (mem_univ k)).trans
    (single_le_sum (f := fun j => ∑ b, dye s j b n x) (fun _ _ => sum_nonneg (fun _ _ => dye_nonneg _ _ _ _ _)) (mem_univ i))

theorem group_tint (s : Bool) (n) (c : Position n) :
    group n (tint s (n+1)) c = ∑ i, ∑ k, group n (dye s i k (n+1)) c := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  unfold group
  conv_rhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm (s := (univ : Finset (Fin 4)))]
  exact sum_congr rfl fun y _ => by split_ifs <;> simp [tint_eq]

namespace Tower.Address
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q}
variable (a : Address w V)

theorem good_dye (s i k) : a.flow.Good (dye s i k) 1 := by
  refine ⟨dye_nonneg s i k,?_,fun n hn y => afterOne_step _ hn y⟩
  intro n hn
  obtain rfl : n = 0 := by omega
  exact fun _ => rfl

theorem good_tint (s) : a.flow.Good (tint s) 1 := by
  refine ⟨tint_nonneg s,?_,fun n hn y => afterOne_step _ hn y⟩
  intro n hn
  obtain rfl : n = 0 := by omega
  exact fun _ => rfl

end Tower.Address
end CFMPA.Quant.Physical
