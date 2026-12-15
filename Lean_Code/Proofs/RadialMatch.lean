import Lean_Code.Proofs.RadialPartition
import Lean_Code.Proofs.Quant.Colored

/-! R2 6.3. Per-position mass agreement on the two physical supports.
The partition includes all future generations, with no truncation. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant.Physical CFMPA.Cover Finset
open scoped Classical
variable {T V : Type} [Fintype T] {Q : CFMP7.Flags.Pairing T} {w : Tower Q}
variable (a : w.Address V)

structure Accounts (F : Annulus.Flow (Fin 7) U (Fin 4) (Support a)) : Prop where
  first : ∀ v, v ∈ F.level ↔ v.val ∈ a.G 0
  total : ∀ s v, F.b0 s v + ∑ i, ∑ k, F.bc s i k v = a.flow.b (side s) v.val
  color : ∀ s i k v, v ∉ F.level → F.bc s i k v = a.flow.after 1 (dye s i k) v.val

theorem dye_zero (s : Bool) (i k) (v : V) (h : a.flow.b (side s) v = 0) :
    a.flow.b (dye s i k) v = 0 := by
  apply le_antisymm _ ((a.good_dye s i k).nonneg v)
  rw [← h]
  unfold Flow.b
  split
  · apply sum_le_sum
    intro x _
    split
    · exact dye_le s i k _ _
    exact le_rfl
  exact le_rfl

variable {a} {F : Annulus.Flow (Fin 7) U (Fin 4) (Support a)} (A : Accounts a F)
include A

theorem Accounts.dyed (p : Later) (s : Bool) (i k) :
    HasSum ((region a p s).indicator (F.bc s i k)) (Radial.dyed p i k) := by
  rw [← dyed_swap p s,← a.partition (a.good_dye s i k) (Nat.le_add_left 1 p.1)]
  apply restrict_sum
  · exact fun v _ => dye_zero a s i k v
  intro v hv
  have he := a.pieces_sub _ _ hv.1
  have hn : v ∉ F.level := fun hh =>
    disjoint_left.mp (a.apart _ _ (Nat.succ_ne_zero p.1)) he ((A.first v).mp hh)
  rw [A.color s i k v hn]
  exact Flow.after_eq (p := a.flow) (w := dye s i k) (Nat.le_add_left 1 p.1) he

theorem Accounts.matched (p : Later) (s : Bool) (c : Annulus.Flow.Color (Fin 4)) :
    HasSum ((region a p s).indicator (F.letter s c)) (shareAt p c) := by
  cases c with
  | some ik => exact A.dyed p s ik.1 ik.2
  | none =>
    have H : HasSum ((region a p s).indicator (fun v => a.flow.b (side s) v.val)) (gross p) := by
      rw [← gross_swap p s,← a.group_sum _ (p.1+1)]
      exact restrict_sum _ p s _ _ (fun _ _ h => h) (fun _ _ => rfl)
    have E : HasSum (fun v => ∑ i, ∑ k, (region a p s).indicator (F.bc s i k) v)
        (∑ i, ∑ k, Radial.dyed p i k) := by
      apply hasSum_sum
      intro i _
      exact hasSum_sum (fun k _ => A.dyed p s i k)
    have eq : (region a p s).indicator (F.letter s none) =
        fun v => (region a p s).indicator (fun v => a.flow.b (side s) v.val) v -
          ∑ i, ∑ k, (region a p s).indicator (F.bc s i k) v := by
      funext v
      by_cases h : v ∈ region a p s
      · simp only [Set.indicator_of_mem h,Annulus.Flow.letter,← A.total,add_sub_cancel_right]
      simp [Set.indicator_of_notMem h]
    rw [eq]
    exact H.sub E

theorem Accounts.other (p : Later) (s : Bool) (v : Support a) (hv : v ∈ region a p s)
    (c : Annulus.Flow.Color (Fin 4)) : F.letter (!s) c v = 0 := by
  have H := A.total (!s) v
  rw [exclusive a hv.2] at H
  have h0 : 0 ≤ F.b0 (!s) v := F.letter_pos _ none _
  have hp : ∀ i k, 0 ≤ F.bc (!s) i k v := fun i k => F.letter_pos _ (some (i,k)) _
  have hs : ∀ i, 0 ≤ ∑ k, F.bc (!s) i k v := fun i => sum_nonneg fun k _ => hp i k
  cases c with
  | none =>
    exact le_antisymm (by change F.b0 _ _ ≤ 0; linarith [sum_nonneg (s := univ) (fun i _ => hs i)]) h0
  | some ik =>
    have he := (single_le_sum (f := fun k => F.bc (!s) ik.1 k v) (fun k _ => hp ik.1 k)
      (mem_univ ik.2)).trans (single_le_sum (fun i _ => hs i) (mem_univ ik.1))
    exact le_antisymm (he.trans (by linarith)) (hp _ _)

end CFMPA.Radial
