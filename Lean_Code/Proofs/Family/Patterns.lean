import Lean_Code.Proofs.Family.Symmetry
import Lean_Code.Proofs.Change

/-! R2 Proposition 11.1. Full treatment of the three support sizes and
the two possible configurations of a pair of local occurrences. -/
noncomputable section
namespace CFMPA.Family.Patterns
open CFMP7 Cell Global

def labels (q : Flags.Local) : VPerm := Equiv.ofBijective _ (Slot.order_bijective q)

theorem slot_labels (q : Flags.Local) (j : Fin 6) :
    permSlot (labels q) j = Slot.perm q j :=
  (by decide : ∀ q j, Glue.index (Slot.order q (Slot.endpoints j).1)
    (Slot.order q (Slot.endpoints j).2) = Slot.perm q j) q j

def assign (A : Finset (Fin 6)) (s v : ℝ) : Six := fun j => if j ∈ A then s else v

theorem single (a : Fin 6) (b s v : ℝ) :
    cov b (assign {a} s v) = cov b ![s,v,v,v,v,v] := by
  have H : ∀ a, ∃ q, ∀ j, j = a ↔ Slot.perm q j = 0 := by decide
  obtain ⟨q,h⟩ := H a
  rw [← cov_perm b ![s,v,v,v,v,v] (labels q)]
  congr 1
  funext j
  simp only [assign,Function.comp_apply,Finset.mem_singleton,h,slot_labels]
  generalize Slot.perm q j = k; fin_cases k <;> rfl

set_option maxHeartbeats 3000000 in
theorem pair_patterns : ∀ a b, a ≠ b → ∃ q, ∀ j, (j = a ∨ j = b) ↔
    Slot.perm q j = 0 ∨ Slot.perm q j = (if opposite a = b then 5 else 1) := by decide

theorem pair (a d : Fin 6) (had : a ≠ d) (b s v : ℝ) :
    cov b (assign {a,d} s v) =
    if opposite a = d then cov b ![s,v,v,v,v,s] else cov b ![s,s,v,v,v,v] := by
  obtain ⟨q,h⟩ := pair_patterns a d had
  split
  next e =>
    rw [← cov_perm b ![s,v,v,v,v,s] (labels q)]
    congr 1
    funext j
    simp only [assign,Function.comp_apply,Finset.mem_insert,Finset.mem_singleton,
      h,slot_labels,if_pos e]
    generalize Slot.perm q j = k; fin_cases k <;> rfl
  next e =>
    rw [← cov_perm b ![s,s,v,v,v,v] (labels q)]
    congr 1
    funext j
    simp only [assign,Function.comp_apply,Finset.mem_insert,Finset.mem_singleton,
      h,slot_labels,if_neg e]
    generalize Slot.perm q j = k; fin_cases k <;> rfl

def opp (A : Finset (Fin 6)) : Prop := ∃ j ∈ A, opposite j ∈ A
instance (A : Finset (Fin 6)) : Decidable (opp A) := by unfold opp; infer_instance

theorem block (A : Finset (Fin 6)) (h : A.card ≤ 2) (b s v : ℝ) :
    cov b (assign A s v) =
      (if A.card = 0 then cov b ![v,v,v,v,v,v] else 0) +
      (if A.card = 1 then cov b ![s,v,v,v,v,v] else 0) +
      (if A.card = 2 then cov b ![s,s,v,v,v,v] else 0) +
      (if opp A then Change.gap b s v else 0) := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · rcases (by omega : A.card = 0 ∨ A.card = 1) with e | e
    · have hA := Finset.card_eq_zero.mp e
      subst A
      have K : assign ∅ s v = ![v,v,v,v,v,v] := by funext j; fin_cases j <;> rfl
      simp [K,opp]
    · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp e
      have K : ∀ j, ¬ opp {j} := by decide
      simp [single,K]
  · obtain ⟨a,d,had,rfl⟩ := Finset.card_eq_two.mp h
    have H : ∀ a d, opp {a,d} ↔ opposite a = d := by decide
    rw [pair a d had,h]
    by_cases he : opposite a = d <;> simp [H,he,Change.gap]

end CFMPA.Family.Patterns
