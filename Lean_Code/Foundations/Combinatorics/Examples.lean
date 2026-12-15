import Mathlib.Algebra.Group.Fin.Basic
import Lean_Code.Foundations.Combinatorics.Slot
/-! The two-block example is ported from CFMP8/phase8/CFMP8/Example.lean. -/
/-! A nonempty two-block pairing. Its only edge has degree 12 and every
    tetrahedron reads the same edge six times. The opposite direction of
    traversal must not create another occurrence. -/
namespace CFMP7.Example
open CFMP7.Flags

def swapFace : Fin 4 → Fin 4 := ![1, 0, 2, 3]
def swapBlock (f : Face Bool) : Face Bool := (!f.1, swapFace f.2)
def phase (f : Face Bool) : Fin 3 :=
  if (if f.1 then swapFace f.2 else f.2) = 1 then 1 else 0
def reverse (f : Face Bool) : Fin 3 ≃ Fin 3 where
  toFun i := phase f - i
  invFun i := phase f - i
  left_inv _ := sub_sub_cancel _ _
  right_inv _ := sub_sub_cancel _ _

def pairing : Pairing Bool where
  mate := swapBlock
  twice := by unfold Function.Involutive; decide
  different := by decide
  perm := reverse
  inverse := by decide
  reverses := by decide

/-- Orbit of a chosen flag in the direction G ∘ B. -/
def tour : Fin 12 → Flags.Flag Bool :=
  ![((false,0),0), ((true,2),1), ((false,1),0), ((true,3),0),
    ((false,2),0), ((true,0),1), ((false,0),1), ((true,0),2),
    ((false,3),1), ((true,1),0), ((false,3),0), ((true,2),0)]

/-- Both flags of each marked occurrence have the same index. -/
def position (h : Flags.Flag Bool) : Fin 12 :=
  if h.1.1 then
    ![![1,5,7], ![9,5,11], ![11,1,3], ![3,7,9]] h.1.2 h.2
  else
    ![![0,6,8], ![2,6,4], ![4,0,10], ![10,8,2]] h.1.2 h.2

set_option maxHeartbeats 2000000

theorem next_tour : ∀ i : Fin 12, G pairing (B (tour i)) = tour (i+1) := by
  decide +kernel

theorem covers : ∀ h : Flags.Flag Bool, h = tour (position h) ∨ h = B (tour (position h)) := by
  decide +kernel

theorem marked_once : ∀ i : Fin 12, position (tour i) = i ∧ position (B (tour i)) = i := by
  decide +kernel

theorem all_walk : ∀ j n : Fin 12,
    Links.walk B (G pairing) (tour j) n.val = tour (j + n) := by
  decide +kernel

theorem closed : ∀ h : Flags.Flag Bool, Links.walk B (G pairing) h 12 = h := by
  decide +kernel

theorem no_short_return : ∀ h : Flags.Flag Bool, ∀ i : Fin 11,
    position (Links.walk B (G pairing) h (i.val+1)) ≠ position h := by
  decide +kernel





def oneEdge : Flags.Flag Bool → Unit := fun _ => ()

private theorem linked_walk {h k : Flags.Flag Bool} (hk : Linked pairing h k) (n : ℕ) :
    Linked pairing h (Links.walk B (G pairing) k n) := by
  induction n with
  | zero => exact hk
  | succ n ih => exact ih.flip.cross

theorem connected : Connected pairing oneEdge := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  intro h k _
  have s : Linked pairing h (tour (position h)) := by
    rcases covers h with e|e
    · exact e ▸ Linked.start
    · have eq : B h = tour (position h) := (congrArg B e).trans (B_involutive _)
      rw [← eq]
      exact Linked.start.flip
  have t := linked_walk s (position k - position h).val
  rw [all_walk, add_sub_cancel] at t
  rcases covers k with e|e
  · exact e.symm ▸ t
  · exact e.symm ▸ t.flip

theorem degree12 (x : Unit) : degree oneEdge x = 12 := by
  cases x
  simp [degree, fiber, oneEdge, Flags.Pos]


open scoped Classical

/-- This is the actual quotient edge type, independent of the test labelling. -/
theorem actual_degree12 (x : Edge pairing) : degree (edge pairing) x = 12 := by
  obtain ⟨h, rfl⟩ := edge_onto pairing x
  rw [degree_eq_period pairing _ (edge_connected pairing)]
  exact (degree_eq_period pairing _ connected h).symm.trans (degree12 _)

theorem all_identified (x y : Edge pairing) : x = y := by
  obtain ⟨h,rfl⟩ := edge_onto pairing x
  obtain ⟨k,rfl⟩ := edge_onto pairing y
  exact Quotient.sound (connected.reach h k rfl)

def neg (a : Fin 3) : Fin 3 ≃ Fin 3 where
  toFun i := a-i
  invFun i := a-i
  left_inv _ := sub_sub_cancel _ _
  right_inv _ := sub_sub_cancel _ _

/-- All four faces of each block meet the other block, with alternating phases. -/
def sixPair : Pairing Bool where
  mate f := (!f.1, f.2)
  twice := by unfold Function.Involutive; decide
  different := by decide
  perm f := neg (![0,1,0,1] f.2)
  inverse := by decide
  reverses := by decide

/-- Faces 0 and 1 are paired within each block. Faces 2 and 3 cross. -/
def selfPair : Pairing Bool where
  mate f := if f.2 < 2 then (f.1, 1-f.2) else (!f.1, f.2)
  twice := by unfold Function.Involutive; decide
  different := by decide
  perm f := neg (if f.2 < 2 then 1 else 0)
  inverse := by decide
  reverses := by decide

theorem self_glued (b : Bool) : selfPair.mate (b,0) = (b,1) := rfl

theorem exact_degree (P : Pairing Bool) (n : ℕ) (pos : 0 < n)
    (close : ∀ h, Links.walk B (G P) h n = h)
    (first : ∀ h, ∀ i : Fin (n-1), Links.walk B (G P) h (i.val+1) ≠ h)
    (x : Edge P) : degree (edge P) x = n := by
  obtain ⟨h,rfl⟩ := edge_onto P x
  rw [degree_eq_period P _ (edge_connected P)]
  have he : Function.IsPeriodicPt (step P) n h := (walk_eq P h n).symm.trans (close h)
  apply le_antisymm (he.minimalPeriod_le pos)
  by_contra! hlt
  change period P h < n at hlt
  have hp := period_pos P h
  apply first h ⟨period P h - 1, by omega⟩
  rw [Nat.sub_add_cancel hp]
  exact period_walk P h

theorem all_six (x : Edge sixPair) : degree (edge sixPair) x = 6 :=
  exact_degree sixPair 6 (by decide) (by decide +kernel) (by decide +kernel) x

theorem six_rejected : ¬ ∀ x, 7 ≤ degree (edge sixPair) x := by
  intro h
  have hx := h (edge sixPair ((false,0),0))
  rw [all_six] at hx
  omega

theorem self_twelve (x : Edge selfPair) : degree (edge selfPair) x = 12 :=
  exact_degree selfPair 12 (by decide) (by decide +kernel) (by decide +kernel) x

end CFMP7.Example

