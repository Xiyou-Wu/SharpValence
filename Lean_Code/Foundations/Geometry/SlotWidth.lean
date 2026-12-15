import Lean_Code.Foundations.Geometry.EdgeFrame
import Lean_Code.Foundations.Combinatorics.Orient

noncomputable section
namespace CFMP7.Frame.Orbit
open Realization Flags
variable {T : Type} {P : Realization.Pairing T} {X : Spec.Edge P → ℝ}

theorem order_pair {a b : Equiv.Perm Idx}
    (h : Glue.index (a 0) (a 1) = Glue.index (b 0) (b 1)) :
    ((a 0 = b 0 ∧ a 1 = b 1) ∨ (a 0 = b 1 ∧ a 1 = b 0)) ∧
    ((a 2 = b 2 ∧ a 3 = b 3) ∨ (a 2 = b 3 ∧ a 3 = b 2)) := by
  have H : ∀ i j k l : Idx, i ≠ j → k ≠ l → Glue.index i j = Glue.index k l →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by decide
  have e := H _ _ _ _ (a.injective.ne (by decide)) (b.injective.ne (by decide)) h
  have K (i : Idx) (hi : i ≠ 0) (hj : i ≠ 1) : a i = b 2 ∨ a i = b 3 := by
    obtain ⟨j,hj'⟩ := b.surjective (a i)
    have h1 := a.injective.ne hi
    have h2 := a.injective.ne hj
    fin_cases j <;> grind
  have t := K 2 (by decide) (by decide)
  have s := K 3 (by decide) (by decide)
  have n := a.injective.ne (by decide : (2 : Idx) ≠ 3)
  exact ⟨e,by grind⟩

theorem width_eq (A : Realization.Gram) {a b : Equiv.Perm Idx}
    (h : Glue.index (a 0) (a 1) = Glue.index (b 0) (b 1)) :
    Edge.width A a = Edge.width A b := by
  let w (a : Equiv.Perm Idx) := Gram.angle (edge A (a 0) (a 1))
    (edge A (a 0) (a 2)) (edge A (a 0) (a 3)) (edge A (a 1) (a 2))
    (edge A (a 1) (a 3)) (edge A (a 2) (a 3))
  change w a = w b
  unfold w
  rcases order_pair h with ⟨⟨h0,h1⟩|⟨h0,h1⟩,⟨h2,h3⟩|⟨h2,h3⟩⟩ <;> rw [h0,h1,h2,h3]
  · rw [edge_swap A (b 2) (b 3),Gram.angle_swap_opp]
  · rw [edge_swap A (b 0) (b 1),Gram.angle_swap_root]
  · rw [edge_swap A (b 0) (b 1),edge_swap A (b 2) (b 3),Gram.angle_swap_root,Gram.angle_swap_opp]

theorem width_dihedral (hp : ∀ e, 1 < X e) (t : T) (a : Equiv.Perm Idx) :
    Edge.width (gramOf (Spec.edgeMap P) X hp t) a =
      Spec.dihedral P X (t,Glue.index (a 0) (a 1)) := by
  let i := Glue.index (a 0) (a 1)
  let b := Equiv.ofBijective _ (Slot.order_bijective (pick i))
  have eq : i = Glue.index (b 0) (b 1) :=
    (by decide : ∀ j, j = Glue.index (Slot.order (pick j) 0) (Slot.order (pick j) 1)) i
  rw [width_eq _ (a := a) (b := b) eq]
  have entries (j : Fin 6) :
      slots (reorder (gramOf (Spec.edgeMap P) X hp t) b) j =
      Spec.localSix P X (t,i) j := by
    let u := (Slot.endpoints j).1
    let v := (Slot.endpoints j).2
    have ne : b u ≠ b v := b.injective.ne
      ((by decide : ∀ l, (Slot.endpoints l).1 ≠ (Slot.endpoints l).2) j)
    have h : Glue.index (b u) (b v) = Slot.perm (pick i) j :=
      (by decide : ∀ q j, Glue.index (Slot.order q (Slot.endpoints j).1)
        (Slot.order q (Slot.endpoints j).2) = Slot.perm q j) _ _
    have H (A : Realization.Gram) : slots A j = edge A u v := by
      fin_cases j <;> rfl
    rw [H]
    change -(if b u = b v then 1 else -X (Spec.read P (t,Glue.index (b u) (b v)))) =
      X (Spec.read P (t, Slot.perm (pick i) j))
    rw [if_neg ne,neg_neg,h]
  unfold Edge.width
  simp only [entries]
  rfl

end CFMP7.Frame.Orbit
