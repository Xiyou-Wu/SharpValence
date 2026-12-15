import Lean_Code.Foundations.Combinatorics.Orient

noncomputable section
namespace CFMP7.Frame.Orbit
open Flags Combinatorics Spec
variable {T : Type} {P : Realization.Pairing T} {Q : Flags.Pairing T}
  (r : Relabel P (Glue.pairing Q))

def order (z : Flag T) : Equiv.Perm (Fin 4) :=
  (Equiv.ofBijective _ (Slot.order_bijective (localOf z))).trans (r.symm.σ z.1.1)

theorem position_eq (z : Flag T) :
    r.symm.slot (position z) = (z.1.1,Glue.index (order r z 0) (order r z 1)) := by
  have H : ∀ i : Local, slot i = Glue.index (Slot.order i 0) (Slot.order i 1) := by decide
  unfold position
  rw [H]
  exact r.symm.slot_index _ _ _ (Slot.distinct_ends z)

theorem missed (z : Flag T) :
    (B z).1.2 = Slot.order (localOf z) 2 :=
  congrArg (fun p => p.2.2.2) (other_vertices (localOf z))

theorem mate (z : Flag T) :
    P.mate z.1.1 (order r z 2) = (G Q (B z)).1.1 := by
  change P.mate _ (r.symm.σ _ (Slot.order (localOf z) 2)) = _
  rw [← missed]
  exact (r.symm.same _ _).1

private theorem third (Q : Flags.Pairing T) (z : Flag T) :
    Slot.order (localOf (G Q z)) 2 = Glue.transport Q z.1 (Slot.order (localOf z) 2) := by
  have h : prev (G Q z).2 = Q.perm z.1 (prev z.2) := by
    rw [show prev z.2 = next (next z.2) from (by decide : ∀ i, prev i = next (next i)) _,
      Q.reverses]
    rfl
  change vertex ((G Q z).1.2,prev (G Q z).2) =
    Glue.transport Q z.1 (vertex (z.1.2,prev z.2))
  rw [h,Glue.transport_vertex]
  rfl

theorem labels (z : Flag T) (k : Fin 4) :
    order r (G Q (B z)) k =
      P.label z.1.1 (order r z 2) (order r z (Equiv.swap 2 3 k)) := by
  let w := B z
  have H (i : Fin 4) :
      P.label z.1.1 (order r z 2) (r.symm.σ z.1.1 i) =
      r.symm.σ (G Q w).1.1 (Glue.transport Q w.1 i) := by
    change P.label _ (r.symm.σ _ (Slot.order (localOf z) 2)) _ = _
    rw [← missed]
    exact (r.symm.same _ _).2 _
  change r.symm.σ _ (Slot.order (localOf (G Q w)) k) =
    P.label _ _ (r.symm.σ _ (Slot.order (localOf z) (Equiv.swap 2 3 k)))
  rw [H]
  apply congrArg
  fin_cases k
  · change vertex (localOf (G Q w)) = Glue.transport Q w.1 (Slot.endVertex z false)
    rw [← Slot.B_end z false]
    exact (Glue.transport_vertex Q w.1 (next w.2)).symm
  · change vertex ((G Q w).1.2,next (G Q w).2) =
      Glue.transport Q w.1 (Slot.endVertex z true)
    rw [← Slot.B_end z true,(G_ends Q w).2]
    exact (Glue.transport_vertex Q w.1 w.2).symm
  · change Slot.order (localOf (G Q w)) 2 = Glue.transport Q w.1 z.1.2
    rw [third]
    exact congrArg _ (congrArg (fun p => p.2.2.1) (other_vertices (localOf z)))
  · change (Q.mate w.1).2 = Glue.transport Q w.1 (Slot.order (localOf z) 2)
    rw [← missed]
    exact (Glue.transport_missed Q w.1).symm

end CFMP7.Frame.Orbit
