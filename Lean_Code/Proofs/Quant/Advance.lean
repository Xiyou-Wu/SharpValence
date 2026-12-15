import Lean_Code.Proofs.Quant.Across

/-! R2 ch:real, preservation of face incidence, valences, virtual
addresses and directions under one expansion. -/
noncomputable section
namespace CFMPA.Quant.Physical.Program
open CFMP7 CFMP7.Ball
variable {V W X : Type} {D : Ball.Complex V} {E : Ball.Complex W}
variable {p : Program X} {r : X → Ray D} {inc : V ↪ W} (s : Track D E inc)
variable {x y : p.Ticket} {u v : Bool}

theorem meet_first (h : p.Realizes r)
    (ht : (draw s p r x).tri u = (draw s p r y).tri v) :
    (r x.parent).endAt x.role = (r y.parent).endAt y.role := by
  have hm := ht.subset (Set.mem_insert _ _)
  rw [Ray.tri,draw_first s h,draw_first s h,draw_second s h] at hm
  rcases hm with he | he | he
  · exact inc.injective he
  · exact (s.fresh _ _ (limit h y) ⟨_,he⟩).elim
  · exact (s.other _ _ _ _ (limit h y) ⟨_,he⟩).elim

theorem meet_tip (h : p.Realizes r)
    (hne : (draw s p r x).edge ≠ (draw s p r y).edge)
    (ht : (draw s p r x).tri u = (draw s p r y).tri v) :
    (draw s p r x).side u = s.pt (r y.parent) y.slot := by
  have hm := ht.symm.subset (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have he : (draw s p r x).c = (draw s p r y).c := by
    rw [draw_first s h,draw_first s h,meet_first s h ht]
  rw [Ray.tri,he] at hm
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
  rcases hm with hh | hh | hh
  · exact ((draw s p r y).diff hh.symm).elim
  · exact (hne (by rw [Ray.edge,Ray.edge,he,hh])).elim
  rw [← draw_second s h]
  exact hh.symm

theorem next_meet (h : p.Realizes r)
    (hne : (draw s p r x).edge ≠ (draw s p r y).edge)
    (ht : (draw s p r x).tri u = (draw s p r y).tri v) :
    p.next.Meet (draw s p r) x y u v := by
  have he := meet_first s h ht
  have hl := meet_tip s h hne ht
  have hr := meet_tip s h hne.symm ht.symm
  by_cases eq : (r x.parent).edge = (r y.parent).edge
  · exact same_path s h (h.edge _ _ eq).1 he hl hr
  rcases s.one_inner _ _ _ _ _ _ (limit h x) (limit h y) hl with hh|hh
  · exact different_path s h eq he hl hr hh
  exact next_symm (different_path s h (Ne.symm eq) he.symm hr hl hh)

theorem advance (h : p.Realizes r) :
    p.next.Realizes (draw s p r) :=
  ⟨draw_length s h,fun _ _ => new_edge s h,fun _ _ _ _ => next_meet s h⟩

end CFMPA.Quant.Physical.Program
