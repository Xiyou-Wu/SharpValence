import Lean_Code.Proofs.Quant.Encounter

/-! A selected private vertex adjacent to an apex reached by another path.
Retaining even zero-share tickets on non-omitted sides is essential here. -/
noncomputable section
namespace CFMPA.Quant.Physical.Program
open CFMP7 CFMP7.Ball
variable {V W X : Type} {D : Ball.Complex V} {E : Ball.Complex W}
variable {p : Program X} {r : X → Ray D} {inc : V ↪ W} (s : Track D E inc)
variable {x y : p.Ticket} {u v w : Bool}

theorem alt_meet (h : p.Realizes r) 
    (he : (r x.parent).endAt x.role = (r y.parent).endAt y.role)
    (hl : (draw s p r x).side u = s.pt (r y.parent) y.slot)
    (hr : (draw s p r y).side v = s.pt (r x.parent) x.slot)
    (hp : s.pt (r y.parent) y.slot = s.pt (r x.parent) ((r x.parent).apex u))
    (hf : ¬p.ban x.parent u) :
    p.next.Meet (draw s p r) x y u v := by
  let z : p.Ticket := {
    parent := x.parent
    role := x.role
    slot := (r x.parent).apex u
    le := (h.length x.parent) ▸ (r x.parent).apex_le u
    ok := by
      intro b hb
      rw [← apex_eq h] at hb
      rw [← (r x.parent).apex_inj hb]
      exact hf }
  have ez : z.slot = (r z.parent).apex u := rfl
  have haz : s.pt (r y.parent) y.slot = s.pt (r z.parent) z.slot := hp
  have ce : (draw s p r y).edge = (draw s p r z).edge := by
    rw [Ray.edge,Ray.edge,draw_first s h,draw_first s h,draw_second s h,draw_second s h,haz]
    simp [z,he]
  obtain ⟨eq,hs,hc,hd,hm⟩ := new_edge s h ce
  have hxy := hl.trans haz
  obtain ⟨ht,hh⟩ := s.order _ _ _ _ _ (limit h x) (limit h z) hxy
  have hv : v = !u := (draw s p r y).inj (hr.trans
    ((congrArg (fun z : Ray E => z.side (!u)) eq).trans hh).symm)
  subst v
  have hn := neighbor_free (x := x) (y := z) h rfl ht
  have hm' : ¬ p.next.ban y (!u) := by
    rw [ban,hm]
    exact neighbor_free (x := z) (y := x) h rfl ht.flip
  refine Or.inl ⟨⟨rfl,hc.symm,hd.symm,x,z,p.equivalent_refl _,hs,
    ⟨p.refl _,p.refl _⟩,rfl,ht⟩,?_,hn,hm'⟩
  rw [draw_first s h,draw_first s h,he]

theorem different_path (h : p.Realizes r) (hne : (r x.parent).edge ≠ (r y.parent).edge)
    (he : (r x.parent).endAt x.role = (r y.parent).endAt y.role)
    (hl : (draw s p r x).side u = s.pt (r y.parent) y.slot)
    (hr : (draw s p r y).side v = s.pt (r x.parent) x.slot)
    (hi : (r x.parent).inner x.slot) :
    p.next.Meet (draw s p r) x y u v := by
  obtain ⟨w,hy,hp⟩ := (s.adjacent _ _ _ _ _ _ hi (limit h y) hl).resolve_left hne
  by_cases hf : p.ban x.parent u
  · have hb := ban_free h hy.symm
    obtain ⟨a,b,ha,hb',ht⟩ := (s.collision _ _ _ _ ((r x.parent).apex_le u)
      (limit h y) hp.symm).resolve_left hne
    have hu := (r x.parent).apex_inj ha
    have hw := (r y.parent).apex_inj (hy.trans hb')
    subst a; subst b
    have hblock : p.Block r x.parent y.parent u := by
      rcases h.meet _ _ _ _ hne ht with hh|hh|hh|hh
      · exact (hh.2.2.1 hf).elim
      · exact (hb hh.2).elim
      · exact hh
      · exact (hb hh.1).elim
    have hz := (s.order _ _ _ _ _ (limit h x) ((r x.parent).apex_le u) (hl.trans hp)).1
    rw [apex_eq h] at hz
    have hmark : p.next.mark x u false := ⟨rfl,hblock.2.2 _ _ he,hz⟩
    refine Or.inr (Or.inr (Or.inl ⟨⟨false,hmark⟩,hblock.2.1,?_⟩))
    intro b c e
    have hx : (draw s p r x).c = (draw s p r y).c := by
      rw [draw_first s h,draw_first s h,he]
    have hn : (draw s p r x).d ≠ (draw s p r y).d := by
      rw [draw_second s h,draw_second s h]
      intro e
      have bad := s.distinct _ _ _ (limit h x) ((r x.parent).apex_le u) (e.trans hp)
      cases u <;> simp [Ray.apex] at bad <;> unfold Ray.inner at hi <;> omega
    have hs : (draw s p r x).edge ≠ (draw s p r y).edge := by
      intro e
      exact hn (congrArg Ray.d (new_edge s h e).1)
    rw [(Ray.common hs hx e).1]
    exact hmark
  exact alt_meet s h he hl hr hp hf

end CFMPA.Quant.Physical.Program
