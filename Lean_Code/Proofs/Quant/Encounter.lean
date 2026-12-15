import Lean_Code.Proofs.Quant.Overlap

/-! R2 ch:real, the two types of faces with two active spokes. -/
noncomputable section
namespace CFMPA.Quant.Physical
open CFMP7 CFMP7.Ball
variable {V W X : Type} {D : Ball.Complex V} {E : Ball.Complex W}

theorem StepTo.flip {i j u} (h : StepTo i j u) : StepTo j i (!u) := by
  cases u <;> exact h

theorem StepTo.unique {i j k u} (h : StepTo i j u) (g : StepTo i k u) : j = k := by
  cases u <;> simp [StepTo] at * <;> omega

namespace Program
variable {p : Program X} {r : X → Ray D} {inc : V ↪ W} (s : Track D E inc)
variable {x y : p.Ticket} {u v : Bool}

theorem neighbor_free (h : p.Realizes r) (e : r x.parent = r y.parent)
    (ht : StepTo x.slot y.slot u) : ¬p.next.ban x u := by
  have hl := (h.length x.parent).symm.trans ((congrArg Ray.last e).trans (h.length _))
  obtain ⟨_,_,_,_,hm⟩ := h.edge _ _ (congrArg Ray.edge e)
  rintro ⟨b,_,hban,hstep⟩
  have he := ht.unique hstep
  rw [hl] at he
  rw [hm] at hban
  exact y.ok _ he ⟨_,hban⟩

theorem direct_meet (h : p.Realizes r) (e : r x.parent = r y.parent)
    (hb : x.role = y.role) (ht : StepTo x.slot y.slot u) :
    p.next.Meet (draw s p r) x y u (!u) := by
  obtain ⟨_,hs,hc,hd,_⟩ := h.edge _ _ (congrArg Ray.edge e)
  refine Or.inl ⟨⟨rfl,hc,by simp [next,hd,hb],x,y,p.equivalent_refl _,p.equivalent_refl _,
    ⟨hs,(h.edge _ _ (congrArg Ray.edge e.symm)).2.1⟩,hb,ht⟩,?_,neighbor_free h e ht,neighbor_free h e.symm ht.flip⟩
  rw [draw_first s h,draw_first s h,e,hb]

theorem same_path (h : p.Realizes r) (e : r x.parent = r y.parent)
    (he : (r x.parent).endAt x.role = (r y.parent).endAt y.role)
    (hl : (draw s p r x).side u = s.pt (r y.parent) y.slot)
    (hr : (draw s p r y).side v = s.pt (r x.parent) x.slot) :
    p.next.Meet (draw s p r) x y u v := by
  rw [e] at he
  have hb := (r y.parent).end_inj he
  unfold draw at hl hr
  rw [e,hb] at hl
  rw [e] at hr
  obtain ⟨ht,hh⟩ := s.order _ _ _ _ _ (e ▸ limit h x) (limit h y) hl
  rw [(draw s p r y).inj (hr.trans hh.symm)]
  exact direct_meet s h e hb ht

theorem next_symm {w : p.Ticket → Ray E} (h : p.next.Meet w x y u v) :
    p.next.Meet w y x v u := by
  rcases h with ⟨⟨eq,hf,hd,e,f,he,hg,hs,hb,ht⟩,hc,ha,hn⟩|⟨hx,hy⟩|h|h
  · subst v
    exact Or.inl ⟨⟨(Bool.not_not _).symm,hf.symm,hd.symm,f,e,hg,he,hs.symm,hb.symm,ht.flip⟩,hc.symm,hn,ha⟩
  · exact Or.inr (Or.inl ⟨hy,hx⟩)
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

end Program
end CFMPA.Quant.Physical
